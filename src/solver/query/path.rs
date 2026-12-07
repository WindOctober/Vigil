use super::{BoolTerm, Error, Node, Query, Result, Sort, Term, cone};
use crate::symbolic::formula::{Formula, reachable};
use std::collections::HashSet;

pub(crate) struct Port {
    pre: Term,
    post: Term,
    pub original: usize,
    pub aliased: bool,
}

pub(crate) struct Ports {
    pub rails: Vec<Port>,
    aliases: Vec<BoolTerm>,
}

impl Ports {
    pub fn new(boundary: &[(Term, Term)]) -> Result<Self> {
        let mut f = Formula::default();
        let mut ports = Vec::new();
        let mut aliases = Vec::new();
        let mut seen = HashSet::new();
        for (i, (pre, post)) in boundary.iter().enumerate() {
            if pre.sort() != post.sort() {
                return Err(Error("path boundary sort mismatch".into()));
            }
            if pre == post
                && matches!(
                    pre.node(),
                    Node::Bool(_) | Node::Bits(_) | Node::ConstArray(_)
                )
            {
                continue;
            }
            // Independent source symbols can be forgotten when unused. A
            // repeated or derived source can restrict the preceding frame even
            // when no goal mentions it; expose that restriction as an equality.
            let source = if matches!(pre.node(), Node::Input(_)) && seen.insert(pre) {
                pre.clone()
            } else {
                let name = format!("port_{i}");
                let port: Term = match pre.sort() {
                    Sort::Bool => f.bool_input(name).into(),
                    Sort::Bits(w) => f.input(name, w),
                    Sort::Array { index, element } => f.array_input(name, index, element),
                };
                aliases.push(f.eq(port.clone(), pre.clone()));
                port
            };
            ports.push(Port {
                aliased: source != *pre,
                pre: source,
                post: post.clone(),
                original: i,
            });
        }

        Ok(Self {
            rails: ports,
            aliases,
        })
    }

    pub fn slice(
        &self,
        condition: &BoolTerm,
        needed: &[usize],
        events: &[BoolTerm],
        linked: bool,
    ) -> Result<Frame> {
        let outputs = needed.iter().map(|&i| self.rails[i].post.clone());
        let extra: Vec<_> = outputs
            .chain(events.iter().cloned().map(Into::into))
            .collect();
        self.slice_frame(condition, needed, extra, linked)
    }

    fn slice_frame(
        &self,
        condition: &BoolTerm,
        needed: &[usize],
        extra: Vec<Term>,
        linked: bool,
    ) -> Result<Frame> {
        let mut local = vec![condition.clone()];
        let mut protected = extra.clone();
        if linked {
            // Keep the projection valid for every state supplied by a predecessor.
            local.extend_from_slice(&self.aliases);
            protected.extend(self.rails.iter().map(|p| p.pre.clone()));
        }
        let mut frame = Frame::new(cone::slice(&local, &protected)?, extra, needed.len());
        if linked {
            let support: HashSet<_> = reachable(&frame.roots)
                .into_iter()
                .filter(|t| matches!(t.node(), Node::Input(_)))
                .collect();
            for (i, p) in self.rails.iter().enumerate() {
                if support.contains(&p.pre) {
                    frame.incoming.push(i);
                }
                if support.contains(&p.post) && needed.binary_search(&i).is_err() {
                    frame.restricted.push(i);
                }
            }
        }
        Ok(frame)
    }

    pub fn entry(&self, member: &BoolTerm, live: &[usize], observations: &[Term]) -> Result<Frame> {
        let mut local = vec![member.clone()];
        local.extend_from_slice(&self.aliases);
        let protected: Vec<_> = live
            .iter()
            .map(|&i| self.rails[i].pre.clone())
            .chain(observations.iter().cloned())
            .collect();
        let mut frame = Frame::new(cone::slice(&local, &protected)?, observations.to_vec(), 0);
        frame.incoming.extend_from_slice(live);
        Ok(frame)
    }

    pub fn fresh_ports(&self, indices: &[usize]) -> Vec<Term> {
        let terms: Vec<_> = indices.iter().map(|&i| self.rails[i].pre.clone()).collect();
        Formula::fresh_frame(&terms)
    }
}

/// Template only: fixed-point passes never allocate a fresh namespace.
pub(crate) struct Frame {
    roots: Vec<Term>, // assertions, requested outputs, then acceptance events
    clauses: usize,
    outputs: usize,
    pub incoming: Vec<usize>,
    pub restricted: Vec<usize>,
}

impl Frame {
    fn new(local: Vec<BoolTerm>, extra: Vec<Term>, outputs: usize) -> Self {
        Self {
            clauses: local.len(),
            outputs,
            roots: local.into_iter().map(Term::from).chain(extra).collect(),
            incoming: vec![],
            restricted: vec![],
        }
    }
    pub fn instantiate(self, ports: &Ports) -> (Suffix, Vec<Term>, Vec<BoolTerm>) {
        let (step, after, events) = self.instantiate_terms(ports);
        (
            step,
            after,
            events
                .into_iter()
                .map(|t| BoolTerm::try_from(t).unwrap())
                .collect(),
        )
    }
    pub fn instantiate_terms(mut self, ports: &Ports) -> (Suffix, Vec<Term>, Vec<Term>) {
        self.roots
            .extend(self.incoming.iter().map(|&i| ports.rails[i].pre.clone()));
        let mut fresh = Formula::fresh_frame(&self.roots).into_iter();
        let assertions = fresh
            .by_ref()
            .take(self.clauses)
            .map(|t| BoolTerm::try_from(t).unwrap())
            .collect();
        let after = fresh.by_ref().take(self.outputs).collect();
        let n = fresh.len() - self.incoming.len();
        let events = fresh.by_ref().take(n).collect();
        let first = self.incoming.into_iter().zip(fresh).collect();
        (Suffix { assertions, first }, after, events)
    }
}

#[derive(Default)]
pub(crate) struct Suffix {
    pub assertions: Vec<BoolTerm>,
    pub first: Vec<(usize, Term)>,
}

impl Suffix {
    pub fn needed(&self) -> Vec<usize> {
        self.first.iter().map(|&(i, _)| i).collect()
    }

    pub fn link(&mut self, f: &mut Formula, after: Vec<Term>) {
        assert_eq!(after.len(), self.first.len());
        self.assertions.extend(
            after
                .into_iter()
                .zip(&self.first)
                .map(|(post, (_, pre))| f.eq(post, pre.clone())),
        );
    }

    pub fn prepend(&mut self, f: &mut Formula, ports: &Ports, frame: Frame) -> Vec<BoolTerm> {
        let (step, after, events) = frame.instantiate(ports);
        self.link(f, after);
        self.assertions.extend(step.assertions);
        self.first = step.first;
        events
    }

    pub fn prefix(
        &mut self,
        f: &mut Formula,
        ports: &Ports,
        frames: &[BoolTerm],
        linked_head: bool,
    ) -> Result<()> {
        for (i, condition) in frames.iter().enumerate().rev() {
            let frame = ports.slice(condition, &self.needed(), &[], i != 0 || linked_head)?;
            self.prepend(f, ports, frame);
        }
        Ok(())
    }
}

impl Query {
    /// A finite path with fresh local choices per frame and no back edge.
    pub fn bounded_path(frames: &[BoolTerm], boundary: &[(Term, Term)]) -> Result<Self> {
        let mut path = Suffix::default();
        path.prefix(
            &mut Formula::default(),
            &Ports::new(boundary)?,
            frames,
            false,
        )?;
        Self::new(&path.assertions, &[])
    }

    /// Only the last frame owns observations. Their incoming ports flow
    /// backwards through the ordinary prefix slicer like any other uses.
    pub(crate) fn bounded_path_observed(
        frames: &[BoolTerm],
        ports: &Ports,
        observations: &[Term],
    ) -> Result<Self> {
        let (end, prefix) = frames
            .split_last()
            .ok_or_else(|| Error("no final frame to observe".into()))?;
        let frame = ports.slice_frame(end, &[], observations.to_vec(), !prefix.is_empty())?;
        let (mut path, _, obs) = frame.instantiate_terms(ports);
        path.prefix(&mut Formula::default(), ports, prefix, false)?;
        Self::new(&path.assertions, &obs)
    }
}
