//! Active-region scheduling in a settled-input step. Linear captures use cuts;
//! interacting clocked processes share a strict order, without enumerating it.
use super::{events::Activation, *};
use crate::symbolic::state::StorageId;

const MAX_READS: usize = 32;
const MAX_WRITES: usize = 8;

fn hazard(detail: &str) -> SymbolicError {
    unsupported(format!(
        "blocking race requiring event scheduling: {detail}"
    ))
}

impl RacingProcess {
    fn earlier(&self, f: &mut Formula, other: &Self) -> BoolTerm {
        debug_assert_eq!(self.cluster, other.cluster);
        f.bv_compare(
            if self.rank < other.rank {
                "bvule"
            } else {
                "bvult"
            },
            self.order.clone(),
            other.order.clone(),
        )
    }
}

impl TransitionSystem {
    pub fn schedule_before(
        &mut self,
        first: &str,
        second: &str,
    ) -> std::result::Result<BoolTerm, String> {
        let find = |name| {
            let mut matches = self.racing_processes.iter().filter(|p| p.label == name);
            let p = matches.next()?;
            matches.next().is_none().then_some(p)
        };
        if let (Some(a), Some(b)) = (find(first), find(second))
            && a.rank != b.rank
            && a.cluster == b.cluster
        {
            return Ok(a.earlier(&mut self.formula, b));
        }
        Err(format!(
            "schedule_before needs two distinct labels in one racing cluster, got {first}:{second}; available: {}",
            self.racing_processes
                .iter()
                .map(|p| p.label.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        ))
    }
}

type Assignments = Vec<(StatementId, AssignmentExpr)>;

impl Builder<'_> {
    pub(super) fn schedule_blocking_reads(&mut self, acts: &mut [Activation]) -> Result<()> {
        if acts.iter().all(|a| a.access.blocking_writes.is_empty()) {
            return Ok(());
        }
        let mut readers = BTreeMap::<_, Vec<usize>>::new();
        for (i, a) in acts.iter().enumerate() {
            if let Some(&q) = a.access.combinational_read_after_write.first() {
                return Err(hazard(&format!(
                    "{}: producer reads its own combinational feedback",
                    self.design.signal(q).name
                )));
            }
            for &q in &a.access.reads {
                readers.entry(q).or_default().push(i);
            }
        }
        let mut owners = BTreeMap::<_, usize>::new();
        for &id in self.process_writes.values().flatten() {
            *owners.entry(id).or_default() += 1;
        }
        let latch_inputs: BTreeSet<_> = self
            .driver_dependencies
            .values()
            .flatten()
            .copied()
            .collect();
        let mut sources = vec![Vec::new(); acts.len()];
        let mut neighbors = vec![Vec::new(); acts.len()];
        for (j, a) in acts.iter().enumerate() {
            for &q in &a.access.blocking_writes {
                if self.implicit_reads.contains(&q) {
                    return Err(hazard("blocking write also wakes an implicit process"));
                }
                let Some(users) = readers.get(&q) else {
                    continue;
                };
                if users.iter().all(|&i| i == j) {
                    continue;
                }
                // after[q] must be this producer's guarded Active-region result,
                // not an NBA commit, another owner's slice or a settled latch.
                if a.state.pending.contains_key(&q)
                    || self.drivers.contains_key(&q)
                    || owners[&q] != 1
                {
                    return Err(hazard("racing word needs one exclusive blocking writer"));
                }
                if latch_inputs.contains(&q) {
                    return Err(hazard(
                        "stateful combinational storage may observe an intermediate blocking write",
                    ));
                }
                for &i in users.iter().filter(|&&i| i != j) {
                    sources[i].push((j, q));
                    neighbors[i].push(j);
                    neighbors[j].push(i);
                }
            }
        }
        let mut scopes = BTreeMap::<_, Vec<usize>>::new();
        for (i, a) in acts.iter().enumerate() {
            let scope = self
                .design
                .instance_scope(self.design.process(a.process).scope)
                .unwrap();
            scopes.entry(scope).or_default().push(i);
        }
        let mut seen = vec![false; acts.len()];
        for root in 0..acts.len() {
            if seen[root] || neighbors[root].is_empty() {
                continue;
            }
            let mut cluster = Vec::new();
            let mut stack = vec![root];
            while let Some(i) = stack.pop() {
                if std::mem::replace(&mut seen[i], true) {
                    continue;
                }
                cluster.push(i);
                stack.extend(&neighbors[i]);
            }
            cluster.sort_unstable();
            self.schedule_cluster(acts, &sources, &cluster, &scopes)?;
        }
        Ok(())
    }

    fn schedule_cluster(
        &mut self,
        acts: &mut [Activation],
        sources: &[Vec<(usize, SignalId)>],
        cluster: &[usize],
        scopes: &BTreeMap<ScopeId, Vec<usize>>,
    ) -> Result<()> {
        if cluster
            .iter()
            .any(|&i| !acts[i].state.observed_nbas.is_empty())
        {
            return Err(hazard(
                "an observed NBA commit also needs the Active-region order",
            ));
        }
        // Preserve ordered intermediate captures when the entire component
        // is a linear producer with independent linear NBA readers.
        let cuts: Option<Vec<_>> = cluster
            .iter()
            .filter(|&&i| !sources[i].is_empty())
            .map(|&i| {
                let &[(j, q)] = sources[i].as_slice() else {
                    return None;
                };
                if !sources[j].is_empty() {
                    return None;
                }
                self.cut_assignments(&acts[j], &acts[i], q)
                    .map(|(w, r)| (j, i, q, w, r))
            })
            .collect();
        if let Some(cuts) = cuts {
            for (j, i, q, w, r) in cuts {
                acts[i].state = self.execute_cut(&acts[j], &acts[i], q, w, r)?;
            }
            return Ok(());
        }
        let width = usize::BITS - (cluster.len() - 1).leading_zeros();
        let mut order = BTreeMap::new();
        for (rank, &i) in cluster.iter().enumerate() {
            let process = acts[i].process;
            let scope = self
                .design
                .instance_scope(self.design.process(process).scope)
                .unwrap();
            let s = self.design.scope(scope);
            let mut label =
                crate::symbolic::qualified_name(self.design, s.parent.unwrap(), &s.name);
            if scopes[&scope].len() > 1 {
                label.push_str(&format!("#{}", scopes[&scope].binary_search(&i).unwrap()));
            }
            let key = self
                .formula
                .input(format!("active_ord_{}", process.0), width);
            self.schedule_choices.push(key.clone());
            order.insert(i, self.racing_processes.len());
            self.racing_processes.push(RacingProcess {
                process,
                label,
                order: key,
                rank,
                cluster: cluster[0],
            });
        }
        // For fixed keys every selected post-state dependency points strictly
        // backward. The guarded update equations thus have a unique solution.
        for &i in cluster {
            let mut state = self.clocked_frame(acts[i].process);
            let mut saved = Vec::new();
            for &(j, q) in &sources[i] {
                if acts[j].access.repeated_writes.contains(&q) {
                    return Err(hazard(
                        "an intermediate blocking write requires ordered captures",
                    ));
                }
                let earlier = self.racing_processes[order[&j]]
                    .earlier(&mut self.formula, &self.racing_processes[order[&i]]);
                let old = self.before.get_mut(&q).unwrap();
                let visible = self
                    .formula
                    .logic_ite(earlier, self.after[&q].clone(), old.clone());
                saved.push((q, std::mem::replace(old, visible)));
            }
            self.comb.clear();
            self.execute(acts[i].body, &mut state, ExecutionContext::Clocked)?;
            acts[i].state = state;
            self.before.extend(saved);
            self.comb.clear();
        }
        Ok(())
    }

    fn cut_assignments(
        &self,
        a: &Activation,
        b: &Activation,
        q: SignalId,
    ) -> Option<(Assignments, Assignments)> {
        let mut writes = Vec::new();
        self.linear_assignments(a.body, &mut writes, MAX_WRITES)?;
        if writes.is_empty()
            || writes
                .iter()
                .any(|(_, w)| w.kind != AssignmentKind::Blocking || w.target != LValue::Signal(q))
        {
            return None;
        }
        let mut reads = Vec::new();
        self.linear_assignments(b.body, &mut reads, MAX_READS)?;
        let net = self.plain_signal(reads.first()?.1.value)?;
        if (writes.len() > 1 && net != q)
            || !self.single_observation(net, q).ok()?
            || reads.iter().any(|(_, r)| {
                r.kind != AssignmentKind::Nonblocking || self.plain_signal(r.value) != Some(net)
            })
        {
            return None;
        }
        Some((writes, reads))
    }

    fn execute_cut(
        &mut self,
        a: &Activation,
        b: &Activation,
        q: SignalId,
        writes: Assignments,
        reads: Assignments,
    ) -> Result<SymState> {
        let old = self.before[&q].clone();
        // cut >= n means every read sees the old value. Excess bit patterns
        // map to this valid schedule, so there is no hidden SAT premise.
        let width = usize::BITS - reads.len().leading_zeros();
        let mut producer = SymState::default();
        producer.signals.insert(q, old.clone());
        let mut placements: Vec<(Term, Logic)> = Vec::new();
        for (j, (stmt, _)) in writes.into_iter().enumerate() {
            self.execute(stmt, &mut producer, ExecutionContext::Clocked)?;
            let value =
                self.formula
                    .logic_ite(a.guard.clone(), producer.signals[&q].clone(), old.clone());
            let choice = self
                .formula
                .input(format!("active_cut_{}_{j}", b.process.0), width);
            self.schedule_choices.push(choice.clone());
            // Writes preserve the producer's source order. Multiple writes
            // at one cut become visible in that order before the next read.
            let cut = if let Some((prev, _)) = placements.last() {
                let earlier = self
                    .formula
                    .bv_compare("bvult", choice.clone(), prev.clone());
                self.formula.ite(earlier, prev.clone(), choice)
            } else {
                choice
            };
            placements.push((cut, value));
        }
        let mut state = self.clocked_frame(b.process);
        for (i, (stmt, _)) in reads.into_iter().enumerate() {
            let index = self.formula.bits(width, i as u64);
            let mut current = old.clone();
            for (cut, value) in &placements {
                let visible = self.formula.bv_compare("bvule", cut.clone(), index.clone());
                current = self.formula.logic_ite(visible, value.clone(), current);
            }
            self.before.insert(q, current);
            self.comb.clear();
            self.execute(stmt, &mut state, ExecutionContext::Clocked)?;
        }
        self.before.insert(q, old);
        self.comb.clear();
        Ok(state)
    }

    fn linear_assignments(
        &self,
        id: StatementId,
        out: &mut Assignments,
        limit: usize,
    ) -> Option<()> {
        match self.design.statement(id) {
            Statement::Block {
                kind: StatementBlockKind::Sequential,
                statements,
                ..
            } => {
                for &stmt in statements {
                    self.linear_assignments(stmt, out, limit)?;
                }
            }
            Statement::Empty => {}
            Statement::Expression(expr)
                if let ExprKind::Assignment(a) = &self.design.expression(*expr).kind
                    && matches!(a.target, LValue::Signal(_))
                    && !a.compound
                    && a.timing.is_none() =>
            {
                let effects = self.expression_effects(a.value).ok()?;
                if effects.rtl_call || !effects.writes.is_empty() || out.len() >= limit {
                    return None;
                }
                out.push((id, a.clone()));
            }
            _ => return None,
        }
        Some(())
    }

    fn plain_signal(&self, expr: ExprId) -> Option<SignalId> {
        match self.design.expression(expr).kind {
            ExprKind::Signal(id) => Some(id),
            ExprKind::Cast { value, .. } => self.plain_signal(value),
            _ => None,
        }
    }

    /// A single continuous assignment depending only on q can change at most
    /// once after q's sole write. Multi-driver or reconvergent nets cannot use
    /// this argument, even when their settled expressions simplify to q.
    fn single_observation(&self, net: SignalId, q: SignalId) -> Result<bool> {
        if net == q {
            return Ok(true);
        }
        let Some(drivers) = self.drivers.get(&net) else {
            return Ok(false);
        };
        let [piece] = &*drivers.continuous else {
            return Ok(false);
        };
        let rhs = self.expression_effects(piece.value)?;
        Ok(!self.before.contains_key(&net)
            && drivers.combinational.is_empty()
            && !rhs.rtl_call
            && rhs.writes.is_empty()
            && rhs.reads == BTreeSet::from([StorageId::Signal(q)]))
    }
}
