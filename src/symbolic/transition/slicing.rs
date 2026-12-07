//! Backward dependencies of an output of a blocking combinational process.
//! The plan selects statements; the ordinary executor still evaluates all
//! retained expressions, case matches and four-state branch merges.
use super::*;
use crate::symbolic::state::StorageId;
use packed_writes::BitRange;

type Roots = BTreeSet<StorageId>;

#[derive(Clone)]
pub(super) struct OutputSlice {
    pub skip: BTreeSet<StatementId>,
    pub inputs: Roots,
}

struct Node(StatementId, Kind);

enum Kind {
    Block(Vec<Node>),
    Branch {
        guards: Roots,
        arms: Vec<Node>,
        has_default: bool,
    },
    Loop {
        writes: Roots,
        reads: Roots,
    },
    Write {
        target: StorageId,
        whole: bool,
        reads: Roots,
    },
}

impl Node {
    /// Return whether this subtree defines a needed value. `live` becomes the
    /// set required on entry (before any of this subtree's blocking writes).
    fn select(&self, live: &mut Roots, skip: &mut BTreeSet<StatementId>) -> bool {
        let needed = match &self.1 {
            Kind::Write {
                target,
                whole,
                reads,
            } => {
                if !live.contains(target) {
                    false
                } else {
                    if *whole {
                        live.remove(target);
                    }
                    live.extend(reads);
                    true
                }
            }
            Kind::Loop { writes, reads } => {
                if live.is_disjoint(writes) {
                    false
                } else {
                    // No kill: the loop may execute zero times or write only some lanes.
                    live.extend(reads);
                    true
                }
            }
            Kind::Block(children) => {
                let mut needed = false;
                for child in children.iter().rev() {
                    needed |= child.select(live, skip);
                }
                needed
            }
            Kind::Branch {
                guards,
                arms,
                has_default,
            } => {
                let mut needed = false;
                let mut entry = if *has_default {
                    Roots::new()
                } else {
                    live.clone()
                };
                for arm in arms {
                    let mut path = live.clone();
                    needed |= arm.select(&mut path, skip);
                    entry.extend(path);
                }
                if needed {
                    entry.extend(guards);
                    *live = entry;
                }
                needed
            }
        };
        if !needed {
            skip.insert(self.0);
        }
        needed
    }
}

impl Builder<'_> {
    pub(super) fn skip_comb_statement(&self, id: StatementId) -> bool {
        self.part_skip.contains(&id)
            || self
                .comb_output
                .and_then(|k| self.output_slices.get(&k))
                .is_some_and(|s| s.skip.contains(&id))
    }

    /// Skip blocking writes to independent outputs in a projected frame, even inside loops.
    pub(super) fn plan_part(
        &mut self,
        stmt: StatementId,
        id: SignalId,
        span: BitRange,
        reads: &Roots,
        skip: &mut BTreeSet<StatementId>,
    ) -> Result<bool> {
        let dead = match self.design.statement(stmt) {
            Statement::Expression(e)
                if let ExprKind::Assignment(a) = &self.design.expression(*e).kind
                    && a.kind == AssignmentKind::Blocking
                    && a.timing.is_none() =>
            {
                let effects = self.expression_effects(*e)?;
                let independent = !effects.nondeterministic
                    && effects.targets.len() == 1
                    && effects
                        .writes
                        .iter()
                        .all(|w| matches!(w, StorageId::Signal(_)) && !reads.contains(w));
                if independent {
                    let mut writes = BTreeMap::new();
                    self.collect_write_regions(stmt, &mut writes)?;
                    let writes = self.projection_regions(&writes)?;
                    writes
                        .get(&id)
                        .is_none_or(|rs| rs.iter().all(|r| !r.overlaps(span)))
                } else {
                    false
                }
            }
            Statement::Block {
                kind: StatementBlockKind::Sequential,
                statements,
                ..
            } => {
                let mut dead = true;
                for &s in statements {
                    dead &= self.plan_part(s, id, span, reads, skip)?;
                }
                dead
            }
            Statement::For { body, .. } => {
                self.plan_part(*body, id, span, reads, skip)?;
                false
            }
            Statement::If {
                condition,
                then_branch,
                else_branch,
                check: UniquePriorityCheck::None,
            } => {
                let then_dead = self.plan_part(*then_branch, id, span, reads, skip)?;
                let else_dead = if let Some(s) = else_branch {
                    self.plan_part(*s, id, span, reads, skip)?
                } else {
                    true
                };
                let e = self.expression_effects(*condition)?;
                then_dead && else_dead && !e.nondeterministic && e.writes.is_empty()
            }
            _ => false,
        };
        if dead {
            skip.insert(stmt);
        }
        Ok(dead)
    }

    pub(super) fn plan_comb_outputs(
        &mut self,
        process: ProcessId,
        outputs: impl Iterator<Item = SignalId>,
    ) -> Result<()> {
        let Some(tree) = self.slice_node(
            self.design.process(process).body,
            &mut BTreeSet::new(),
            &mut Vec::new(),
            false,
        )?
        else {
            return Ok(());
        };
        for output in outputs {
            let mut inputs = Roots::from([StorageId::Signal(output)]);
            let mut skip = BTreeSet::new();
            tree.select(&mut inputs, &mut skip);
            if !skip.is_empty() {
                self.output_slices
                    .insert((process, output), OutputSlice { skip, inputs });
            }
        }
        Ok(())
    }

    /// If any operation has unmodelled control flow or additional effects,
    /// keep the original execution for the entire process.
    fn slice_node(
        &self,
        id: StatementId,
        seen: &mut BTreeSet<StatementId>,
        declarations: &mut Vec<StorageId>,
        in_loop: bool,
    ) -> Result<Option<Node>> {
        if !seen.insert(id) {
            return Ok(None);
        }
        let mut branch =
            |guards: Vec<ExprId>, arms: Vec<StatementId>, has_default| -> Result<Option<Kind>> {
                let mut reads = Roots::new();
                for guard in guards {
                    let e = self.expression_effects(guard)?;
                    if e.nondeterministic || !e.writes.is_empty() {
                        return Ok(None);
                    }
                    reads.extend(e.reads);
                }
                let mut children = Vec::new();
                for arm in arms {
                    let Some(node) = self.slice_node(arm, seen, declarations, in_loop)? else {
                        return Ok(None);
                    };
                    children.push(node);
                }
                Ok(Some(Kind::Branch {
                    guards: reads,
                    arms: children,
                    has_default,
                }))
            };
        let kind = match self.design.statement(id) {
            Statement::Break | Statement::Continue if in_loop => Kind::Block(Vec::new()),
            Statement::Empty => Kind::Block(Vec::new()),
            Statement::Block {
                kind: StatementBlockKind::Sequential,
                statements,
                ..
            } => {
                let mut children = Vec::new();
                for &child in statements {
                    let Some(node) = self.slice_node(child, seen, declarations, in_loop)? else {
                        return Ok(None);
                    };
                    children.push(node);
                }
                Kind::Block(children)
            }
            Statement::If {
                condition,
                then_branch,
                else_branch,
                check: UniquePriorityCheck::None,
            } => {
                let arms = std::iter::once(*then_branch).chain(*else_branch).collect();
                let Some(kind) = branch(vec![*condition], arms, else_branch.is_some())? else {
                    return Ok(None);
                };
                kind
            }
            Statement::Case {
                condition:
                    CaseCondition::Normal | CaseCondition::WildcardJustZ | CaseCondition::Inside,
                check: UniquePriorityCheck::None | UniquePriorityCheck::Unique,
                subject,
                items,
                default,
            } => {
                let guards = std::iter::once(*subject)
                    .chain(
                        items
                            .iter()
                            .flat_map(|i| i.matches.iter().copied().flat_map(InsideItem::operands)),
                    )
                    .collect();
                let arms = items.iter().map(|i| i.body).chain(*default).collect();
                let Some(kind) = branch(guards, arms, default.is_some())? else {
                    return Ok(None);
                };
                kind
            }
            Statement::For {
                initializers,
                condition,
                steps,
                body,
            } => {
                let start = declarations.len();
                if self.slice_node(*body, seen, declarations, true)?.is_none() {
                    return Ok(None);
                }
                let effects = self.statement_effects(*body)?;
                let (mut reads, mut writes) = (effects.reads, effects.writes);
                for local in &declarations[start..] {
                    reads.remove(local);
                    writes.remove(local);
                }
                if let Some(expr) = condition {
                    let e = self.expression_effects(*expr)?;
                    if e.nondeterministic || !e.writes.is_empty() {
                        return Ok(None);
                    }
                    reads.extend(e.reads);
                }
                for &expr in initializers.iter().chain(steps) {
                    let e = self.expression_effects(expr)?;
                    if e.nondeterministic {
                        return Ok(None);
                    }
                    if !e.writes.is_empty() {
                        // A header write must belong to the update itself, not a callee.
                        let direct = match &self.design.expression(expr).kind {
                            ExprKind::Assignment(a) => {
                                a.kind == AssignmentKind::Blocking && a.timing.is_none()
                            }
                            ExprKind::Update { .. } => true,
                            _ => false,
                        };
                        let allowed_roots = e.writes.iter().all(|w| match *w {
                            StorageId::Signal(_) => true,
                            StorageId::Variable(v) => {
                                self.design.variable(v).lifetime == VariableLifetime::Automatic
                            }
                        });
                        if !direct || e.targets.len() != 1 || !allowed_roots {
                            return Ok(None);
                        }
                    }
                    reads.extend(e.reads);
                    writes.extend(e.writes);
                }
                // Even write-only outer locals need a slot in the execution frame.
                reads.extend(
                    writes
                        .iter()
                        .filter(|w| matches!(w, StorageId::Variable(_))),
                );
                Kind::Loop { writes, reads }
            }
            Statement::Expression(expr) => {
                let ExprKind::Assignment(a) = &self.design.expression(*expr).kind else {
                    return Ok(None);
                };
                let e = self.expression_effects(*expr)?;
                if a.kind != AssignmentKind::Blocking
                    || a.timing.is_some()
                    || e.nondeterministic
                    || e.targets.len() != 1
                    || e.writes.len() != 1
                {
                    return Ok(None);
                }
                Kind::Write {
                    target: *e.writes.first().unwrap(),
                    // Even a full local write needs its declaration to bind the frame slot.
                    whole: !a.compound && matches!(a.target, LValue::Signal(_)),
                    reads: e.reads,
                }
            }
            Statement::VariableDecl(var)
                if self.design.variable(*var).lifetime == VariableLifetime::Automatic =>
            {
                let e = self
                    .design
                    .variable(*var)
                    .initializer
                    .map(|i| self.expression_effects(i))
                    .transpose()?
                    .unwrap_or_default();
                if e.nondeterministic || !e.writes.is_empty() {
                    return Ok(None);
                }
                declarations.push(StorageId::Variable(*var));
                Kind::Write {
                    target: StorageId::Variable(*var),
                    whole: true,
                    reads: e.reads,
                }
            }
            _ => return Ok(None),
        };
        Ok(Some(Node(id, kind)))
    }
}
