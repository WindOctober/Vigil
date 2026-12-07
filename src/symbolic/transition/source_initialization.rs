//! Race-free, zero-time source initialization. No implicit reset execution.

use super::*;
use crate::symbolic::formula::reachable;

impl Builder<'_> {
    pub(super) fn source_initial(
        &mut self,
        policy: Uninitialized,
        declarations: &BTreeMap<SignalId, Logic>,
        decoders: &BTreeMap<SignalId, Logic>,
    ) -> Result<(BoolTerm, usize, usize)> {
        let mut owners = BTreeMap::new();
        let mut blocks = Vec::new();
        for (process, body) in self.initials.clone() {
            let mut writes = BTreeSet::new();
            self.collect_writes(body, &mut writes)?;
            for &id in &writes {
                if !self.before.contains_key(&id) || self.settled_signals.contains(&id) {
                    return Err(unsupported(
                        "initial writes require stored variables, not input or combinational drivers",
                    ));
                }
                if owners.insert(id, process).is_some() {
                    return Err(unsupported(
                        "multiple initial writers require time-zero scheduling",
                    ));
                }
            }
            blocks.push((process, body, writes));
        }
        let step_inputs: Vec<_> = self
            .inputs
            .iter()
            .map(|(&id, v)| (id, v.sampled.clone()))
            .collect();
        for input in self.inputs.values_mut() {
            input.sampled = input.before.clone();
        }
        let mut fresh = Formula::default();
        let mut probe_values = BTreeMap::new();
        let mut base = declarations.clone();
        for &id in declarations.keys() {
            probe_values.insert(
                id,
                storage_input(
                    &mut fresh,
                    &format!("probe_{}", id.0),
                    &self.design.signal(id).ty,
                    true,
                )?,
            );
            let SignalStorage::Variable { initializer, .. } = self.design.signal(id).storage else {
                unreachable!()
            };
            if policy == Uninitialized::SymbolicBits && initializer.is_none() {
                base.insert(
                    id,
                    storage_input(
                        &mut fresh,
                        &format!("initial_{}", id.0),
                        &self.design.signal(id).ty,
                        false,
                    )?,
                );
            }
        }
        let mut values = base.clone();
        let mut constraints = Vec::new();
        let mut draws = 0;
        for (process, body, writes) in blocks {
            // Probe with symbolic placeholders even for declaration-initialized
            // variables: constant folding must not hide cross-block races.
            let mut probe = SymState {
                signals: probe_values.clone(),
                ..SymState::default()
            };
            self.execute(body, &mut probe, ExecutionContext::Initial)?;
            let mut roots: Vec<Term> = probe.constraints.into_iter().map(Into::into).collect();
            for id in &writes {
                roots.extend([probe.signals[id].payload(), probe.signals[id].special()]);
            }
            let dependencies: std::collections::HashSet<_> =
                reachable(&roots).into_iter().collect();
            for (&id, &owner) in &owners {
                let value = &probe_values[&id];
                if owner != process
                    && (dependencies.contains(&value.payload)
                        || (matches!(
                            value.special.node(),
                            crate::symbolic::formula::Node::Input(_)
                        ) && dependencies.contains(&value.special)))
                {
                    return Err(unsupported(
                        "initial blocks have cross-process read/write dependencies",
                    ));
                }
            }
            let mut state = SymState {
                signals: base.clone(),
                ..SymState::default()
            };
            let first_draw = self.next_urandom;
            self.execute(body, &mut state, ExecutionContext::Initial)?;
            draws += self.next_urandom - first_draw;
            for id in writes {
                values.insert(id, state.signals[&id].clone());
            }
            constraints.extend(state.constraints);
        }
        let source_assumptions = constraints.len();
        let mut predicate = self.formula.boolean(true);
        for condition in constraints {
            predicate = self.formula.and(predicate, condition);
        }
        // always_comb / always_latch run at time zero. History defaults remain
        // declaration/type defaults, independently of this settled runtime state.
        let values = self.settle_storage(values)?;
        for (id, value) in values {
            let value = decoders.get(&id).cloned().unwrap_or(value);
            let equal = self.formula.same_value(self.before[&id].clone(), value);
            predicate = self.formula.and(predicate, equal);
        }
        for (id, value) in step_inputs {
            self.inputs.get_mut(&id).unwrap().sampled = value;
        }
        Ok((predicate, source_assumptions, draws))
    }
}
