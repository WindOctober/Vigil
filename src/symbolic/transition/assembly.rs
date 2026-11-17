//! Assemble the atomic relation, observation frames, and separate initial relations.
use super::*;

struct ExpressionFrames {
    before: BTreeMap<ExprId, Logic>,
    execution: BTreeMap<ExprId, Logic>,
    after: BTreeMap<ExprId, Logic>,
}

impl Builder<'_> {
    pub(super) fn finish(mut self, requested: &[ExprId]) -> Result<TransitionSystem> {
        // External input changes settle before edge execution; NBA results settle
        // afterwards. Both passes share the same procedural ITE/write machinery.
        let execution_storage = self.settle_latches(self.before.clone())?;
        let source_storage = std::mem::replace(&mut self.before, execution_storage.clone());
        let (events, next) = self.clocked_updates()?;
        self.before = source_storage;
        self.validate_latch_events()?;
        let next = self.settle_latches(next)?;
        let ExpressionFrames {
            before: pre_expressions,
            execution: expressions,
            after: post_expressions,
        } = self.observation_frames(requested, execution_storage)?;
        let (history_relation, history_initial) = self.finish_histories()?;
        let input_protocol = self.raw_input_protocol();
        let mut relation = history_relation;
        let mut initial = history_initial.clone();
        let mut declaration_values = BTreeMap::new();
        let mut updates = Vec::new();
        for (id, before) in self.before.clone() {
            let after = self.after[&id].clone();
            let value = next[&id].clone();
            let eq = self.formula.same_value(after.clone(), value.clone());
            relation = self.formula.and(relation, eq);
            let signal = self.design.signal(id);
            let SignalStorage::Variable { .. } = signal.storage else {
                unreachable!()
            };
            let initial_value = self.sample_defaults[&id].clone();
            let eq = self
                .formula
                .same_value(before.clone(), initial_value.clone());
            initial = self.formula.and(initial, eq);
            declaration_values.insert(id, initial_value);
            updates.push(Update {
                signal: id,
                before,
                after,
                value,
            });
        }
        let transitions = vec![TransitionEdge {
            id: TransitionId(0),
            relation: relation.clone(),
            updates: updates
                .iter()
                .map(|u| (u.signal, u.value.clone()))
                .collect(),
            processes: events.iter().map(|event| event.process).collect(),
        }];
        let source_language =
            self.source_initial(Uninitialized::LanguageDefault, &declaration_values)?;
        let source_symbolic =
            self.source_initial(Uninitialized::SymbolicBits, &declaration_values)?;
        let source_assumptions = source_language.1;
        let source_language = self.formula.and(source_language.0, history_initial.clone());
        let source_symbolic = self.formula.and(source_symbolic.0, history_initial);
        Ok(TransitionSystem {
            formula: self.formula,
            net_semantics: self.net_semantics,
            input_domain: self.input_domain,
            inputs: self.inputs.into_values().collect(),
            event_inputs: self.event_inputs,
            updates,
            histories: self.histories,
            observations_bound: self.observations.is_empty(),
            observations: self.observations,
            events,
            transitions,
            combinational: self.comb,
            expressions,
            pre_expressions,
            post_expressions,
            relation,
            input_protocol,
            declaration_initial: initial,
            clock_model: None,
            source_language,
            source_symbolic,
            initial_processes: self.initials.len(),
            source_assumptions,
        })
    }

    /// Evaluate each observation in its own input/storage frame. Cache swaps are
    /// semantic: a combinational value computed in one frame cannot serve another.
    fn observation_frames(
        &mut self,
        requested: &[ExprId],
        execution_storage: BTreeMap<SignalId, Logic>,
    ) -> Result<ExpressionFrames> {
        self.comb.clear();
        let source_storage = std::mem::replace(&mut self.before, execution_storage);
        // Resolve every driver, not just the cone reached by one property.
        for id in self.drivers.keys().copied().collect::<Vec<_>>() {
            self.signal(id, &SymState::default(), ExecutionContext::Combinational)?;
        }
        self.prepare_sample_defaults()?;
        // Sampled calls in disable conditions need a distinct Observed-region
        // view, not the prospective next-boundary view below. Retain rejection
        // until that mixed sampled/unsampled evaluation is implemented.
        for temporal in &self.design.temporals {
            if let TemporalExprKind::DisableIff { condition, .. } = temporal.kind
                && requested.contains(&condition)
            {
                self.pure_expr(
                    condition,
                    &SymState::default(),
                    ExecutionContext::Combinational,
                )?;
            }
        }
        let execution_combinational = std::mem::take(&mut self.comb);
        let execution_storage = std::mem::replace(&mut self.before, source_storage);
        let sampled_inputs: Vec<_> = self
            .inputs
            .iter()
            .map(|(&id, input)| (id, input.sampled.clone()))
            .collect();
        for input in self.inputs.values_mut() {
            input.sampled = input.before.clone();
        }
        self.sampling_frame = Some(SamplingFrame::Before);
        let mut pre_expressions = BTreeMap::new();
        for &id in requested {
            pre_expressions.insert(
                id,
                self.pure_expr(id, &SymState::default(), ExecutionContext::Combinational)?,
            );
        }
        for (id, sampled) in sampled_inputs {
            self.inputs.get_mut(&id).unwrap().sampled = sampled;
        }
        self.comb = execution_combinational;
        let source_storage = std::mem::replace(&mut self.before, execution_storage);
        self.sampling_frame = Some(SamplingFrame::Execution);
        let mut expressions = BTreeMap::new();
        for &id in requested {
            expressions.insert(
                id,
                self.pure_expr(id, &SymState::default(), ExecutionContext::Combinational)?,
            );
        }
        let pre_combinational = std::mem::take(&mut self.comb);
        self.sampling_frame = Some(SamplingFrame::After);
        self.before = self.after.clone();
        let mut post_expressions = BTreeMap::new();
        for &id in requested {
            post_expressions.insert(
                id,
                self.pure_expr(id, &SymState::default(), ExecutionContext::Combinational)?,
            );
        }
        self.before = source_storage;
        self.comb = pre_combinational;
        self.sampling_frame = None;
        Ok(ExpressionFrames {
            before: pre_expressions,
            execution: expressions,
            after: post_expressions,
        })
    }

    /// Event inputs and ordinary data may change in separate atomic steps only.
    fn raw_input_protocol(&mut self) -> BoolTerm {
        let mut events_unchanged = self.formula.boolean(true);
        let mut data_unchanged = self.formula.boolean(true);
        for input in self.inputs.values() {
            let same = self
                .formula
                .same_value(input.before.clone(), input.sampled.clone());
            if self.event_inputs.contains(&input.signal) {
                events_unchanged = self.formula.and(events_unchanged, same);
            } else {
                data_unchanged = self.formula.and(data_unchanged, same);
            }
        }
        self.formula.or(events_unchanged, data_unchanged)
    }
}
