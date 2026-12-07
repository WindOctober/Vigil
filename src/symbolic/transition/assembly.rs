//! Assemble the atomic relation, observation frames, and separate initial relations.
use super::*;

#[derive(Clone)]
struct SettledFrames {
    execution_storage: BTreeMap<SignalId, Logic>,
    before: CombinationalFrame,
    execution: CombinationalFrame,
    after: CombinationalFrame,
}

/// No candidate IDs or borrowed design survive here. Only the checked RTL prefix
/// may be used to construct this snapshot.
pub(crate) struct RtlTransitionBase {
    system: TransitionSystem,
    frames: SettledFrames,
    net_constants: BTreeMap<SignalId, Logic>,
    before: BTreeMap<SignalId, Logic>,
    after: BTreeMap<SignalId, Logic>,
    drivers: BTreeMap<SignalId, Drivers>,
    settled_signals: BTreeSet<SignalId>,
    nba_decoders: BTreeSet<SignalId>,
    driver_dependencies: BTreeMap<SignalId, BTreeSet<SignalId>>,
    output_slices: BTreeMap<(ProcessId, SignalId), slicing::OutputSlice>,
    process_writes: BTreeMap<ProcessId, BTreeSet<SignalId>>,
    process_regions: BTreeMap<ProcessId, BTreeMap<SignalId, Vec<packed_writes::BitRange>>>,
    clocked: Vec<(ProcessId, TimingId, StatementId)>,
    implicit: Vec<implicit::Region>,
    implicit_reads: BTreeSet<SignalId>,
    observed_registers: BTreeSet<SignalId>,
    sampled_results: BTreeMap<ExprId, (usize, Logic)>,
    sample_defaults: BTreeMap<SignalId, Logic>,
}

impl RtlTransitionBase {
    pub(crate) fn build(
        design: &Design,
        options: TransitionOptions,
        cancellations: impl IntoIterator<Item = ExprId>,
        rigid_locals: &[VariableId],
        clocks: &[ClockSpec],
    ) -> Result<Self> {
        let mut b = Builder::new(design, options, clocks)?;
        b.allocate_rigid_locals(rigid_locals)?;
        let cones = b.cancellation_cones(cancellations)?;
        let conditions: Vec<_> = cones.keys().copied().collect();
        let (mut system, frames) = b.assemble(&conditions, &cones, true)?;
        system.schedule_clocks(design, clocks)?;
        Ok(Self {
            system,
            frames,
            net_constants: b.net_constants,
            before: b.before,
            after: b.after,
            drivers: b.drivers,
            settled_signals: b.settled_signals,
            nba_decoders: b.nba_decoders,
            driver_dependencies: b.driver_dependencies,
            output_slices: b.output_slices,
            process_writes: b.process_writes,
            process_regions: b.process_regions,
            clocked: b.clocked,
            implicit: b.implicit,
            implicit_reads: b.implicit_reads,
            observed_registers: b.observed_registers,
            sampled_results: b.sampled_results,
            sample_defaults: b.sample_defaults,
        })
    }

    pub(crate) fn instantiate(
        &self,
        design: &Design,
        requested: &[ExprId],
        probes: impl IntoIterator<Item = ExprId>,
    ) -> Result<TransitionSystem> {
        let mut sys = self.system.clone();
        let mut b = Builder {
            formula: sys.formula.clone(),
            inputs: sys.inputs.iter().map(|i| (i.signal, i.clone())).collect(),
            rate_inputs: sys.rate_inputs.clone(),
            event_inputs: sys.event_inputs.clone(),
            rigid_locals: sys.rigid_locals.clone(),
            histories: std::mem::take(&mut sys.histories),
            boundary_probes: probes.into_iter().collect(),
            net_constants: self.net_constants.clone(),
            before: self.before.clone(),
            after: self.after.clone(),
            drivers: self.drivers.clone(),
            settled_signals: self.settled_signals.clone(),
            nba_decoders: self.nba_decoders.clone(),
            driver_dependencies: self.driver_dependencies.clone(),
            output_slices: self.output_slices.clone(),
            process_writes: self.process_writes.clone(),
            process_regions: self.process_regions.clone(),
            clocked: self.clocked.clone(),
            implicit: self.implicit.clone(),
            implicit_reads: self.implicit_reads.clone(),
            observed_registers: self.observed_registers.clone(),
            sampled_results: self.sampled_results.clone(),
            sample_defaults: self.sample_defaults.clone(),
            ..Builder::empty(
                design,
                TransitionOptions {
                    input_domain: sys.input_domain,
                    undriven_nets: sys.net_semantics.mode,
                    ..Default::default()
                },
            )
        };
        b.allocate_observations()?;
        let start = b.histories.len();
        let frames = b.observation_frames(requested, &mut self.frames.clone())?;
        sys.pre_expressions = frames.before;
        sys.expressions = frames.execution;
        sys.post_expressions = frames.after;
        sys.observations_bound = b.observations.is_empty();
        if b.histories.len() > start {
            let (step, init) = b.finish_histories(start)?;
            sys.relation = b.formula.and(sys.relation, step);
            sys.transitions[0].relation = sys.relation.clone();
            for p in [
                &mut sys.declaration_initial,
                &mut sys.source_language.0,
                &mut sys.source_symbolic.0,
            ] {
                *p = b.formula.and(p.clone(), init.clone());
            }
        }
        sys.observations = b.observations;
        sys.histories = b.histories;
        Ok(sys)
    }
}

struct ExpressionFrames {
    before: BTreeMap<ExprId, Logic>,
    execution: BTreeMap<ExprId, Logic>,
    after: BTreeMap<ExprId, Logic>,
}

impl Builder<'_> {
    pub(super) fn finish(
        mut self,
        requested: &[ExprId],
        cancellation_cones: &BTreeMap<ExprId, BTreeSet<SignalId>>,
    ) -> Result<TransitionSystem> {
        Ok(self.assemble(requested, cancellation_cones, false)?.0)
    }

    fn assemble(
        &mut self,
        requested: &[ExprId],
        cancellation_cones: &BTreeMap<ExprId, BTreeSet<SignalId>>,
        warm: bool,
    ) -> Result<(TransitionSystem, SettledFrames)> {
        let decoders = self.with_previous_inputs(|b| b.initial_decoders())?;
        // External input changes settle before edge execution; NBA results settle
        // afterwards. Both passes share the same procedural ITE/write machinery.
        let old_sensitivity = if self.implicit.is_empty() {
            BTreeMap::new()
        } else {
            self.with_previous_inputs(|b| b.implicit_values())?
        };
        let previous_decodes = self.previous_nba_decodes()?;
        self.active_region = true;
        let execution_storage = self.settle_storage(self.before.clone())?;
        let (mut execution_storage, mut events) =
            self.run_implicit(old_sensitivity, execution_storage)?;
        // A combinational NBA cannot publish until the Active region finishes.
        execution_storage.extend(previous_decodes);
        let source_storage = std::mem::replace(&mut self.before, execution_storage.clone());
        let clocked_sampled = self.clocked_sampled_expressions();
        if !clocked_sampled.is_empty() {
            self.resolve_drivers()?;
            self.prepare_sample_defaults()?;
            let exec_storage = std::mem::replace(&mut self.before, source_storage.clone());
            self.with_previous_inputs(|b| {
                b.sampling_frame = Some(SamplingFrame::Before);
                for &id in &clocked_sampled {
                    b.pure_storage_expr(id, &SymState::default(), ExecutionContext::Combinational)?;
                }
                b.sampling_frame = None;
                Ok(())
            })?;
            self.before = exec_storage;
            self.sampling_frame = Some(SamplingFrame::Execution);
        }
        self.comb.clear();
        let before_commit = self.implicit_values()?;
        let mut queues = Vec::new();
        let (clock_events, mut next, clocked_assumptions) = self.clocked_updates(&mut queues)?;
        for id in &self.nba_decoders {
            next.remove(id);
        }
        self.sampling_frame = None;
        self.active_region = false;
        self.before = source_storage;
        self.comb.clear();
        let next = self.settle_storage(next)?;
        let (next, commit_events) = self.run_implicit(before_commit, next)?;
        events.extend(clock_events);
        events.extend(commit_events);
        let (driven_boundary, mut frames) = self.prepare_frames(execution_storage, warm)?;
        let ExpressionFrames {
            before: pre_expressions,
            execution: expressions,
            after: post_expressions,
        } = self.observation_frames(requested, &mut frames)?;
        if warm {
            frames.execution = self.comb.clone();
        }
        let commit_pulses = commits::pulses(
            &mut self.formula,
            &self.before,
            &expressions,
            cancellation_cones,
            queues,
        );
        let (history_relation, history_initial) = self.finish_histories(0)?;
        let input_protocol = self.raw_input_protocol();
        let (pre_domain, post_domain) = self.typed_storage_domains()?;
        let history_initial = self.formula.and(history_initial, pre_domain.clone());
        let domain = self.formula.and(pre_domain, post_domain);
        let mut relation = self.formula.and(history_relation, driven_boundary);
        relation = self.formula.and(relation, clocked_assumptions);
        relation = self.formula.and(relation, domain);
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
            processes: events
                .iter()
                .map(|event| event.process)
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect(),
        }];
        let (source_language, source_assumptions, language_draws) = self.source_initial(
            Uninitialized::LanguageDefault,
            &declaration_values,
            &decoders,
        )?;
        let (source_symbolic, _, symbolic_draws) =
            self.source_initial(Uninitialized::SymbolicBits, &declaration_values, &decoders)?;
        let source_language = self.formula.and(source_language, history_initial.clone());
        let source_symbolic = self.formula.and(source_symbolic, history_initial);
        // A directive in a constant-false procedural branch never starts.
        for p in self.design.properties().iter().filter(|p| p.procedural) {
            self.assertion_starts
                .entry(p.id)
                .or_insert_with(|| self.formula.boolean(false));
        }
        Ok((
            TransitionSystem {
                formula: self.formula.clone(),
                net_semantics: self.net_semantics.clone(),
                input_domain: self.options.input_domain,
                resets: std::mem::take(&mut self.options.resets),
                reset_mode: self.options.reset_mode,
                inputs: std::mem::take(&mut self.inputs).into_values().collect(),
                rate_inputs: std::mem::take(&mut self.rate_inputs),
                event_inputs: std::mem::take(&mut self.event_inputs),
                racing_processes: std::mem::take(&mut self.racing_processes),
                schedule_choices: std::mem::take(&mut self.schedule_choices),
                updates,
                histories: std::mem::take(&mut self.histories),
                observations_bound: self.observations.is_empty(),
                observations: std::mem::take(&mut self.observations),
                rigid_locals: std::mem::take(&mut self.rigid_locals),
                events,
                assertion_starts: std::mem::take(&mut self.assertion_starts),
                transitions,
                combinational: std::mem::take(&mut self.comb.signals),
                expressions,
                pre_expressions,
                post_expressions,
                commit_pulses,
                relation,
                input_protocol,
                declaration_initial: initial,
                clock_model: None,
                source_language: (source_language, language_draws),
                source_symbolic: (source_symbolic, symbolic_draws),
                initial_processes: self.initials.len(),
                source_assumptions,
            },
            frames,
        ))
    }

    fn resolve_drivers(&mut self) -> Result<()> {
        for id in self.drivers.keys().copied().collect::<Vec<_>>() {
            self.signal(id, &SymState::default(), ExecutionContext::Combinational)?;
        }
        Ok(())
    }

    fn prepare_frames(
        &mut self,
        execution_storage: BTreeMap<SignalId, Logic>,
        warm: bool,
    ) -> Result<(BoolTerm, SettledFrames)> {
        self.comb.clear();
        self.active_region = true;
        let source = std::mem::replace(&mut self.before, execution_storage);
        self.resolve_drivers()?;
        self.prepare_sample_defaults()?;
        let execution_storage = std::mem::replace(&mut self.before, source);
        self.active_region = false;
        let execution = std::mem::take(&mut self.comb);
        let (driven, before) = self.with_previous_inputs(|b| {
            let mut driven = b.formula.boolean(true);
            let settled = b.settle_storage(b.before.clone())?;
            for id in &b.settled_signals {
                let equal = b
                    .formula
                    .same_value(b.before[id].clone(), settled[id].clone());
                driven = b.formula.and(driven, equal);
            }
            if warm {
                b.resolve_drivers()?;
            }
            Ok((driven, std::mem::take(&mut b.comb)))
        })?;
        if warm {
            let source = std::mem::replace(&mut self.before, self.after.clone());
            self.resolve_drivers()?;
            self.before = source;
        }
        let after = std::mem::take(&mut self.comb);
        Ok((
            driven,
            SettledFrames {
                execution_storage,
                execution,
                before,
                after,
            },
        ))
    }

    fn evaluate(
        &mut self,
        frame: SamplingFrame,
        requested: &[ExprId],
    ) -> Result<BTreeMap<ExprId, Logic>> {
        self.sampling_frame = Some(frame);
        let mut values = BTreeMap::new();
        for &id in requested {
            values.insert(
                id,
                self.pure_storage_expr(id, &SymState::default(), ExecutionContext::Combinational)?,
            );
        }
        if frame != SamplingFrame::Execution {
            self.collect_probes(&mut values)?;
        }
        Ok(values)
    }

    fn observation_frames(
        &mut self,
        requested: &[ExprId],
        frames: &mut SettledFrames,
    ) -> Result<ExpressionFrames> {
        self.active_region = true;
        std::mem::swap(&mut self.before, &mut frames.execution_storage);
        std::mem::swap(&mut self.comb, &mut frames.execution);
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
        std::mem::swap(&mut self.before, &mut frames.execution_storage);
        let before = self.with_previous_inputs(|b| {
            std::mem::swap(&mut b.comb, &mut frames.before);
            let values = b.evaluate(SamplingFrame::Before, requested)?;
            std::mem::swap(&mut b.comb, &mut frames.before);
            Ok(values)
        })?;
        std::mem::swap(&mut self.before, &mut frames.execution_storage);
        let execution = self.evaluate(SamplingFrame::Execution, requested)?;
        for id in &self.nba_decoders {
            self.comb.signals.insert(*id, self.before[id].clone());
        }
        std::mem::swap(&mut self.before, &mut frames.execution_storage);
        std::mem::swap(&mut self.before, &mut self.after);
        std::mem::swap(&mut self.comb, &mut frames.after);
        self.active_region = false;
        let after = self.evaluate(SamplingFrame::After, requested)?;
        std::mem::swap(&mut self.comb, &mut frames.after);
        std::mem::swap(&mut self.before, &mut self.after);
        self.sampling_frame = None;
        Ok(ExpressionFrames {
            before,
            execution,
            after,
        })
    }

    fn collect_probes(&mut self, frame: &mut BTreeMap<ExprId, Logic>) -> Result<()> {
        // Evaluate projections at this settled boundary, even if a cached driver
        // means we never walked their AST. A probe cannot introduce monitor state.
        let prepared = self.sampled_results.len();
        for id in self.boundary_probes.iter().copied().collect::<Vec<_>>() {
            if let std::collections::btree_map::Entry::Vacant(slot) = frame.entry(id) {
                slot.insert(self.pure_storage_expr(
                    id,
                    &SymState::default(),
                    ExecutionContext::Combinational,
                )?);
            }
        }
        if self.sampled_results.len() != prepared {
            return Err(unsupported("probe requires unrequested sampled history"));
        }
        Ok(())
    }

    /// Evaluate with the previous boundary's input values and an isolated driver cache.
    /// Storage and the observation region are chosen by the caller.
    pub(super) fn with_previous_inputs<T>(
        &mut self,
        evaluate: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let cache = std::mem::take(&mut self.comb);
        let sampled: Vec<_> = self
            .inputs
            .values_mut()
            .map(|i| std::mem::replace(&mut i.sampled, i.before.clone()))
            .collect();
        let result = evaluate(self);
        for (input, value) in self.inputs.values_mut().zip(sampled) {
            input.sampled = value;
        }
        self.comb = cache;
        result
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

    fn clocked_sampled_expressions(&self) -> Vec<ExprId> {
        let mut out = Vec::new();
        let mut seen = BTreeSet::new();
        for &(_, _, body) in &self.clocked {
            self.collect_sampled_stmt(body, &mut seen, &mut out);
        }
        out
    }

    fn collect_sampled_stmt(
        &self,
        id: StatementId,
        seen: &mut BTreeSet<ExprId>,
        out: &mut Vec<ExprId>,
    ) {
        match self.design.statement(id) {
            Statement::Empty
            | Statement::Break
            | Statement::Continue
            | Statement::ConcurrentAssertion(_) => {}
            Statement::Expression(e) => self.collect_sampled_expr(*e, seen, out),
            Statement::Return(e) => {
                if let Some(e) = e {
                    self.collect_sampled_expr(*e, seen, out);
                }
            }
            Statement::VariableDecl(v) => {
                if let Some(e) = self.design.variable(*v).initializer {
                    self.collect_sampled_expr(e, seen, out);
                }
            }
            Statement::Block { statements, .. } => {
                for &s in statements {
                    self.collect_sampled_stmt(s, seen, out);
                }
            }
            Statement::Timed { statement, .. } => self.collect_sampled_stmt(*statement, seen, out),
            Statement::If {
                condition,
                then_branch,
                else_branch,
                ..
            } => {
                self.collect_sampled_expr(*condition, seen, out);
                self.collect_sampled_stmt(*then_branch, seen, out);
                if let Some(other) = else_branch {
                    self.collect_sampled_stmt(*other, seen, out);
                }
            }
            Statement::Case {
                subject,
                items,
                default,
                ..
            } => {
                self.collect_sampled_expr(*subject, seen, out);
                for item in items {
                    for m in &item.matches {
                        for e in m.operands() {
                            self.collect_sampled_expr(e, seen, out);
                        }
                    }
                    self.collect_sampled_stmt(item.body, seen, out);
                }
                if let Some(d) = default {
                    self.collect_sampled_stmt(*d, seen, out);
                }
            }
            Statement::For {
                initializers,
                condition,
                steps,
                body,
            } => {
                for &e in initializers.iter().chain(condition).chain(steps) {
                    self.collect_sampled_expr(e, seen, out);
                }
                self.collect_sampled_stmt(*body, seen, out);
            }
            Statement::ImmediateAssertion {
                condition, actions, ..
            } => {
                self.collect_sampled_expr(*condition, seen, out);
                for &s in actions.pass.iter().chain(&actions.fail) {
                    self.collect_sampled_stmt(s, seen, out);
                }
            }
            _ => {}
        }
    }

    fn collect_sampled_expr(&self, id: ExprId, seen: &mut BTreeSet<ExprId>, out: &mut Vec<ExprId>) {
        if !seen.insert(id) {
            return;
        }
        match &self.design.expression(id).kind {
            ExprKind::SampledValue(_) => out.push(id),
            ExprKind::Unary { operand, .. }
            | ExprKind::Member { value: operand, .. }
            | ExprKind::Cast { value: operand, .. }
            | ExprKind::IntegralCall {
                argument: operand, ..
            } => self.collect_sampled_expr(*operand, seen, out),
            ExprKind::Binary { left, right, .. } => {
                self.collect_sampled_expr(*left, seen, out);
                self.collect_sampled_expr(*right, seen, out);
            }
            ExprKind::Ternary {
                condition,
                when_true,
                when_false,
            } => {
                self.collect_sampled_expr(*condition, seen, out);
                self.collect_sampled_expr(*when_true, seen, out);
                self.collect_sampled_expr(*when_false, seen, out);
            }
            ExprKind::ElementSelect { value, index } => {
                self.collect_sampled_expr(*value, seen, out);
                self.collect_sampled_expr(*index, seen, out);
            }
            ExprKind::RangeSelect { value, selection } => {
                self.collect_sampled_expr(*value, seen, out);
                self.collect_sampled_expr(selection.left, seen, out);
                self.collect_sampled_expr(selection.right, seen, out);
            }
            ExprKind::Concat(parts)
            | ExprKind::AssignmentPattern(parts)
            | ExprKind::ArrayConstant(parts)
            | ExprKind::DiagnosticCall {
                arguments: parts, ..
            } => {
                for &p in parts {
                    self.collect_sampled_expr(p, seen, out);
                }
            }
            ExprKind::Replication { count, value } => {
                self.collect_sampled_expr(*count, seen, out);
                self.collect_sampled_expr(*value, seen, out);
            }
            ExprKind::Inside { value, items } => {
                self.collect_sampled_expr(*value, seen, out);
                for e in items.iter().flat_map(|i| i.operands()) {
                    self.collect_sampled_expr(e, seen, out);
                }
            }
            ExprKind::EnumStep {
                receiver, count, ..
            } => {
                self.collect_sampled_expr(*receiver, seen, out);
                if let Some(c) = count {
                    self.collect_sampled_expr(*c, seen, out);
                }
            }
            ExprKind::Assignment(a) => {
                self.collect_sampled_expr(a.value, seen, out);
            }
            ExprKind::Call { arguments, .. } => {
                for arg in arguments {
                    if let CallArgument::Input(e) = arg {
                        self.collect_sampled_expr(*e, seen, out);
                    }
                }
            }
            _ => {}
        }
    }
}
