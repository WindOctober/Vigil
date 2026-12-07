//! Declare inputs, validate driver ownership, and allocate the stored RTL state.
use super::*;

impl<'a> Builder<'a> {
    pub(super) fn new(
        design: &'a Design,
        options: TransitionOptions,
        clocks: &[ClockSpec],
    ) -> Result<Self> {
        if design
            .instances()
            .iter()
            .filter(|i| design.scope(i.scope).parent == Some(ScopeId::ROOT))
            .count()
            != 1
        {
            return Err(unsupported(
                "transition construction requires one elaborated top instance",
            ));
        }
        let mut b = Self::empty(design, options);
        b.rate_inputs = clocking::rate_owners(design, clocks)?.into_keys().collect();
        // A rate driver is itself an external FF, even when no DUT process
        // listens to its clock. Raw startup still separates edge and data steps.
        for spec in clocks {
            if let ClockSpec::Config(c) = spec
                && !c.rate_inputs.is_empty()
            {
                b.event_inputs.extend(
                    design
                        .top_input_signals()
                        .filter(|&id| design.signal(id).name == c.signal),
                );
            }
        }
        b.allocate_observations()?;
        b.register_inputs()?;
        b.register_continuous_drivers()?;
        b.register_processes()?;
        b.allocate_storage()?;
        b.classify_combinational_storage()?;
        b.validate_implicit_regions()?;
        b.validate_nba_decoders()?;
        b.validate_observers()?;
        Ok(b)
    }

    pub(super) fn allocate_observations(&mut self) -> Result<()> {
        let design = self.design;
        for &id in design.observation_variables() {
            let variable = design.variable(id);
            let mut slot = |frame| {
                storage_input(
                    &mut self.formula,
                    &format!("observe_{}_{frame}", variable.name),
                    &variable.ty,
                    true,
                )
            };
            let before = slot("pre")?;
            let after = slot("post")?;
            self.observations.insert(id, (before, after));
        }
        Ok(())
    }

    pub(super) fn cancellation_cones(
        &mut self,
        conditions: impl IntoIterator<Item = ExprId>,
    ) -> Result<BTreeMap<ExprId, BTreeSet<SignalId>>> {
        let mut cones = BTreeMap::new();
        for id in conditions.into_iter().collect::<BTreeSet<_>>() {
            let cone = self.cancellation_registers(id)?;
            self.observed_registers.extend(&cone);
            cones.insert(id, cone);
        }
        Ok(cones)
    }

    pub(super) fn allocate_rigid_locals(&mut self, locals: &[VariableId]) -> Result<()> {
        for &id in locals {
            let variable = self.design.variable(id);
            let (width, signed, four) = shape(&variable.ty)?;
            let value = self.formula.logic_input(
                &format!("local_{}_{}", variable.name, id.0),
                width,
                signed,
                four,
            );
            self.rigid_locals.insert(id, value);
        }
        Ok(())
    }

    pub(super) fn empty(design: &'a Design, options: TransitionOptions) -> Self {
        Self {
            design,
            formula: Formula::default(),
            net_semantics: NetSemantics {
                mode: options.undriven_nets,
                symbolic_signals: Vec::new(),
            },
            options,
            net_constants: BTreeMap::new(),
            inputs: BTreeMap::new(),
            before: BTreeMap::new(),
            after: BTreeMap::new(),
            drivers: BTreeMap::new(),
            settled_signals: BTreeSet::new(),
            nba_decoders: BTreeSet::new(),
            settling: false,
            driver_dependencies: BTreeMap::new(),
            comb: CombinationalFrame::default(),
            visiting: BTreeMap::new(),
            part_skip: BTreeSet::new(),
            comb_output: None,
            output_slices: BTreeMap::new(),
            process_writes: BTreeMap::new(),
            process_regions: BTreeMap::new(),
            assertion_starts: BTreeMap::new(),
            clocked: Vec::new(),
            implicit: Vec::new(),
            implicit_reads: BTreeSet::new(),
            active_region: false,
            rate_inputs: BTreeSet::new(),
            event_inputs: BTreeSet::new(),
            function_stack: BTreeSet::new(),
            checked_callees: Default::default(),
            loop_budget: None,
            scratch_probe: None,
            lvalue_read: None,
            next_urandom: 0,
            initials: Vec::new(),
            clocked_access: None,
            racing_processes: Vec::new(),
            schedule_choices: Vec::new(),
            histories: Vec::new(),
            observations: BTreeMap::new(),
            rigid_locals: BTreeMap::new(),
            sampling_frame: None,
            boundary_probes: BTreeSet::new(),
            observed_registers: BTreeSet::new(),
            sampled_results: BTreeMap::new(),
            sample_defaults: BTreeMap::new(),
            sampling_defaults: false,
            sampling_operand: false,
        }
    }

    /// Bind external inputs before registering drivers or allocating storage.
    fn register_inputs(&mut self) -> Result<()> {
        let design = self.design;
        for instance in design.instances() {
            let top = design.scope(instance.scope).parent == Some(ScopeId::ROOT);
            for port in &instance.ports {
                if !top && port.direction == PortDirection::Input && port.connection.is_none() {
                    return Err(unsupported("unconnected nested input port"));
                }
                match port.direction {
                    PortDirection::Input if top => {
                        let signal = design.signal(port.internal);
                        let (_, _, f) = storage_shape(&signal.ty)?;
                        let f = f && self.options.input_domain == InputDomain::FourState;
                        self.inputs.insert(
                            signal.id,
                            Input {
                                signal: signal.id,
                                before: storage_input(
                                    &mut self.formula,
                                    &format!("input_{}_old", signal.id.0),
                                    &signal.ty,
                                    f,
                                )?,
                                sampled: storage_input(
                                    &mut self.formula,
                                    &format!("input_{}_sampled", signal.id.0),
                                    &signal.ty,
                                    f,
                                )?,
                            },
                        );
                    }
                    PortDirection::Input | PortDirection::Output => {}
                    _ => return Err(unsupported("inout/ref ports require resolution semantics")),
                }
            }
        }
        Ok(())
    }

    fn register_continuous_drivers(&mut self) -> Result<()> {
        let design = self.design;
        let mut groups: BTreeMap<SignalId, Vec<ContinuousPiece>> = BTreeMap::new();
        for driver in design.continuous_assignments() {
            if driver.delay.is_some() || driver.strength.is_some() {
                return Err(unsupported("delayed/strength-qualified continuous driver"));
            }
            let ExprKind::Assignment(a) = &design.expression(driver.assignment).kind else {
                return Err(unsupported("invalid continuous assignment"));
            };
            if a.timing.is_some() || a.compound {
                return Err(unsupported("non-simple continuous assignment"));
            }
            for (id, piece) in self.continuous_destinations(driver.id, &a.target, a.value)? {
                groups.entry(id).or_default().push(piece);
            }
        }
        for (id, mut parts) in groups {
            parts.sort_unstable_by_key(|p| p.dest.low);
            let mut end = 0u32;
            for p in &parts {
                if p.dest.low < end {
                    return Err(unsupported(
                        "overlapping continuous drivers require net resolution",
                    ));
                }
                end = p.dest.low + p.dest.width;
            }
            if self.inputs.contains_key(&id) {
                return Err(unsupported(format!(
                    "driver on input {}",
                    design.signal(id).name
                )));
            }
            parts.reverse();
            self.drivers.entry(id).or_default().continuous = parts.into();
        }
        Ok(())
    }

    /// Track written bit ranges so disjoint writers remain legal, but overlaps fail.
    fn register_processes(&mut self) -> Result<()> {
        let design = self.design;
        let mut owners: BTreeMap<SignalId, Vec<WriteRegion>> = BTreeMap::new();
        for process in design.processes() {
            if process.kind == ProcessKind::Initial {
                self.initials.push((process.id, process.body));
                continue;
            }
            let body =
                match process.kind {
                    ProcessKind::AlwaysFF | ProcessKind::Always => {
                        let (timing, body) = self.outer_timing(process.body)?;
                        if let TimingControlKind::ImplicitEvent { signals } =
                            &design.timing(timing).kind
                        {
                            let reads = signals.as_ref().ok_or_else(|| unsupported(
                            "unresolved or dynamic @* sensitivity requires event scheduling"
                        ))?;
                            self.implicit.push(implicit::Region {
                                process: process.id,
                                timing,
                                body,
                                reads: reads.clone(),
                                layer: 0,
                            });
                        } else {
                            self.clocked.push((process.id, timing, body));
                        }
                        body
                    }
                    ProcessKind::AlwaysComb | ProcessKind::AlwaysLatch => process.body,
                    _ => {
                        return Err(unsupported(format!(
                            "process {:?} requires initialization or scheduling semantics",
                            process.kind
                        )));
                    }
                };
            let mut regions = BTreeMap::new();
            self.collect_write_regions(body, &mut regions)?;
            for (&id, rs) in regions.iter_mut() {
                rs.sort_unstable();
                rs.dedup();
                let prior = owners.entry(id).or_default();
                if prior.iter().any(|r| rs.iter().any(|s| r.overlaps(s))) {
                    return Err(unsupported(format!(
                        "multiple procedural writers for overlapping bits of {}",
                        design.signal(id).name
                    )));
                }
                prior.extend(rs.iter().cloned());
            }
            let mut regions = self.projection_regions(&regions)?;
            for spans in regions.values_mut() {
                spans.sort_unstable();
                spans.dedup_by(|b, a| {
                    if !a.overlaps(*b) {
                        return false;
                    }
                    a.width = a.width.max(b.low + b.width - a.low);
                    true
                });
            }
            for (&id, ranges) in &regions {
                let signal = design.signal(id);
                if self.inputs.contains_key(&id) || matches!(signal.storage, SignalStorage::Net(_))
                {
                    return Err(unsupported(format!(
                        "procedural drive on input or net {}",
                        signal.name
                    )));
                }
                if let Some(group) = self.drivers.get(&id) {
                    for part in group.continuous.iter() {
                        if ranges.iter().any(|r| r.overlaps(part.dest)) {
                            return Err(unsupported(format!(
                                "overlapping continuous and procedural drivers for {}",
                                signal.name
                            )));
                        }
                    }
                }
            }
            self.process_writes
                .insert(process.id, regions.keys().copied().collect());
            if matches!(
                process.kind,
                ProcessKind::AlwaysComb | ProcessKind::AlwaysLatch
            ) {
                if process.kind == ProcessKind::AlwaysComb && regions.len() == 1 {
                    self.register_nba_decoder(process, *regions.keys().next().unwrap())?;
                }
                if regions.len() > 1 {
                    self.plan_comb_outputs(process.id, regions.keys().copied())?;
                }
                for &id in regions.keys() {
                    self.drivers
                        .entry(id)
                        .or_default()
                        .combinational
                        .push(process.id);
                }
                if self.process_writes[&process.id].is_empty() {
                    crate::environment::combinational_assumptions(design, process)
                        .map_err(unsupported)?;
                }
            }
            self.process_regions.insert(process.id, regions);
        }
        Ok(())
    }

    /// Provisionally allocate procedural outputs; classification removes stateless ones.
    fn allocate_storage(&mut self) -> Result<()> {
        let design = self.design;
        let mode = self.net_semantics.mode;
        for signal in design.signals() {
            let (w, _, f) = storage_shape(&signal.ty)?;
            if self.inputs.contains_key(&signal.id) {
                continue;
            }
            if let Some(group) = self.drivers.get(&signal.id) {
                if !group.continuous.is_empty()
                    && let SignalStorage::Variable {
                        initializer: Some(_),
                        ..
                    } = signal.storage
                {
                    return Err(unsupported(
                        "initialized combinational variable requires time-zero scheduling",
                    ));
                }
                if let SignalStorage::Net(kind) = signal.storage
                    && !matches!(kind, NetKind::Wire | NetKind::Tri | NetKind::UWire)
                {
                    return Err(unsupported("resolved/pull net kind"));
                }
                if group.combinational.is_empty() {
                    let driven: u32 = group.continuous.iter().map(|p| p.dest.width).sum();
                    if driven == w {
                        continue;
                    }
                    if matches!(signal.storage, SignalStorage::Net(_)) {
                        if mode == UndrivenNets::Symbolic {
                            return Err(unsupported("partially driven symbolic nets"));
                        }
                        continue;
                    }
                    self.settled_signals.insert(signal.id);
                }
            }
            if matches!(signal.storage, SignalStorage::Net(_)) {
                self.undriven_net(signal, mode)?;
                continue;
            }
            self.before.insert(
                signal.id,
                storage_input(
                    &mut self.formula,
                    &format!("state_{}_pre", signal.id.0),
                    &signal.ty,
                    f,
                )?,
            );
            self.after.insert(
                signal.id,
                storage_input(
                    &mut self.formula,
                    &format!("state_{}_post", signal.id.0),
                    &signal.ty,
                    f,
                )?,
            );
        }
        Ok(())
    }

    fn validate_observers(&mut self) -> Result<()> {
        let design = self.design;
        // Static properties remain observers, not transition assumptions. Refuse
        // action blocks that can mutate design state; diagnostic-only actions do
        // not alter this hardware-state projection.
        crate::environment::extract(design, None).map_err(unsupported)?;
        for property in design.properties() {
            if !property.actions.is_diagnostic_only(design) {
                return Err(unsupported(
                    "concurrent assertion action may have side effects or require scheduling",
                ));
            }
        }
        Ok(())
    }

    fn outer_timing(&self, id: StatementId) -> Result<(TimingId, StatementId)> {
        match self.design.statement(id) {
            Statement::Timed { timing, statement } => Ok((*timing, *statement)),
            Statement::Block {
                kind: StatementBlockKind::Sequential,
                statements,
                ..
            } if statements.len() == 1 => self.outer_timing(statements[0]),
            _ => Err(unsupported("clocked process needs one outer event control")),
        }
    }
}
