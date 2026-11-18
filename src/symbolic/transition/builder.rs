//! Declare inputs, validate driver ownership, and allocate the stored RTL state.
use super::*;

impl<'a> Builder<'a> {
    pub(super) fn new(design: &'a Design, options: TransitionOptions) -> Result<Self> {
        let mode = options.undriven_nets;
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
        let mut b = Self {
            design,
            formula: Formula::default(),
            input_domain: options.input_domain,
            net_semantics: NetSemantics {
                mode,
                symbolic_signals: Vec::new(),
            },
            net_constants: BTreeMap::new(),
            inputs: BTreeMap::new(),
            before: BTreeMap::new(),
            after: BTreeMap::new(),
            drivers: BTreeMap::new(),
            latches: BTreeSet::new(),
            settling_latches: false,
            driver_dependencies: BTreeMap::new(),
            comb: BTreeMap::new(),
            visiting: BTreeSet::new(),
            process_writes: BTreeMap::new(),
            process_regions: BTreeMap::new(),
            clocked: Vec::new(),
            event_inputs: BTreeSet::new(),
            function_stack: BTreeSet::new(),
            initials: Vec::new(),
            clocked_access: None,
            histories: Vec::new(),
            observations: BTreeMap::new(),
            sampling_frame: None,
            sampled_results: BTreeMap::new(),
            sample_defaults: BTreeMap::new(),
            sampling_defaults: false,
            sampling_operand: false,
        };
        for &id in design.observation_variables() {
            let variable = design.variable(id);
            let (width, signed, four) = shape(&variable.ty)?;
            let before = b.formula.logic_input(
                &format!("observe_{}_pre", variable.name),
                width,
                signed,
                four,
            );
            let after = b.formula.logic_input(
                &format!("observe_{}_post", variable.name),
                width,
                signed,
                four,
            );
            b.observations.insert(id, (before, after));
        }
        b.register_inputs()?;
        b.register_continuous_drivers()?;
        let owners = b.register_processes()?;
        b.allocate_storage(&owners)?;
        b.classify_combinational_storage()?;
        b.validate_observers()?;
        Ok(b)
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
                        let (w, s, f) = shape(&signal.ty)?;
                        let f = f && self.input_domain == InputDomain::FourState;
                        self.inputs.insert(
                            signal.id,
                            Input {
                                signal: signal.id,
                                before: self.formula.logic_input(
                                    &format!("input_{}_old", signal.id.0),
                                    w,
                                    s,
                                    f,
                                ),
                                sampled: self.formula.logic_input(
                                    &format!("input_{}_sampled", signal.id.0),
                                    w,
                                    s,
                                    f,
                                ),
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
            if a.timing.is_some() || a.op.is_some() {
                return Err(unsupported("non-simple continuous assignment"));
            }
            let (id, low, ty) = self.continuous_destination(&a.target)?;
            groups.entry(id).or_default().push(ContinuousPiece {
                value: a.value,
                ty: ty.clone(),
                low,
            });
        }
        for (id, mut parts) in groups {
            parts.sort_unstable_by_key(|p| p.low);
            let mut end = 0u32;
            for p in &parts {
                if p.low != end {
                    return Err(unsupported(
                        "overlapping or incomplete continuous field drivers",
                    ));
                }
                end = end
                    .checked_add(shape(&p.ty)?.0)
                    .ok_or_else(|| unsupported("continuous field offset overflow"))?;
            }
            if end != shape(&design.signal(id).ty)?.0 {
                return Err(unsupported("incomplete continuous field drivers"));
            }
            parts.reverse();
            self.add_driver(id, Driver::Continuous(parts.into()))?;
        }
        Ok(())
    }

    fn continuous_destination(&self, target: &LValue) -> Result<(SignalId, u32, &VirType)> {
        match target {
            LValue::Signal(id) => Ok((*id, 0, &self.design.signal(*id).ty)),
            LValue::PackedMember { value, field } => {
                let (id, base, ty) = self.continuous_destination(value)?;
                let f = ty
                    .packed_field(*field)
                    .ok_or_else(|| unsupported("invalid continuous field"))?;
                let low = base
                    .checked_add(f.offset)
                    .ok_or_else(|| unsupported("continuous field offset overflow"))?;
                Ok((id, low, &f.ty))
            }
            _ => Err(unsupported(
                "continuous writes require whole signals or static packed fields",
            )),
        }
    }

    /// Track written bit ranges so disjoint writers remain legal, but overlaps fail.
    fn register_processes(&mut self) -> Result<BTreeMap<SignalId, Vec<packed_writes::BitRange>>> {
        let design = self.design;
        let mut owners: BTreeMap<SignalId, Vec<packed_writes::BitRange>> = BTreeMap::new();
        for process in design.processes() {
            if process.kind == ProcessKind::Initial {
                self.initials.push((process.id, process.body));
                continue;
            }
            let mut writes = BTreeSet::new();
            self.collect_writes(process.body, &mut writes)?;
            self.process_writes.insert(process.id, writes.clone());
            match process.kind {
                ProcessKind::AlwaysComb | ProcessKind::AlwaysLatch => {
                    for id in writes {
                        self.add_driver(id, Driver::Combinational(process.id))?;
                    }
                    if self.process_writes[&process.id].is_empty() {
                        crate::environment::combinational_assumptions(design, process)
                            .map_err(unsupported)?;
                    }
                }
                ProcessKind::AlwaysFF | ProcessKind::Always => {
                    let (timing, body) = self.outer_timing(process.body)?;
                    let mut regions = BTreeMap::new();
                    self.collect_write_regions(body, &mut regions)?;
                    for (&id, ranges) in &regions {
                        let existing = owners.entry(id).or_default();
                        if self.inputs.contains_key(&id)
                            || existing
                                .iter()
                                .any(|a| ranges.iter().any(|c| a.overlaps(*c)))
                        {
                            return Err(unsupported("input write or multiple procedural writers"));
                        }
                        existing.extend(ranges.iter().copied());
                    }
                    self.process_regions.insert(process.id, regions);
                    self.clocked.push((process.id, timing, body));
                }
                _ => {
                    return Err(unsupported(format!(
                        "process {:?} requires initialization or scheduling semantics",
                        process.kind
                    )));
                }
            }
        }
        Ok(owners)
    }

    /// Provisionally allocate procedural outputs; classification removes stateless ones.
    fn allocate_storage(
        &mut self,
        owners: &BTreeMap<SignalId, Vec<packed_writes::BitRange>>,
    ) -> Result<()> {
        let design = self.design;
        let mode = self.net_semantics.mode;
        for signal in design.signals() {
            let (w, s, f) = shape(&signal.ty)?;
            if self.inputs.contains_key(&signal.id) {
                continue;
            }
            if self.drivers.contains_key(&signal.id) {
                if owners.contains_key(&signal.id) {
                    return Err(unsupported(
                        "mixed continuous/combinational and clocked drivers",
                    ));
                }
                if matches!(self.drivers[&signal.id], Driver::Continuous(_))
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
                if matches!(self.drivers[&signal.id], Driver::Continuous(_)) {
                    continue;
                }
            }
            if matches!(signal.storage, SignalStorage::Net(_)) {
                if owners.contains_key(&signal.id) {
                    return Err(unsupported("procedural write to a net"));
                }
                self.undriven_net(signal, mode)?;
                continue;
            }
            self.before.insert(
                signal.id,
                self.formula
                    .logic_input(&format!("state_{}_pre", signal.id.0), w, s, f),
            );
            self.after.insert(
                signal.id,
                self.formula
                    .logic_input(&format!("state_{}_post", signal.id.0), w, s, f),
            );
        }
        Ok(())
    }

    fn validate_observers(&mut self) -> Result<()> {
        let design = self.design;
        // Static properties remain observers, not transition assumptions. Refuse
        // action blocks that can mutate design state; diagnostic-only actions do
        // not alter this hardware-state projection (simulation termination is not modeled).
        crate::environment::extract(design, None).map_err(unsupported)?;
        for property in design.properties() {
            for action in property.actions.pass.iter().chain(&property.actions.fail) {
                self.check_observer(*action)?;
            }
        }
        Ok(())
    }

    fn add_driver(&mut self, id: SignalId, driver: Driver) -> Result<()> {
        if self.inputs.contains_key(&id) || self.drivers.insert(id, driver).is_some() {
            return Err(unsupported("multiple drivers or a driver on an input"));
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
