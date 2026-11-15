//! Atomic, settled-input RTL steps. This is not a delta-cycle simulator.

use std::collections::{BTreeMap, BTreeSet};

use super::formula::{Formula, Term};
use super::logic::{Logic, shape};
use super::{Result, SymbolicError};
use crate::vir::*;

mod clocking;
mod edges;
mod execution;
mod expressions;
mod functions;
mod initialization;
mod nets;
mod options;
pub use nets::{NetSemantics, UndrivenNets};
pub use options::{InputDomain, TransitionOptions};
mod source_initialization;
pub use clocking::{ClockModel, ClockPhase, ClockingInfo};
pub use edges::{TransitionEdge, TransitionId, event_condition};
pub use initialization::{
    InitialOptions, InitialPredicate, Initialization, InitializationSource, Uninitialized,
};

#[derive(Clone, Debug)]
pub struct Input {
    pub signal: SignalId,
    /// Input value at the preceding settled boundary (for event detection).
    pub before: Logic,
    /// Input value used for execution and at the target boundary. This is not
    /// the SVA sample. For non-clock inputs, the synchronous scheduler holds it
    /// equal to `before` during execution and permits changes during preparation.
    pub sampled: Logic,
}

#[derive(Clone, Debug)]
pub struct Update {
    pub signal: SignalId,
    pub before: Logic,
    pub after: Logic,
    /// Depends only on pre-state storage and step inputs, never on post-state.
    pub value: Logic,
}

#[derive(Clone, Debug)]
pub struct ProcessEvent {
    pub process: ProcessId,
    pub timing: TimingId,
    pub guard: Term,
    /// Updates when this event is enabled, without the outer stuttering ITE.
    pub updates: BTreeMap<SignalId, Logic>,
}

#[derive(Clone, Debug)]
pub struct TransitionSystem {
    pub input_domain: InputDomain,
    pub net_semantics: NetSemantics,
    pub formula: Formula,
    pub inputs: Vec<Input>,
    pub updates: Vec<Update>,
    /// Process-level scheduling information, not alternative global transitions.
    pub events: Vec<ProcessEvent>,
    /// Numbered complete transitions of the one-control-location concrete model.
    /// Their union is `relation`; the current atomic-step implementation emits T0.
    pub transitions: Vec<TransitionEdge>,
    /// Combinational observations evaluated using pre-state and sampled inputs.
    pub combinational: BTreeMap<SignalId, Logic>,
    /// Requested pure expressions evaluated in the same pre-state environment.
    pub expressions: BTreeMap<ExprId, Logic>,
    /// Settled source boundary: pre-state storage and preceding input values.
    /// Unlike `expressions`, this frame composes with the previous step's target.
    pub pre_expressions: BTreeMap<ExprId, Logic>,
    /// The same expressions evaluated in post-state, with combinational drivers
    /// re-evaluated and the step's sampled inputs held fixed.
    pub post_expressions: BTreeMap<ExprId, Logic>,
    pub relation: Term,
    /// Stable-data protocol for raw clock/reset events. Applied by the running
    /// synchronous scheduler and optionally by explicit startup sequences.
    pub input_protocol: Term,
    /// Declaration defaults / constant initializers only, before reset or events.
    /// Exported separately and never assumed by the transition relation.
    pub declaration_initial: Term,
    /// Running clock protocol and scheduler state, separate from raw RTL events.
    pub clock_model: Option<ClockModel>,
    source_language: Term,
    source_symbolic: Term,
    initial_processes: usize,
    source_assumptions: usize,
}

impl TransitionSystem {
    pub fn from_design(design: &Design) -> Result<Self> {
        Self::with_expressions(design, &[])
    }

    pub fn with_expressions(design: &Design, expressions: &[ExprId]) -> Result<Self> {
        Self::with_options(design, expressions, TransitionOptions::default())
    }

    pub fn with_options(
        design: &Design,
        expressions: &[ExprId],
        options: TransitionOptions,
    ) -> Result<Self> {
        Builder::new(design, options)?.finish(expressions)
    }

    pub fn with_net_mode(
        design: &Design,
        expressions: &[ExprId],
        mode: UndrivenNets,
    ) -> Result<Self> {
        Self::with_options(design, expressions, mode.into())
    }
}

#[derive(Clone, Copy)]
enum Driver {
    Continuous(ExprId),
    Combinational(ProcessId),
}

#[derive(Clone, Default)]
struct Environment {
    signals: BTreeMap<SignalId, Logic>,
    locals: BTreeMap<VariableId, Logic>,
    pending: BTreeMap<SignalId, Logic>,
    initializing: bool,
    constraints: Vec<Term>,
}

struct Builder<'a> {
    input_domain: InputDomain,
    net_semantics: NetSemantics,
    net_constants: BTreeMap<SignalId, Logic>,
    design: &'a Design,
    formula: Formula,
    inputs: BTreeMap<SignalId, Input>,
    before: BTreeMap<SignalId, Logic>,
    after: BTreeMap<SignalId, Logic>,
    drivers: BTreeMap<SignalId, Driver>,
    comb: BTreeMap<SignalId, Logic>,
    visiting: BTreeSet<SignalId>,
    process_writes: BTreeMap<ProcessId, BTreeSet<SignalId>>,
    clocked: Vec<(ProcessId, TimingId, StatementId)>,
    event_inputs: BTreeSet<SignalId>,
    function_stack: BTreeSet<FunctionId>,
    initials: Vec<(ProcessId, StatementId)>,
}

fn unsupported(message: impl Into<String>) -> SymbolicError {
    SymbolicError(message.into())
}

impl<'a> Builder<'a> {
    fn new(design: &'a Design, options: TransitionOptions) -> Result<Self> {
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
            input_domain: options.input_domain,
            net_semantics: NetSemantics {
                mode: options.undriven_nets,
                symbolic_signals: Vec::new(),
            },
            net_constants: BTreeMap::new(),
            design,
            formula: Formula::default(),
            inputs: BTreeMap::new(),
            before: BTreeMap::new(),
            after: BTreeMap::new(),
            drivers: BTreeMap::new(),
            comb: BTreeMap::new(),
            visiting: BTreeSet::new(),
            process_writes: BTreeMap::new(),
            clocked: Vec::new(),
            event_inputs: BTreeSet::new(),
            function_stack: BTreeSet::new(),
            initials: Vec::new(),
        };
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
                        let f = f && options.input_domain == InputDomain::FourState;
                        b.inputs.insert(
                            signal.id,
                            Input {
                                signal: signal.id,
                                before: b.formula.logic_input(
                                    &format!("input_{}_old", signal.id.0),
                                    w,
                                    s,
                                    f,
                                ),
                                sampled: b.formula.logic_input(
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
        for driver in design.continuous_assignments() {
            if driver.delay.is_some() || driver.strength.is_some() {
                return Err(unsupported("delayed/strength-qualified continuous driver"));
            }
            let ExprKind::Assignment(a) = &design.expression(driver.assignment).kind else {
                return Err(unsupported("invalid continuous assignment"));
            };
            let LValue::Signal(id) = a.target else {
                return Err(unsupported(
                    "continuous writes require a whole packed signal",
                ));
            };
            if a.timing.is_some() || a.op.is_some() {
                return Err(unsupported("non-simple continuous assignment"));
            }
            b.add_driver(id, Driver::Continuous(a.value))?;
        }
        let mut owners = BTreeMap::new();
        for process in design.processes() {
            if process.kind == ProcessKind::Initial {
                b.initials.push((process.id, process.body));
                continue;
            }
            let mut writes = BTreeSet::new();
            b.collect_writes(process.body, &mut writes)?;
            b.process_writes.insert(process.id, writes.clone());
            match process.kind {
                ProcessKind::AlwaysComb => {
                    for id in writes {
                        b.add_driver(id, Driver::Combinational(process.id))?;
                    }
                    if b.process_writes[&process.id].is_empty() {
                        crate::environment::combinational_assumptions(design, process)
                            .map_err(unsupported)?;
                    }
                }
                ProcessKind::AlwaysFF | ProcessKind::Always => {
                    let (timing, body) = b.outer_timing(process.body)?;
                    for id in writes {
                        if b.inputs.contains_key(&id) || owners.insert(id, process.id).is_some() {
                            return Err(unsupported("input write or multiple procedural writers"));
                        }
                    }
                    b.clocked.push((process.id, timing, body));
                }
                _ => {
                    return Err(unsupported(format!(
                        "process {:?} requires initialization or scheduling semantics",
                        process.kind
                    )));
                }
            }
        }
        for signal in design.signals() {
            let (w, s, f) = shape(&signal.ty)?;
            if b.inputs.contains_key(&signal.id) {
                continue;
            }
            if b.drivers.contains_key(&signal.id) {
                if owners.contains_key(&signal.id) {
                    return Err(unsupported(
                        "mixed continuous/combinational and clocked drivers",
                    ));
                }
                if let SignalStorage::Variable {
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
                continue;
            }
            if matches!(signal.storage, SignalStorage::Net(_)) {
                b.undriven_net(signal, options.undriven_nets)?;
                continue;
            }
            b.before.insert(
                signal.id,
                b.formula
                    .logic_input(&format!("state_{}_pre", signal.id.0), w, s, f),
            );
            b.after.insert(
                signal.id,
                b.formula
                    .logic_input(&format!("state_{}_post", signal.id.0), w, s, f),
            );
        }
        // Static properties remain observers, not transition assumptions. Refuse
        // action blocks that can mutate design state; diagnostic-only actions do
        // not alter this hardware-state projection (simulation termination is not modeled).
        crate::environment::extract(design, None).map_err(unsupported)?;
        for property in design.properties() {
            for action in property.actions.pass.iter().chain(&property.actions.fail) {
                b.check_observer(*action)?;
            }
        }
        Ok(b)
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

    fn signal(&mut self, id: SignalId, env: &Environment) -> Result<Logic> {
        if let Some(value) = self.net_constants.get(&id) {
            return Ok(value.clone());
        }
        if let Some(v) = env.signals.get(&id) {
            return Ok(v.clone());
        }
        if let Some(v) = self.inputs.get(&id) {
            return Ok(v.sampled.clone());
        }
        if let Some(v) = self.before.get(&id) {
            return Ok(v.clone());
        }
        if env.initializing {
            return Err(unsupported(
                "initial process reads combinational logic before time-zero settling",
            ));
        }
        if let Some(v) = self.comb.get(&id) {
            return Ok(v.clone());
        }
        if !self.visiting.insert(id) {
            return Err(unsupported(format!(
                "combinational cycle/read-before-write at {}",
                self.design.signal(id).name
            )));
        }
        match self
            .drivers
            .get(&id)
            .copied()
            .ok_or_else(|| unsupported("missing signal driver"))?
        {
            Driver::Continuous(expr) => {
                let value = self.expression(expr, &Environment::default())?;
                let value = self.formula.cast_logic(value, &self.design.signal(id).ty)?;
                self.comb.insert(id, value);
            }
            Driver::Combinational(process) => {
                let writes = self.process_writes[&process].clone();
                self.visiting.extend(&writes);
                let mut local = Environment::default();
                self.execute(self.design.process(process).body, &mut local, false)?;
                for target in &writes {
                    let value = local
                        .signals
                        .get(target)
                        .ok_or_else(|| unsupported("incomplete combinational assignment"))?;
                    self.comb.insert(*target, value.clone());
                }
                for target in writes {
                    self.visiting.remove(&target);
                }
            }
        }
        self.visiting.remove(&id);
        Ok(self.comb[&id].clone())
    }

    fn event(&mut self, timing: TimingId) -> Result<Term> {
        match &self.design.timing(timing).kind {
            TimingControlKind::EventList(events) => {
                let mut result = self.formula.boolean(false);
                for event in events {
                    let event = self.event(*event)?;
                    result = self.formula.or(result, event);
                }
                Ok(result)
            }
            TimingControlKind::SignalEvent {
                edge,
                expression,
                iff: None,
            } => {
                let ExprKind::Signal(id) = self.design.expression(*expression).kind else {
                    return Err(unsupported("event source must be a direct input"));
                };
                let id = self.design.resolve_input_alias(id).ok_or_else(|| {
                    unsupported("converted or derived port clocks require an event scheduler")
                })?;
                self.event_inputs.insert(id);
                let input = self
                    .inputs
                    .get(&id)
                    .ok_or_else(|| unsupported("derived clocks require an event scheduler"))?;
                if input.sampled.width != 1
                    || !matches!(
                        edge,
                        EdgeKind::PosEdge | EdgeKind::NegEdge | EdgeKind::BothEdges
                    )
                {
                    return Err(unsupported(
                        "event source must be a scalar edge-qualified input",
                    ));
                }
                let old = input.before.clone();
                let new = input.sampled.clone();
                let zero = self.formula.logic_known(1, 0, false);
                let one = self.formula.logic_known(1, 1, false);
                let old0 = self.formula.same_value(old.clone(), zero.clone());
                let old1 = self.formula.same_value(old, one.clone());
                let new0 = self.formula.same_value(new.clone(), zero);
                let new1 = self.formula.same_value(new, one);
                let not_new0 = self.formula.not(new0.clone());
                let not_new1 = self.formula.not(new1.clone());
                let not_old0 = self.formula.not(old0.clone());
                let not_old1 = self.formula.not(old1.clone());
                let rise_a = self.formula.and(old0, not_new0);
                let rise_b = self.formula.and(not_old1, new1);
                let rise = self.formula.or(rise_a, rise_b);
                let fall_a = self.formula.and(old1, not_new1);
                let fall_b = self.formula.and(not_old0, new0);
                let fall = self.formula.or(fall_a, fall_b);
                Ok(match edge {
                    EdgeKind::PosEdge => rise,
                    EdgeKind::NegEdge => fall,
                    _ => self.formula.or(rise, fall),
                })
            }
            _ => Err(unsupported("unsupported event timing or iff qualification")),
        }
    }

    fn finish(mut self, requested: &[ExprId]) -> Result<TransitionSystem> {
        let mut events = Vec::new();
        let mut next = self.before.clone();
        for (process, timing, body) in self.clocked.clone() {
            let guard = self.event(timing)?;
            let mut env = Environment::default();
            self.execute(body, &mut env, true)?;
            for (&id, value) in &env.pending {
                next.insert(
                    id,
                    self.formula
                        .logic_ite(guard.clone(), value.clone(), self.before[&id].clone()),
                );
            }
            events.push(ProcessEvent {
                process,
                timing,
                guard,
                updates: env.pending,
            });
        }
        // Resolve every driver, not just the cone reached by one property.
        for id in self.drivers.keys().copied().collect::<Vec<_>>() {
            self.signal(id, &Environment::default())?;
        }
        let mut expressions = BTreeMap::new();
        for &id in requested {
            expressions.insert(id, self.expression(id, &Environment::default())?);
        }
        let pre_combinational = std::mem::take(&mut self.comb);
        let sampled_inputs: Vec<_> = self
            .inputs
            .iter()
            .map(|(&id, input)| (id, input.sampled.clone()))
            .collect();
        for input in self.inputs.values_mut() {
            input.sampled = input.before.clone();
        }
        let mut pre_expressions = BTreeMap::new();
        for &id in requested {
            pre_expressions.insert(id, self.expression(id, &Environment::default())?);
        }
        for (id, sampled) in sampled_inputs {
            self.inputs.get_mut(&id).unwrap().sampled = sampled;
        }
        self.comb.clear();
        let pre_storage = std::mem::replace(&mut self.before, self.after.clone());
        let mut post_expressions = BTreeMap::new();
        for &id in requested {
            post_expressions.insert(id, self.expression(id, &Environment::default())?);
        }
        self.before = pre_storage;
        self.comb = pre_combinational;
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
        let input_protocol = self.formula.or(events_unchanged, data_unchanged);
        let mut relation = self.formula.boolean(true);
        let mut initial = self.formula.boolean(true);
        let mut declaration_values = BTreeMap::new();
        let mut updates = Vec::new();
        for (id, before) in self.before.clone() {
            let after = self.after[&id].clone();
            let value = next[&id].clone();
            let eq = self.formula.same_value(after.clone(), value.clone());
            relation = self.formula.and(relation, eq);
            let signal = self.design.signal(id);
            let SignalStorage::Variable { initializer, .. } = signal.storage else {
                unreachable!()
            };
            let initial_value = if let Some(expr) = initializer {
                let value = self.expression(expr, &Environment::default())?;
                if !self.formula.is_ground(&[value.payload(), value.special()]) {
                    return Err(unsupported(
                        "runtime declaration initialization is not supported",
                    ));
                }
                self.formula.cast_logic(value, &signal.ty)?
            } else {
                let (w, s, f) = shape(&signal.ty)?;
                if f {
                    self.formula.logic_x(w, s)
                } else {
                    self.formula.logic_known(w, 0, s)
                }
            };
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
        Ok(TransitionSystem {
            input_domain: self.input_domain,
            net_semantics: self.net_semantics,
            formula: self.formula,
            inputs: self.inputs.into_values().collect(),
            updates,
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
            source_language: source_language.0,
            source_symbolic: source_symbolic.0,
            initial_processes: self.initials.len(),
            source_assumptions,
        })
    }
}
