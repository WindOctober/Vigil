//! Compose source initialization, an explicit input protocol, and boundary premises.

use super::*;
use crate::symbolic::formula::{Node, Sort, reachable};
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Uninitialized {
    /// Exact packed-variable language defaults: four-state X, two-state zero.
    #[default]
    LanguageDefault,
    /// Unspecified storage is an arbitrary known bit-vector; explicit values remain intact.
    SymbolicBits,
}

#[derive(Clone, Debug, Default)]
pub struct InitialOptions {
    pub uninitialized: Uninitialized,
    /// An explicit asynchronous reset pulse, not automatic evidence of reset execution.
    pub after_reset: Option<SignalId>,
    /// When supplied, must agree with the reset event polarity in the RTL.
    pub reset_active_level: Option<bool>,
    /// State predicates at consecutive settled boundaries, including boundary zero.
    pub sequence: Vec<ExprId>,
    /// Per-boundary input equalities to the preceding boundary (empty at boundary zero).
    pub sequence_holds: Vec<Vec<SignalId>>,
    /// Trusted premises at the final proof boundary, not at every protocol step.
    pub assumptions: Vec<ExprId>,
    pub stable_event_inputs: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InitializationSource {
    Declarations,
    SourceProcesses,
    AfterReset,
    Protocol,
}

#[derive(Clone, Debug)]
pub struct Initialization {
    pub source: InitializationSource,
    pub uninitialized: Uninitialized,
    pub initial_processes: usize,
    pub source_assumptions: usize,
    pub symbolic_random_initial_draws: usize,
    pub boundary_assumptions: usize,
    pub protocol_steps: usize,
    pub premise: Option<String>,
    pub warnings: Vec<String>,
    pub reset: Option<SignalId>,
}

#[derive(Clone, Debug)]
pub struct InitialPredicate {
    /// Hidden source/history symbols are existential witnesses in SAT queries.
    /// Check coverage with `predicate AND NOT coverage`; do not negate this
    /// predicate to compute the complement of a projected initial-state set.
    pub predicate: BoolTerm,
    pub information: Initialization,
}

struct StartupProtocol {
    frames: Vec<BoolTerm>,
    pulse: Option<(SignalId, bool)>,
}

impl TransitionSystem {
    pub fn initial_state(
        &mut self,
        design: &Design,
        options: &InitialOptions,
    ) -> Result<InitialPredicate> {
        self.validate_initial_options(options)?;
        let mut fresh = Formula::default();
        let (source, draws) = match options.uninitialized {
            Uninitialized::LanguageDefault => self.source_language.clone(),
            Uninitialized::SymbolicBits => self.source_symbolic.clone(),
        };
        let source = self.fresh_source_predicate(source, &mut fresh);
        let mut information = Initialization {
            source: if self.initial_processes == 0 {
                InitializationSource::Declarations
            } else {
                InitializationSource::SourceProcesses
            },
            uninitialized: options.uninitialized,
            initial_processes: self.initial_processes,
            source_assumptions: self.source_assumptions,
            symbolic_random_initial_draws: draws,
            boundary_assumptions: options.assumptions.len(),
            protocol_steps: 0,
            premise: None,
            warnings: Vec::new(),
            reset: options.after_reset,
        };
        if draws > 0 {
            information.warnings.push(format!("{draws} source-initial $urandom() draw(s) modeled as unconstrained 32-bit two-state symbolic initial values (sound over-approximation of PRNG initialization)."));
        }
        let protocol = self.startup_protocol(design, options, &mut information)?;
        let predicate = if protocol.frames.is_empty() {
            information.warnings.push(format!("No initialization protocol was requested; using source initialization with {:?} for unspecified storage. No reset execution is assumed.", options.uninitialized));
            source
        } else {
            information.protocol_steps = protocol.frames.len() - 1;
            self.execute_startup_protocol(options, &mut fresh, source, protocol)
        };
        let predicate = self.initial_boundary(predicate, options)?;
        Ok(InitialPredicate {
            predicate,
            information,
        })
    }

    fn validate_initial_options(&self, options: &InitialOptions) -> Result<()> {
        if options.after_reset.is_some() && !options.sequence.is_empty() {
            return Err(unsupported(
                "choose an asynchronous reset pulse or an explicit initialization sequence, not both",
            ));
        }
        if !options.sequence.is_empty() && !(2..=257).contains(&options.sequence.len()) {
            return Err(unsupported(
                "initialization sequence requires 2..257 consecutive boundary predicates",
            ));
        }
        if !options.sequence_holds.is_empty()
            && (options.sequence_holds.len() != options.sequence.len()
                || !options.sequence_holds[0].is_empty()
                || options
                    .sequence_holds
                    .iter()
                    .flatten()
                    .any(|id| !self.inputs.iter().any(|input| input.signal == *id)))
        {
            return Err(unsupported(
                "startup holds require external inputs and matching sequence boundaries",
            ));
        }
        Ok(())
    }

    /// Freshen hidden initialization witnesses without renaming the proof boundary.
    /// The same namespace supplies the subsequent protocol frames.
    fn fresh_source_predicate(&mut self, source: BoolTerm, fresh: &mut Formula) -> BoolTerm {
        let boundary = self.boundary_rails();
        let mut witnesses = HashMap::new();
        for (index, term) in reachable(std::slice::from_ref(&source))
            .into_iter()
            .enumerate()
        {
            if matches!(term.node(), Node::Input(_)) && !boundary.contains(term) {
                let name = format!("initial_witness_{index}");
                let replacement = match term.sort() {
                    Sort::Bool => fresh.bool_input(name).into(),
                    Sort::Bits(width) => fresh.input(name, width),
                    Sort::Array { index, element } => fresh.array_input(name, index, element),
                };
                witnesses.insert(term.clone(), replacement);
            }
        }
        self.formula.substitute(&[source], &witnesses).remove(0)
    }

    fn boundary_rails(&self) -> std::collections::HashSet<Term> {
        self.updates
            .iter()
            .flat_map(|u| [u.before.payload(), u.before.special()])
            .chain(
                self.histories
                    .iter()
                    .flat_map(|h| [h.before.payload(), h.before.special()]),
            )
            .chain(
                self.inputs
                    .iter()
                    .flat_map(|i| [i.before.payload(), i.before.special()]),
            )
            .collect()
    }

    /// Resolve either an asynchronous pulse or predicates on settled RTL values.
    fn startup_protocol(
        &mut self,
        design: &Design,
        options: &InitialOptions,
        information: &mut Initialization,
    ) -> Result<StartupProtocol> {
        let mut frames = Vec::new();
        let mut pulse = None;
        if let Some(reset) = options.after_reset {
            let active = self.reset_polarity(design, reset)?;
            if options
                .reset_active_level
                .is_some_and(|level| level != active)
            {
                return Err(unsupported(
                    "configured reset active level disagrees with the RTL event edge",
                ));
            }
            information.source = InitializationSource::AfterReset;
            information.premise = Some(format!(
                "Proof starts after {} was pulsed active ({}) then released, with all other inputs held stable. Reset execution is an environment premise, not proved from RTL.",
                design.signal(reset).name,
                u8::from(active)
            ));
            pulse = Some((reset, active));
            frames.resize_with(3, || self.formula.boolean(true));
        } else if !options.sequence.is_empty() {
            information.source = InitializationSource::Protocol;
            information.premise = Some("Proof starts after the configured RTL steps. Each startup assumption filters the settled state at its own boundary; it is not a running invariant.".into());
            for &expr in &options.sequence {
                let value = self
                    .pre_expressions
                    .get(&expr)
                    .ok_or_else(|| {
                        unsupported("initialization sequence expression was not requested")
                    })?
                    .clone();
                frames.push(self.formula.is_true(value));
            }
            // Every free symbol must be rebound to its own frame. Internal
            // signals are observations of that frame, not new startup inputs.
            let boundary = self.boundary_rails();
            let roots: Vec<_> = frames.iter().cloned().map(Term::from).collect();
            if reachable(&roots)
                .into_iter()
                .any(|term| matches!(term.node(), Node::Input(_)) && !boundary.contains(term))
            {
                return Err(unsupported(
                    "startup predicate depends on a non-boundary symbol",
                ));
            }
        }
        Ok(StartupProtocol { frames, pulse })
    }

    /// Compose raw RTL steps, then identify the final frame with the proof boundary.
    /// Intermediate values remain existential witnesses, not running assumptions.
    ///
    /// NOTE: Startup intentionally uses explicit input boundaries, not the running
    /// phase scheduler. Clock-level changes determine RTL events directly; reset
    /// protocols need not specify finer phase ticks. Running phases are bound only
    /// at the final startup boundary.
    fn execute_startup_protocol(
        &mut self,
        options: &InitialOptions,
        fresh: &mut Formula,
        mut predicate: BoolTerm,
        protocol: StartupProtocol,
    ) -> BoolTerm {
        let StartupProtocol { frames, pulse } = protocol;
        let mut current_state = self.fresh_storage(fresh, 0);
        let mut current_inputs = self.fresh_inputs(fresh, 0);
        let mut current_history = self.fresh_history(fresh, 0);
        let original_inputs = current_inputs.clone();
        let mut source_map = self.boundary_map(&current_state, &current_inputs, &current_history);
        predicate = self.formula.substitute(&[predicate], &source_map).remove(0);
        for (index, condition) in frames.into_iter().enumerate() {
            if index != 0 {
                let next_state = self.fresh_storage(fresh, index);
                let next_inputs = self.fresh_inputs(fresh, index);
                if let Some(holds) = options.sequence_holds.get(index) {
                    for signal in holds {
                        let equal = self.formula.same_value(
                            current_inputs[signal].clone(),
                            next_inputs[signal].clone(),
                        );
                        predicate = self.formula.and(predicate, equal);
                    }
                }
                let next_history = self.fresh_history(fresh, index);
                source_map = self.boundary_map(&current_state, &current_inputs, &current_history);
                for u in &self.updates {
                    bind(&mut source_map, &u.after, &next_state[&u.signal]);
                }
                for input in &self.inputs {
                    bind(&mut source_map, &input.sampled, &next_inputs[&input.signal]);
                }
                for (history, next) in self.histories.iter().zip(&next_history) {
                    bind(&mut source_map, &history.after, next);
                }
                for (i, key) in self.schedule_choices.iter().enumerate() {
                    let Sort::Bits(width) = key.sort() else {
                        unreachable!()
                    };
                    source_map.insert(
                        key.clone(),
                        fresh.input(format!("init_schedule_{index}_{i}"), width),
                    );
                }
                let mut step = self.relation.clone();
                if options.stable_event_inputs {
                    step = self.formula.and(step, self.input_protocol.clone());
                }
                let step = self.formula.substitute(&[step], &source_map).remove(0);
                predicate = self.formula.and(predicate, step);
                current_state = next_state;
                current_inputs = next_inputs;
                current_history = next_history;
            }
            source_map = self.boundary_map(&current_state, &current_inputs, &current_history);
            let condition = self.formula.substitute(&[condition], &source_map).remove(0);
            predicate = self.formula.and(predicate, condition);
            if let Some((reset, active)) = pulse {
                for input in &self.inputs {
                    let value = if input.signal == reset {
                        self.formula.logic_known(
                            1,
                            u64::from(if index == 1 { active } else { !active }),
                            false,
                        )
                    } else {
                        original_inputs[&input.signal].clone()
                    };
                    let equal = self
                        .formula
                        .same_value(current_inputs[&input.signal].clone(), value);
                    predicate = self.formula.and(predicate, equal);
                }
            }
        }
        for u in &self.updates {
            let eq = self
                .formula
                .same_value(u.before.clone(), current_state[&u.signal].clone());
            predicate = self.formula.and(predicate, eq);
        }
        for input in &self.inputs {
            let eq = self
                .formula
                .same_value(input.before.clone(), current_inputs[&input.signal].clone());
            predicate = self.formula.and(predicate, eq);
        }
        for (history, current) in self.histories.iter().zip(current_history) {
            let eq = self.formula.same_value(history.before.clone(), current);
            predicate = self.formula.and(predicate, eq);
        }
        predicate
    }

    /// Apply trusted final-boundary premises and enter the running scheduler.
    fn initial_boundary(
        &mut self,
        mut predicate: BoolTerm,
        options: &InitialOptions,
    ) -> Result<BoolTerm> {
        for expr in &options.assumptions {
            let value = self
                .pre_expressions
                .get(expr)
                .ok_or_else(|| unsupported("initial assumption expression was not requested"))?
                .clone();
            let condition = self.formula.is_true(value);
            predicate = self.formula.and(predicate, condition);
        }
        if let Some(model) = &self.clock_model {
            let boundary = model.initial_constraint(&mut self.formula, &self.inputs);
            predicate = self.formula.and(predicate, boundary);
        }
        Ok(predicate)
    }

    fn boundary_map(
        &self,
        state: &BTreeMap<SignalId, Logic>,
        inputs: &BTreeMap<SignalId, Logic>,
        histories: &[Logic],
    ) -> HashMap<Term, Term> {
        let mut map = HashMap::new();
        for u in &self.updates {
            bind(&mut map, &u.before, &state[&u.signal]);
        }
        for input in &self.inputs {
            bind(&mut map, &input.before, &inputs[&input.signal]);
        }
        for (history, value) in self.histories.iter().zip(histories) {
            bind(&mut map, &history.before, value);
        }
        map
    }

    fn fresh_history(&self, fresh: &mut Formula, step: usize) -> Vec<Logic> {
        self.histories
            .iter()
            .enumerate()
            .map(|(index, h)| {
                fresh_boundary_value(fresh, &format!("init_history_{step}_{index}"), &h.before)
            })
            .collect()
    }

    fn fresh_storage(&self, fresh: &mut Formula, index: usize) -> BTreeMap<SignalId, Logic> {
        self.updates
            .iter()
            .map(|u| {
                (
                    u.signal,
                    fresh_boundary_value(
                        fresh,
                        &format!("init_state_{index}_{}", u.signal.0),
                        &u.before,
                    ),
                )
            })
            .collect()
    }

    fn fresh_inputs(&self, fresh: &mut Formula, index: usize) -> BTreeMap<SignalId, Logic> {
        self.inputs
            .iter()
            .map(|i| {
                (
                    i.signal,
                    fresh_boundary_value(
                        fresh,
                        &format!("init_input_{index}_{}", i.signal.0),
                        &i.before,
                    ),
                )
            })
            .collect()
    }

    fn reset_polarity(&self, design: &Design, reset: SignalId) -> Result<bool> {
        if !self
            .inputs
            .iter()
            .any(|i| i.signal == reset && i.before.width == 1)
        {
            return Err(unsupported(
                "selected reset must select a scalar external input",
            ));
        }
        let mut polarity = None;
        let mut pending: Vec<_> = self.events.iter().map(|e| e.timing).collect();
        while let Some(id) = pending.pop() {
            match &design.timing(id).kind {
                TimingControlKind::EventList(events) => pending.extend(events),
                TimingControlKind::SignalEvent {
                    edge,
                    expression,
                    iff: None,
                } if matches!(design.expression(*expression).kind,
                    ExprKind::Signal(signal) if design.resolve_input_alias(signal) == Some(reset)) =>
                {
                    let active = match edge {
                        EdgeKind::PosEdge => true,
                        EdgeKind::NegEdge => false,
                        _ => {
                            return Err(unsupported(
                                "ambiguous reset edges require an explicit initialization sequence",
                            ));
                        }
                    };
                    if polarity.is_some_and(|previous| previous != active) {
                        return Err(unsupported(
                            "conflicting reset polarities require an explicit initialization sequence",
                        ));
                    }
                    polarity = Some(active);
                }
                _ => {}
            }
        }
        polarity.ok_or_else(|| unsupported("selected reset has no asynchronous edge; use an explicit initialization sequence for synchronous reset"))
    }
}

/// Mirror the transition's allocated rails, including native array storage
/// and the known-bit domain of formal inputs. Only the frame identity changes.
fn fresh_boundary_value(fresh: &mut Formula, name: &str, rail: &Logic) -> Logic {
    if let Sort::Array { index, element } = rail.payload.sort() {
        let payload = fresh.array_input(format!("{name}_p"), index, element);
        let special = if let Node::Input(_) = rail.special.node() {
            let Sort::Array { index, element } = rail.special.sort() else {
                unreachable!()
            };
            fresh.array_input(format!("{name}_s"), index, element)
        } else {
            rail.special()
        };
        return Logic {
            payload,
            special,
            ..rail.clone()
        };
    }
    fresh.logic_input(
        name,
        rail.width,
        rail.signed,
        matches!(rail.special.node(), Node::Input(_)),
    )
}

fn bind(map: &mut HashMap<Term, Term>, old: &Logic, new: &Logic) {
    for (a, b) in [
        (old.payload(), new.payload()),
        (old.special(), new.special()),
    ] {
        if matches!(a.node(), Node::Input(_)) {
            map.insert(a, b);
        } else {
            assert_eq!(a, b, "constant rail changed during frame binding");
        }
    }
}
