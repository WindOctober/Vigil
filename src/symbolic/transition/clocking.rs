//! Race-free synchronous input preparation and alternating clock execution.
use super::*;
use serde::Serialize;

#[derive(Clone, Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ClockingInfo {
    Single {
        clock: String,
        input_protocol: &'static str,
    },
}

/// Single-clock synchronous schedule. Clock levels reuse the corresponding RTL
/// input; only the preparation/execution phase adds symbolic state.
/// Multi-clock support will require a joint schedule, not independent phases.
#[derive(Clone, Debug)]
pub struct ClockModel {
    pub signal: SignalId,
    pub phase: ClockPhase,
}

/// Scheduler state, distinct from the RTL clock level.
/// False selects input preparation; true selects a clock toggle.
#[derive(Clone, Debug)]
pub struct ClockPhase {
    /// Phase selecting the current transition.
    pub current: BoolTerm,
    /// Phase reached after this transition, selecting the following step.
    pub next: BoolTerm,
}

impl ClockPhase {
    /// next = !current: preparation cannot postpone the clock forever.
    fn alternation(&self, formula: &mut Formula) -> BoolTerm {
        let expected_next = formula.not(self.current.clone());
        formula.eq(self.next.clone(), expected_next)
    }
}

impl ClockModel {
    fn new(signal: SignalId, formula: &mut Formula) -> Self {
        Self {
            signal,
            phase: ClockPhase {
                current: formula.bool_input("clock_execute_current".into()),
                next: formula.bool_input("clock_execute_next".into()),
            },
        }
    }

    fn info(&self, design: &Design) -> ClockingInfo {
        ClockingInfo::Single {
            clock: design.signal(self.signal).name.clone(),
            input_protocol: "prepare_then_clock_stable_inputs",
        }
    }

    /// Enter the running schedule after raw startup events. Either known clock
    /// level is allowed; preparation must precede the first clock toggle.
    pub(super) fn initial_constraint(&self, formula: &mut Formula, inputs: &[Input]) -> BoolTerm {
        let clock = inputs.iter().find(|i| i.signal == self.signal).unwrap();
        let domain = known_clock_level(formula, &clock.before);
        let preparing = formula.not(self.phase.current.clone());
        formula.and(domain, preparing)
    }

    /// Return the source domain and step constraint without executing RTL.
    fn constraints(
        &self,
        formula: &mut Formula,
        inputs: &[Input],
        input_protocol: BoolTerm,
    ) -> (BoolTerm, BoolTerm) {
        let clock = inputs.iter().find(|i| i.signal == self.signal).unwrap();
        let execute = self.phase.current.clone();
        let phase_step = self.phase.alternation(formula);
        let (domain, clock_step) = clock_level_constraints(formula, clock, execute.clone());
        let stable_inputs = stable_inputs_on_clock_step(formula, inputs, self.signal, execute);

        // Preparation can trigger asynchronous RTL events. The raw protocol
        // requires ordinary data to remain stable whenever an event input changes.
        // Event detection and register updates remain in T0, not this scheduler.
        let schedule = formula.and(phase_step, clock_step);
        let schedule = formula.and(schedule, stable_inputs);
        let schedule = formula.and(schedule, input_protocol);
        (domain, schedule)
    }
}

impl TransitionSystem {
    /// Clock names are trusted case inputs, never inferred from RTL or certificates.
    /// The list leaves room for a future multi-clock period/phase scheduler.
    pub fn schedule_clocks(&mut self, design: &Design, clocks: &[String]) -> Result<()> {
        let [name] = clocks else {
            return Err(unsupported(if clocks.is_empty() {
                "specify the clock input in clocks"
            } else {
                "multiple clocks require a period/phase scheduler, which is not yet supported"
            }));
        };
        let mut matches = design
            .top_input_signals()
            .map(|id| design.signal(id))
            .filter(|s| &s.name == name);
        let signal = matches
            .next()
            .ok_or_else(|| unsupported(format!("clock input not found: {name}")))?;
        if matches.next().is_some() {
            return Err(unsupported(format!(
                "clock input must resolve uniquely: {name}"
            )));
        }
        if !self
            .inputs
            .iter()
            .any(|i| i.signal == signal.id && i.before.width() == 1)
        {
            return Err(unsupported(
                "configured clock must be a scalar external input",
            ));
        }
        if let Some(model) = &mut self.clock_model {
            model.signal = signal.id;
        } else {
            self.clock_model = Some(ClockModel::new(signal.id, &mut self.formula));
        }
        Ok(())
    }

    pub fn clocking_info(&self, design: &Design) -> Option<ClockingInfo> {
        self.clock_model.as_ref().map(|model| model.info(design))
    }

    pub fn clock_progresses(&self, signal: SignalId) -> bool {
        self.clock_model
            .as_ref()
            .is_some_and(|model| model.signal == signal)
    }

    /// Return `(state_domain, step_constraint)` for the running clock protocol.
    /// The domain requires a known clock level at the source boundary. The step
    /// constraint enforces phase alternation, clock movement, and input stability.
    /// It does not execute RTL: checkers conjoin it with the raw T0 relation.
    /// Startup sequences use raw events instead of this running-phase schedule.
    pub fn clock_constraints(&mut self) -> (BoolTerm, BoolTerm) {
        let Some(model) = &self.clock_model else {
            // No configured scheduler: leave the raw event model unrestricted.
            return (self.formula.boolean(true), self.formula.boolean(true));
        };
        model.constraints(&mut self.formula, &self.inputs, self.input_protocol.clone())
    }
}

fn known_clock_level(formula: &mut Formula, level: &Logic) -> BoolTerm {
    let zero = formula.bits(1, 0);
    formula.eq(level.special(), zero)
}

/// Return the source clock domain and its step relation:
/// known(clk_before) AND known(clk_after) AND
/// (execute ? clk_after != clk_before : clk_after == clk_before).
fn clock_level_constraints(
    formula: &mut Formula,
    clock: &Input,
    execute: BoolTerm,
) -> (BoolTerm, BoolTerm) {
    // A zero special rail excludes X/Z. For a known one-bit clock, inequality
    // is exactly a toggle; it does not yet choose a rising or falling RTL process.
    let before_known = known_clock_level(formula, &clock.before);
    let after_known = known_clock_level(formula, &clock.sampled);
    // Input::sampled is the execution / destination input, not an SVA sample.
    let held = formula.eq(clock.before.payload(), clock.sampled.payload());
    let toggled = formula.not(held.clone());
    let movement = formula.ite(execute, toggled, held);
    let known = formula.and(before_known.clone(), after_known);
    let step = formula.and(known, movement);
    (before_known, step)
}

/// execute => every non-clock input retains its exact four-state value.
/// Preparation imposes no hold here; the event protocol and source assumptions
/// may still constrain its inputs. Registers are updated separately by T0.
fn stable_inputs_on_clock_step(
    formula: &mut Formula,
    inputs: &[Input],
    clock: SignalId,
    execute: BoolTerm,
) -> BoolTerm {
    let mut all_held = formula.boolean(true);
    for input in inputs.iter().filter(|i| i.signal != clock) {
        // Preserve both rails, including reset and symbolized undriven nets.
        let held = formula.same_value(input.before.clone(), input.sampled.clone());
        all_held = formula.and(all_held, held);
    }
    let preparing = formula.not(execute);
    formula.or(preparing, all_held)
}
