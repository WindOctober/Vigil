//! Atomic, settled-input RTL steps. This is not a delta-cycle simulator.

use std::collections::{BTreeMap, BTreeSet};

use super::formula::{BoolTerm, Formula, Term};
use super::logic::{Logic, shape};
use super::{Result, SymbolicError};
use crate::vir::*;

mod assembly;
mod builder;
mod clocking;
mod drivers;
mod edges;
mod effects;
mod events;
mod execution;
mod expressions;
mod functions;
mod history;
pub use history::HistoryUpdate;
use history::SamplingFrame;
mod initialization;
mod latches;
mod nets;
pub use nets::{NetSemantics, UndrivenNets};
mod options;
pub use options::{InputDomain, TransitionOptions};
mod packed_writes;
mod source_initialization;
pub use clocking::{ClockConfig, ClockModel, ClockSpec, ClockState, ClockingInfo};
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
    /// equal to `before` at the configured clock-domain boundaries.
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
    pub guard: BoolTerm,
    /// Updates when this event is enabled, without the outer stuttering ITE.
    pub updates: BTreeMap<SignalId, Logic>,
}

#[derive(Clone, Debug)]
pub struct TransitionSystem {
    pub formula: Formula,
    pub net_semantics: NetSemantics,
    pub input_domain: InputDomain,
    pub inputs: Vec<Input>,
    pub(crate) event_inputs: BTreeSet<SignalId>,
    pub updates: Vec<Update>,
    /// Auxiliary sampled history; not hardware signals or agent-chosen state.
    pub histories: Vec<HistoryUpdate>,
    /// Typed proof aliases. They must be bound before any verification query.
    pub observations: BTreeMap<VariableId, (Logic, Logic)>,
    pub(crate) observations_bound: bool,
    /// Process-level scheduling information, not alternative global transitions.
    pub events: Vec<ProcessEvent>,
    /// Numbered complete transitions of the one-control-location concrete model.
    /// Their union is `relation`; the current atomic-step implementation emits T0.
    pub transitions: Vec<TransitionEdge>,
    /// Combinational observations evaluated using pre-state and sampled inputs.
    pub combinational: BTreeMap<SignalId, Logic>,
    /// Requested pure expressions evaluated in the same pre-state symbolic state.
    pub expressions: BTreeMap<ExprId, Logic>,
    /// Settled source boundary: pre-state storage and preceding input values.
    /// Unlike `expressions`, this frame composes with the previous step's target.
    pub pre_expressions: BTreeMap<ExprId, Logic>,
    /// The same expressions evaluated at the target boundary. History-based
    /// calls describe a prospective next sample, not this step's Observed region.
    pub post_expressions: BTreeMap<ExprId, Logic>,
    pub relation: BoolTerm,
    /// Stable-data protocol for raw clock/reset events. Applied by the running
    /// startup protocol. Running clocks use their domain-specific stability rules.
    pub input_protocol: BoolTerm,
    /// Declaration defaults / constant initializers only, before reset or events.
    /// Exported separately and never assumed by the transition relation.
    pub declaration_initial: BoolTerm,
    /// Running clock protocol and scheduler state, separate from raw RTL events.
    pub clock_model: Option<ClockModel>,
    source_language: BoolTerm,
    source_symbolic: BoolTerm,
    initial_processes: usize,
    source_assumptions: usize,
}

impl TransitionSystem {
    pub fn from_design(design: &Design) -> Result<Self> {
        Self::with_expressions(design, &[])
    }

    pub fn with_expressions(design: &Design, expressions: &[ExprId]) -> Result<Self> {
        Self::with_net_mode(design, expressions, UndrivenNets::Ieee)
    }

    pub fn with_net_mode(
        design: &Design,
        expressions: &[ExprId],
        mode: UndrivenNets,
    ) -> Result<Self> {
        Self::with_options(design, expressions, mode.into())
    }

    pub fn with_options(
        design: &Design,
        expressions: &[ExprId],
        options: TransitionOptions,
    ) -> Result<Self> {
        Builder::new(design, options)?.finish(expressions)
    }
}

#[derive(Clone)]
enum Driver {
    /// Disjoint, fully covering pieces in most-to-least significant order.
    Continuous(std::sync::Arc<[ContinuousPiece]>),
    Combinational(ProcessId),
}

struct ContinuousPiece {
    value: ExprId,
    ty: VirType,
    low: u32,
}

/// Symbolic process state, including deferred writes and path constraints.
#[derive(Clone, Default)]
struct SymState {
    signals: BTreeMap<SignalId, Logic>,
    locals: BTreeMap<VariableId, Logic>,
    pending: BTreeMap<SignalId, Vec<packed_writes::PackedWrite>>,
    assigned: BTreeMap<SignalId, Term>,
    constraints: Vec<BoolTerm>,
}

/// Supplied by the process scheduler; never cloned or merged as symbolic state.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ExecutionContext {
    Initial,
    Combinational,
    Clocked,
}

#[derive(Default)]
struct ClockedAccess {
    reads: BTreeSet<SignalId>,
    combinational_reads: BTreeSet<SignalId>,
    blocking_writes: BTreeSet<SignalId>,
}

struct Builder<'a> {
    design: &'a Design,
    formula: Formula,
    net_semantics: NetSemantics,
    input_domain: InputDomain,
    net_constants: BTreeMap<SignalId, Logic>,
    inputs: BTreeMap<SignalId, Input>,
    before: BTreeMap<SignalId, Logic>,
    after: BTreeMap<SignalId, Logic>,
    drivers: BTreeMap<SignalId, Driver>,
    latches: BTreeSet<SignalId>,
    settling_latches: bool,
    driver_dependencies: BTreeMap<SignalId, BTreeSet<SignalId>>,
    comb: BTreeMap<SignalId, Logic>,
    visiting: BTreeSet<SignalId>,
    process_writes: BTreeMap<ProcessId, BTreeSet<SignalId>>,
    process_regions: BTreeMap<ProcessId, BTreeMap<SignalId, Vec<packed_writes::BitRange>>>,
    clocked: Vec<(ProcessId, TimingId, StatementId)>,
    event_inputs: BTreeSet<SignalId>,
    function_stack: BTreeSet<FunctionId>,
    initials: Vec<(ProcessId, StatementId)>,
    clocked_access: Option<ClockedAccess>,
    histories: Vec<HistoryUpdate>,
    observations: BTreeMap<VariableId, (Logic, Logic)>,
    sampling_frame: Option<SamplingFrame>,
    sampled_results: BTreeMap<ExprId, Logic>,
    sample_defaults: BTreeMap<SignalId, Logic>,
    sampling_defaults: bool,
    sampling_operand: bool,
}

fn unsupported(message: impl Into<String>) -> SymbolicError {
    SymbolicError(message.into())
}
