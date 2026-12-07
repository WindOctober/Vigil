//! Atomic, settled-input RTL steps. This is not a delta-cycle simulator.

use std::collections::{BTreeMap, BTreeSet};

use super::formula::{BoolTerm, Formula, Term};
use super::logic::{Logic, shape};
use super::{Result, SymbolicError};
use crate::vir::*;

mod array_layout;
pub(crate) mod arrays;
use array_layout::{ArrayLayout, storage_bits, storage_default, storage_input};
mod assembly;
#[cfg(test)]
mod tests;
use arrays::storage_shape;
pub(crate) use assembly::RtlTransitionBase;
mod builder;
mod clocking;
mod commits;
mod drivers;
mod edges;
mod effects;
mod events;
mod execution;
mod expressions;
mod functions;
mod implicit;
mod races;
mod scratch;
pub(crate) use scratch::infer_call_scratch;
mod history;
pub use history::HistoryUpdate;
use history::SamplingFrame;
mod initialization;
mod latches;
mod nba_decoders;
mod nets;
pub use nets::{NetSemantics, UndrivenNets};
mod options;
pub use options::{InputDomain, ResetConfig, ResetMode, TransitionOptions};
mod packed_writes;
mod storage_writes;
use packed_writes::assigned_constant;
use storage_writes::{Address, ArrayBatch, StorageWrite, WriteRegion};
mod projections;
mod slicing;
mod source_initialization;
pub use clocking::{
    ClockConfig, ClockEdges, ClockInterval, ClockModel, ClockSpec, ClockState, ClockingInfo,
    GapState,
};
pub use edges::{TransitionEdge, TransitionId, event_condition};
pub use initialization::{
    InitialOptions, InitialPredicate, Initialization, InitializationSource, Uninitialized,
};

#[derive(Clone, Debug)]
pub struct Input {
    pub signal: SignalId,
    /// Input value at the preceding settled boundary (for event detection).
    pub before: Logic,
    /// Target boundary value. Ordinary inputs publish before Active execution;
    /// rate-bound inputs publish at commit, alongside clocked storage.
    pub sampled: Logic,
}

#[derive(Clone, Debug)]
pub struct Update {
    pub signal: SignalId,
    pub before: Logic,
    pub after: Logic,
    /// Right-hand side of the update equation; ordered races may read other post-state words.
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
pub struct RacingProcess {
    pub process: ProcessId,
    pub label: String,
    pub order: Term,
    pub rank: usize,
    pub cluster: usize,
}

#[derive(Clone, Debug)]
pub struct TransitionSystem {
    pub formula: Formula,
    pub net_semantics: NetSemantics,
    pub input_domain: InputDomain,
    pub inputs: Vec<Input>,
    reset_mode: ResetMode,
    resets: Vec<ResetConfig>,
    rate_inputs: BTreeSet<SignalId>,
    pub(crate) event_inputs: BTreeSet<SignalId>,
    /// Nondeterministic Active-region placements, fresh on every transition.
    pub(crate) schedule_choices: Vec<Term>,
    pub racing_processes: Vec<RacingProcess>,
    pub updates: Vec<Update>,
    /// Auxiliary sampled history; not hardware signals or agent-chosen state.
    pub histories: Vec<HistoryUpdate>,
    /// Typed proof aliases. They must be bound before any verification query.
    pub observations: BTreeMap<VariableId, (Logic, Logic)>,
    pub(crate) observations_bound: bool,
    /// Frozen symbolic constants lowered from target property-local variables.
    pub rigid_locals: BTreeMap<VariableId, Logic>,
    /// Process-level scheduling information, not alternative global transitions.
    pub events: Vec<ProcessEvent>,
    /// Pulses on this transition, not stored RTL state or preponed samples.
    pub assertion_starts: BTreeMap<PropertyId, BoolTerm>,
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
    /// Definite cancellation pulses at intermediate settled NBA boundaries.
    pub(crate) commit_pulses: BTreeMap<ExprId, BoolTerm>,
    pub relation: BoolTerm,
    /// Stable-data protocol for raw clock/reset events. Applied by the running
    /// startup protocol. Running clocks use their domain-specific stability rules.
    pub input_protocol: BoolTerm,
    /// Declaration defaults / constant initializers only, before reset or events.
    /// Exported separately and never assumed by the transition relation.
    pub declaration_initial: BoolTerm,
    /// Running clock protocol and scheduler state, separate from raw RTL events.
    pub clock_model: Option<ClockModel>,
    /// Source predicate and number of symbolic random draws for each default policy.
    source_language: (BoolTerm, usize),
    source_symbolic: (BoolTerm, usize),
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
        Builder::new(design, options, &[])?.finish(expressions, &BTreeMap::new())
    }

    pub fn with_clocks(
        design: &Design,
        expressions: &[ExprId],
        options: TransitionOptions,
        clocks: &[ClockSpec],
    ) -> Result<Self> {
        Self::with_cancellations(
            design,
            expressions,
            options,
            std::iter::empty(),
            std::iter::empty(),
            &[],
            clocks,
        )
    }

    /// Validate the observation boundaries for disable conditions that can
    /// interrupt pending attempts. Single-sample attempts need only the final level.
    pub(crate) fn with_cancellations(
        design: &Design,
        expressions: &[ExprId],
        options: TransitionOptions,
        conditions: impl Iterator<Item = ExprId>,
        probes: impl Iterator<Item = ExprId>,
        rigid_locals: &[VariableId],
        clocks: &[ClockSpec],
    ) -> Result<Self> {
        let mut builder = Builder::new(design, options, clocks)?;
        builder.allocate_rigid_locals(rigid_locals)?;
        builder.boundary_probes.extend(probes);
        let cones = builder.cancellation_cones(conditions)?;
        let mut system = builder.finish(expressions, &cones)?;
        system.schedule_clocks(design, clocks)?;
        Ok(system)
    }
}

#[derive(Clone, Default)]
struct Drivers {
    /// Disjoint static spans, most significant first.
    continuous: std::sync::Arc<[ContinuousPiece]>,
    /// Each process owns only its spans in `process_regions`.
    combinational: Vec<ProcessId>,
}

struct ContinuousPiece {
    /// All lanes of one assignment reference the same elaborated RHS.
    value: ExprId,
    assignment_ty: std::sync::Arc<VirType>,
    shared_rhs: Option<ContinuousAssignId>,
    source_low: u32,
    dest: packed_writes::BitRange,
    four_state: bool,
}

/// Settled values are valid only in the frame (inputs and storage) that produced them.
#[derive(Clone, Default)]
struct CombinationalFrame {
    signals: BTreeMap<SignalId, Logic>,
    parts: BTreeMap<(SignalId, packed_writes::BitRange), Logic>,
    split_rhs: BTreeMap<ContinuousAssignId, Logic>,
}

impl CombinationalFrame {
    fn clear(&mut self) {
        self.signals.clear();
        self.parts.clear();
        self.split_rhs.clear();
    }
}

/// Symbolic process state, including deferred writes and path constraints.
#[derive(Clone, Default)]
struct SymState {
    starts: BTreeMap<PropertyId, BoolTerm>,
    signals: BTreeMap<SignalId, Logic>,
    locals: BTreeMap<VariableId, Logic>,
    pending: BTreeMap<SignalId, Vec<StorageWrite>>,
    batches: BTreeMap<crate::symbolic::state::StorageId, ArrayBatch>,
    observed_nbas: Vec<commits::Commit>,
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
    combinational_read_after_write: BTreeSet<SignalId>,
    // Possible prior writes on the path entering the current driver cone.
    cone_prior_writes: BTreeSet<SignalId>,
    repeated_writes: BTreeSet<SignalId>,
    blocking_writes: BTreeSet<SignalId>,
}

struct Builder<'a> {
    rate_inputs: BTreeSet<SignalId>,
    active_region: bool,
    observed_registers: BTreeSet<SignalId>,
    assertion_starts: BTreeMap<PropertyId, BoolTerm>,
    design: &'a Design,
    formula: Formula,
    net_semantics: NetSemantics,
    options: TransitionOptions,
    net_constants: BTreeMap<SignalId, Logic>,
    inputs: BTreeMap<SignalId, Input>,
    before: BTreeMap<SignalId, Logic>,
    after: BTreeMap<SignalId, Logic>,
    drivers: BTreeMap<SignalId, Drivers>,
    /// Stored words with a combinational part: a latch or statically driven lanes.
    settled_signals: BTreeSet<SignalId>,
    nba_decoders: BTreeSet<SignalId>,
    settling: bool,
    driver_dependencies: BTreeMap<SignalId, BTreeSet<SignalId>>,
    comb: CombinationalFrame,
    visiting: BTreeMap<SignalId, Vec<drivers::ActiveRange>>,
    part_skip: BTreeSet<StatementId>,
    comb_output: Option<(ProcessId, SignalId)>,
    output_slices: BTreeMap<(ProcessId, SignalId), slicing::OutputSlice>,
    process_writes: BTreeMap<ProcessId, BTreeSet<SignalId>>,
    process_regions: BTreeMap<ProcessId, BTreeMap<SignalId, Vec<packed_writes::BitRange>>>,
    clocked: Vec<(ProcessId, TimingId, StatementId)>,
    implicit: Vec<implicit::Region>,
    implicit_reads: BTreeSet<SignalId>,
    event_inputs: BTreeSet<SignalId>,
    function_stack: BTreeSet<FunctionId>,
    checked_callees: std::cell::RefCell<BTreeMap<FunctionId, effects::Effects>>,
    /// Shared across nested loops and callees within one outer loop expansion.
    loop_budget: Option<usize>,
    scratch_probe: Option<scratch::ScratchProbe>,
    /// Evaluation binding, not RTL state. Nested compound assignments shadow it.
    lvalue_read: Option<Logic>,
    next_urandom: usize,
    initials: Vec<(ProcessId, StatementId)>,
    clocked_access: Option<ClockedAccess>,
    racing_processes: Vec<RacingProcess>,
    schedule_choices: Vec<Term>,
    histories: Vec<HistoryUpdate>,
    observations: BTreeMap<VariableId, (Logic, Logic)>,
    rigid_locals: BTreeMap<VariableId, Logic>,
    sampling_frame: Option<SamplingFrame>,
    /// Optional pure diagnostics, evaluated only in the two settled boundary frames.
    boundary_probes: BTreeSet<ExprId>,
    sampled_results: BTreeMap<ExprId, (usize, Logic)>,
    sample_defaults: BTreeMap<SignalId, Logic>,
    sampling_defaults: bool,
    sampling_operand: bool,
}

fn unsupported(message: impl Into<String>) -> SymbolicError {
    SymbolicError(message.into())
}
