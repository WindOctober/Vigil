//! Fixed verification tasks shared by direct checking and proof-search clients.
use crate::ffi::CompileRequest;
use crate::frontend::{self, LoweredModel};
use crate::initialization::InitialState;
use crate::logic::source::SourceContract;
use crate::solver::Portfolio;
use crate::symbolic::transition::{RtlTransitionBase, TransitionOptions};
use std::sync::{Arc, Mutex};

struct CachedRtlBase {
    premises: Vec<String>,
    base: Arc<RtlTransitionBase>,
}

enum RtlInput {
    Fresh(CompileRequest),
    Pinned(Arc<frontend::ParsedRtl>),
}

pub const MAX_CERTIFICATE_BYTES: usize = 1024 * 1024;

#[derive(Debug)]
pub enum LivenessError {
    Frontend(String),
    Verification(String),
}

impl LivenessError {
    pub(super) fn into_string(self) -> String {
        match self {
            Self::Frontend(error) | Self::Verification(error) => error,
        }
    }
}

/// Owns the target, initialization, clock contract, and environment for every
/// candidate check. Proof-search clients cannot replace these inputs.
pub struct Task {
    parsed: Arc<frontend::ParsedRtl>,
    rtl_base: Mutex<Option<CachedRtlBase>>,
    selection: Vec<String>,
    lemmas: Option<(String, String)>,
    baseline: LoweredModel,
    initial: InitialState,
    startup: Option<crate::initialization::Sequence>,
    clocks: Vec<crate::symbolic::transition::ClockSpec>,
    options: TransitionOptions,
    target: String,
    scope: String,
}

impl Task {
    pub fn new(
        request: CompileRequest,
        target: String,
        initial: InitialState,
        clocks: Vec<crate::symbolic::transition::ClockSpec>,
        options: TransitionOptions,
    ) -> Result<Self, String> {
        Self::load_configured(
            RtlInput::Fresh(request),
            vec![target.clone()],
            None,
            target,
            initial,
            clocks,
            options,
            None,
        )
    }

    /// Keep startup configuration fixed across every candidate elaboration.
    pub fn from_configuration(
        request: CompileRequest,
        target: String,
        clocks: Vec<crate::symbolic::transition::ClockSpec>,
        options: TransitionOptions,
        initialization: &crate::initialization::Initialization,
    ) -> Result<Self, String> {
        Self::load_configured(
            RtlInput::Fresh(request),
            vec![target.clone()],
            None,
            target,
            InitialState::Auto,
            clocks,
            options,
            Some(initialization),
        )
    }

    pub fn from_configuration_with_lemmas(
        request: CompileRequest,
        selection: Vec<String>,
        lemmas: Option<(String, String)>,
        target: String,
        clocks: Vec<crate::symbolic::transition::ClockSpec>,
        options: TransitionOptions,
        initialization: &crate::initialization::Initialization,
    ) -> Result<Self, String> {
        Self::load_configured(
            RtlInput::Fresh(request),
            selection,
            lemmas,
            target,
            InitialState::Auto,
            clocks,
            options,
            Some(initialization),
        )
    }

    /// Rebind each leaf to the very same elaboration used for the consequence.
    pub(super) fn composition_leaf(
        case: &crate::case::Case,
        parsed: &Arc<frontend::ParsedRtl>,
        selection: &[String],
        lemmas: Option<(String, String)>,
        target: &str,
        fixed: &crate::vir::Design,
    ) -> Result<Self, String> {
        let task = Self::load_configured(
            RtlInput::Pinned(Arc::clone(parsed)),
            selection.to_vec(),
            lemmas,
            target.to_owned(),
            InitialState::Auto,
            case.clocks.clone(),
            case.transition_options(),
            Some(&case.initialization),
        )?;
        if task.baseline.rtl_design.as_ref() != fixed {
            return Err("temporal lemma changed the shared elaborated RTL".into());
        }
        Ok(task)
    }

    #[allow(clippy::too_many_arguments)]
    fn load_configured(
        rtl: RtlInput,
        selection: Vec<String>,
        lemmas: Option<(String, String)>,
        target: String,
        mut initial: InitialState,
        clocks: Vec<crate::symbolic::transition::ClockSpec>,
        mut options: TransitionOptions,
        initialization: Option<&crate::initialization::Initialization>,
    ) -> Result<Self, String> {
        if !crate::case::valid_target_path(&target) {
            return Err("the fixed target requires an assertion identifier or path".into());
        }
        // Bound monitors are not in the top scope. Resolve the fixed assertion
        // before constructing the host scaffold rather than asking the proof
        // to relocate the target.
        let parsed = match rtl {
            RtlInput::Fresh(req) => {
                Arc::new(frontend::ParsedRtl::new(&req).map_err(|e| e.to_string())?)
            }
            RtlInput::Pinned(parsed) => parsed,
        };
        let mut lowering = frontend::Lowering::for_targets(&selection);
        if let Some((src, path)) = lemmas.as_ref() {
            lowering = lowering.with_lemmas(src, path);
        }
        let rtl = lowering.design_parsed(&parsed).map_err(|e| e.to_string())?;
        if let Some(init) = initialization {
            init.include_startup_reset(&mut options.resets)?;
        }
        crate::symbolic::transition::ResetConfig::validate(&options.resets, &clocks)
            .map_err(|e| e.to_string())?;
        for reset in &options.resets {
            reset.resolve(&rtl.design).map_err(|e| e.to_string())?;
        }
        let startup = match initialization {
            Some(crate::initialization::Initialization::Sequence(sequence)) => {
                Some(sequence.clone())
            }
            _ => None,
        };
        let id = crate::case::resolve_assert_target(&rtl.design, &target)?;
        let property = rtl.design.property(id);
        let instance = rtl
            .design
            .instance_scope(property.scope)
            .ok_or("the fixed target must be a static instance or generate assertion")?;
        let mut scope = rtl.design.scope(instance);
        let mut path = Vec::new();
        while scope.id != crate::vir::ScopeId::ROOT {
            path.push(scope.name.clone());
            scope = rtl.design.scope(scope.parent.unwrap());
        }
        path.reverse();
        let scope = serde_json::to_string(&path.join(".")).map_err(|e| e.to_string())?;
        // vig_scope normally disambiguates the bare label, except for duplicate
        // labels in separate generate blocks of this very instance.
        let label = if crate::case::resolve_scoped_assert_target(
            &rtl.design,
            &property.name,
            Some(instance),
        )
        .is_ok()
        {
            &property.name
        } else {
            &target
        };
        let label = serde_json::to_string(label).map_err(|e| e.to_string())?;
        let scaffold = format!(
            r#"(* vig_scope={scope}, vig_target={label} *) module Certificate;
             (* vig_node, vig_initial *) property Any; 1'b1; endproperty
             (* vig_edge, vig_from="Any", vig_to="Any", vig_transitions="*" *)
             property Step; 1'b1; endproperty
             endmodule
"#
        );
        let baseline = if let Some(sequence) = &startup {
            let (loaded, bound) = lowering
                .startup_parsed(&parsed, &scaffold, "host-obligation.sva", sequence)
                .map_err(|e| e.to_string())?;
            initial = InitialState::Sequence(std::sync::Arc::new(bound));
            loaded
        } else {
            let loaded = lowering
                .model_parsed(&parsed, &scaffold, "host-obligation.sva")
                .map_err(|e| e.to_string())?;
            if let Some(config) = initialization {
                initial = config.resolve(&loaded.design.design)?;
            }
            loaded
        };
        Ok(Self {
            parsed,
            rtl_base: Mutex::default(),
            selection,
            lemmas,
            baseline,
            initial,
            startup,
            clocks,
            options,
            target,
            scope,
        })
    }

    pub fn lower(&self, source: &str) -> Result<LoweredModel, String> {
        self.lower_bound(source).map(|(loaded, _)| loaded)
    }

    fn lower_bound(&self, source: &str) -> Result<(LoweredModel, InitialState), String> {
        if source.len() > MAX_CERTIFICATE_BYTES || source.contains('\0') || source.contains('`') {
            return Err("certificate must be at most one MiB, without NUL or preprocessing".into());
        }
        let mut lowering =
            frontend::Lowering::for_targets(&self.selection).with_fixed(&self.baseline.rtl_design);
        if let Some((src, path)) = self.lemmas.as_ref() {
            lowering = lowering.with_lemmas(src, path);
        }
        let (loaded, initial) = if let Some(startup) = &self.startup {
            // The protocol is fixed, but expression IDs belong to this candidate's
            // elaboration and must be resolved together with its proof expressions.
            let (loaded, sequence) = lowering
                .startup_parsed(&self.parsed, source, "candidate.sva", startup)
                .map_err(|e| e.to_string())?;
            (
                loaded,
                InitialState::Sequence(std::sync::Arc::new(sequence)),
            )
        } else {
            (
                lowering
                    .model_parsed(&self.parsed, source, "candidate.sva")
                    .map_err(|e| e.to_string())?,
                self.initial.clone(),
            )
        };
        // with_fixed shares this Arc if and only if the pre-model VIR matched.
        if !Arc::ptr_eq(&loaded.rtl_design, &self.baseline.rtl_design) {
            return Err("fixed elaborated RTL changed during certificate checking".into());
        }
        if loaded.graph.scope != self.baseline.graph.scope
            || loaded.graph.contract().target != self.baseline.graph.contract().target
        {
            return Err("certificate changed the fixed instance or target".into());
        }
        // The frontend derives assumptions from RTL, never from the certificate.
        // Candidate requirements must be statically true (checked by Slang), not premises.
        Ok((loaded, initial))
    }

    /// Check only abstraction coverage, never the selected property's truth.
    pub fn check_coverage(
        &self,
        source: &str,
        solver: &Portfolio,
    ) -> Result<super::Report, String> {
        let (loaded, initial) = self.lower_bound(source)?;
        super::verify(
            &loaded.design.design,
            &loaded.graph,
            initial,
            &self.clocks,
            self.options.clone(),
            solver,
        )
        .map_err(|e| e.to_string())
    }

    pub(crate) fn compile_request(&self) -> &CompileRequest {
        self.parsed.request()
    }

    pub fn describe(&self) -> Description<'_> {
        let mut requested = self.baseline.graph.state_expressions();
        requested.extend_from_slice(self.initial.expressions());
        let transitions = crate::symbolic::transition::TransitionSystem::with_clocks(
            &self.baseline.design.design,
            &requested,
            self.options.clone(),
            &self.clocks,
        )
        .map_err(|e| e.to_string());
        Description {
            target: &self.target,
            scope: &self.scope,
            initial: &self.initial,
            startup: self.startup.as_ref(),
            request: self.parsed.request(),
            baseline: &self.baseline,
            transitions,
        }
    }

    pub fn target(&self) -> &str {
        &self.target
    }

    pub fn check_liveness(
        &self,
        source: &str,
        reduction: &crate::logic::reduction::CheckedReduction,
        solver: &Portfolio,
    ) -> Result<super::liveness::Report, String> {
        self.check_liveness_inspectable_with_premises(source, reduction, &[], solver, None)
    }

    pub fn check_liveness_with_premises(
        &self,
        source: &str,
        reduction: &crate::logic::reduction::CheckedReduction,
        premises: &[String],
        solver: &Portfolio,
    ) -> Result<super::liveness::Report, String> {
        self.check_liveness_inspectable_with_premises(source, reduction, premises, solver, None)
    }

    pub fn check_liveness_inspectable(
        &self,
        source: &str,
        reduction: &crate::logic::reduction::CheckedReduction,
        solver: &Portfolio,
        artifact_dir: Option<&std::path::Path>,
    ) -> Result<super::liveness::Report, String> {
        self.check_liveness_inspectable_with_premises(source, reduction, &[], solver, artifact_dir)
    }

    pub fn check_liveness_inspectable_with_premises(
        &self,
        source: &str,
        reduction: &crate::logic::reduction::CheckedReduction,
        premises: &[String],
        solver: &Portfolio,
        artifact_dir: Option<&std::path::Path>,
    ) -> Result<super::liveness::Report, String> {
        self.check_liveness_detailed(source, reduction, premises, solver, artifact_dir)
            .map_err(LivenessError::into_string)
    }

    pub fn check_liveness_detailed(
        &self,
        source: &str,
        reduction: &crate::logic::reduction::CheckedReduction,
        premises: &[String],
        solver: &Portfolio,
        artifact_dir: Option<&std::path::Path>,
    ) -> Result<super::liveness::Report, LivenessError> {
        self.check_liveness_candidate(source, reduction, premises, solver, artifact_dir, false)
    }

    pub(crate) fn check_liveness_candidate(
        &self,
        source: &str,
        reduction: &crate::logic::reduction::CheckedReduction,
        premises: &[String],
        solver: &Portfolio,
        artifact_dir: Option<&std::path::Path>,
        use_rtl_cache: bool,
    ) -> Result<super::liveness::Report, LivenessError> {
        let (loaded, initial) = self.lower_bound(source).map_err(LivenessError::Frontend)?;
        let traced = artifact_dir
            .filter(|_| loaded.graph.inspect_smt)
            .map(|dir| solver.inspecting(dir.to_owned()));
        let design = &loaded.design.design;
        let target = loaded
            .graph
            .contract()
            .target
            .ok_or_else(|| LivenessError::Verification("no fixed target".into()))?;
        let ids = premises
            .iter()
            .map(|name| crate::case::resolve_assert_target(design, name))
            .collect::<Result<Vec<_>, _>>()
            .map_err(LivenessError::Verification)?;
        let source = SourceContract::read_with_premises(design, target, &ids)
            .map_err(LivenessError::Verification)?;
        let base = if use_rtl_cache {
            let mut slot = self
                .rtl_base
                .lock()
                .map_err(|_| LivenessError::Verification("poisoned RTL cache".into()))?;
            if slot.as_ref().is_none_or(|entry| entry.premises != premises) {
                // The baseline includes the fixed temporal lemmas, lowered before any candidate.
                let base = RtlTransitionBase::build(
                    &self.baseline.design.design,
                    self.options.clone(),
                    super::liveness::cancellations(&source)
                        .filter(|c| c.interrupted.is_some())
                        .map(|c| c.condition),
                    &source.rigid_locals,
                    &self.clocks,
                )
                .map_err(|e| LivenessError::Verification(e.to_string()))?;
                *slot = Some(CachedRtlBase {
                    premises: premises.to_vec(),
                    base: Arc::new(base),
                });
            }
            Some(Arc::clone(&slot.as_ref().unwrap().base))
        } else {
            None
        };
        super::liveness::verify_with_premises(
            &loaded,
            initial,
            &self.clocks,
            self.options.clone(),
            reduction,
            source,
            base.as_deref(),
            traced.as_ref().unwrap_or(solver),
        )
        .map_err(LivenessError::Verification)
    }
}

/// Read-only setup for presentation adapters; no planning or filesystem effects.
pub struct Description<'a> {
    pub target: &'a str,
    pub scope: &'a str,
    pub initial: &'a InitialState,
    pub startup: Option<&'a crate::initialization::Sequence>,
    pub request: &'a CompileRequest,
    pub baseline: &'a LoweredModel,
    pub transitions: Result<crate::symbolic::transition::TransitionSystem, String>,
}

#[cfg(test)]
mod parsed_tests;
