//! Fixed verification tasks shared by direct checking and proof-search clients.
use super::outcome::CheckResult;
use crate::ffi::CompileRequest;
use crate::frontend::{self, LoweredModel};
use crate::initialization::InitialState;
use crate::liveness;
use crate::solver::Portfolio;
use crate::symbolic::transition::TransitionOptions;

pub const MAX_CERTIFICATE_BYTES: usize = 1024 * 1024;

/// Owns the target, initialization, clock contract, and environment for every
/// candidate check. Proof-search clients cannot replace these inputs.
pub struct Task {
    request: CompileRequest,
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
        let task = Self::load_configured(request, target, initial, clocks, options, None)?;
        task.ensure_supported()?;
        Ok(task)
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
            request,
            target,
            InitialState::Auto,
            clocks,
            options,
            Some(initialization),
        )
    }

    fn load_configured(
        request: CompileRequest,
        target: String,
        mut initial: InitialState,
        clocks: Vec<crate::symbolic::transition::ClockSpec>,
        options: TransitionOptions,
        initialization: Option<&crate::initialization::Initialization>,
    ) -> Result<Self, String> {
        if target.is_empty()
            || !target
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            return Err("the fixed target requires a simple assertion identifier".into());
        }
        // Bound monitors are not in the top scope. Resolve the fixed assertion
        // before constructing the host scaffold rather than asking the proof
        // to relocate the target.
        let rtl = frontend::lower(&request).map_err(|e| e.to_string())?;
        let startup = match initialization {
            Some(crate::initialization::Initialization::Sequence(sequence)) => {
                Some(sequence.clone())
            }
            Some(config) => {
                initial = config.resolve(&rtl.design)?;
                None
            }
            None => None,
        };
        let matches: Vec<_> = rtl
            .design
            .properties()
            .iter()
            .filter(|p| p.name == target && p.kind == crate::vir::PropertyKind::Assert)
            .collect();
        if matches.len() != 1 {
            return Err("the fixed target must resolve to exactly one RTL assertion".into());
        }
        let instance = rtl
            .design
            .instance_scope(matches[0].scope)
            .ok_or("the fixed target must be a static instance or generate assertion")?;
        let mut scope = rtl.design.scope(instance);
        let mut path = Vec::new();
        while scope.id != crate::vir::ScopeId::ROOT {
            path.push(scope.name.clone());
            scope = rtl.design.scope(scope.parent.unwrap());
        }
        path.reverse();
        let scope = serde_json::to_string(&path.join(".")).map_err(|e| e.to_string())?;
        let scaffold = format!(
            r#"(* vig_scope={scope}, vig_target="{target}" *) module Certificate;
             (* vig_node, vig_initial *) property Any; 1'b1; endproperty
             (* vig_edge, vig_from="Any", vig_to="Any", vig_transitions="*" *)
             property Step; 1'b1; endproperty
             endmodule
"#
        );
        let baseline = if let Some(sequence) = &startup {
            let (loaded, bound) =
                frontend::lower_with_startup(&request, &scaffold, "host-obligation.sva", sequence)
                    .map_err(|e| e.to_string())?;
            initial = InitialState::Sequence(std::sync::Arc::new(bound));
            loaded
        } else {
            frontend::lower_with_model(&request, &scaffold, "host-obligation.sva")
                .map_err(|e| e.to_string())?
        };
        Ok(Self {
            request,
            baseline,
            initial,
            startup,
            clocks,
            options,
            target,
            scope,
        })
    }

    /// Validate the fixed setup before invoking proof search.
    pub fn ensure_supported(&self) -> Result<(), String> {
        let mut system = liveness::prepare_with_initial(
            &self.baseline.design.design,
            &self.baseline.graph,
            &self.clocks,
            self.options,
            self.initial.expressions(),
        )
        .map_err(|e| e.to_string())?;
        system
            .initial_state(
                &self.baseline.design.design,
                &self.initial.options(
                    self.baseline
                        .graph
                        .contract()
                        .assumptions
                        .iter()
                        .map(|c| c.expression),
                ),
            )
            .map_err(|e| e.to_string())?;
        Ok(())
    }

    pub fn lower(&self, source: &str) -> Result<LoweredModel, String> {
        self.lower_bound(source).map(|(loaded, _)| loaded)
    }

    fn lower_bound(&self, source: &str) -> Result<(LoweredModel, InitialState), String> {
        if source.len() > MAX_CERTIFICATE_BYTES || source.contains('\0') || source.contains('`') {
            return Err("certificate must be at most one MiB, without NUL or preprocessing".into());
        }
        let (loaded, initial) = if let Some(startup) = &self.startup {
            // The protocol is fixed, but expression IDs belong to this candidate's
            // elaboration and must be resolved together with its proof expressions.
            let (loaded, sequence) =
                frontend::lower_with_startup(&self.request, source, "candidate.sva", startup)
                    .map_err(|e| e.to_string())?;
            (
                loaded,
                InitialState::Sequence(std::sync::Arc::new(sequence)),
            )
        } else {
            (
                frontend::lower_with_model(&self.request, source, "candidate.sva")
                    .map_err(|e| e.to_string())?,
                self.initial.clone(),
            )
        };
        if loaded.rtl_design != self.baseline.rtl_design {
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

    pub fn check(&self, source: &str, solver: &Portfolio) -> CheckResult {
        let checked = self.lower_bound(source).and_then(|(loaded, initial)| {
            liveness::verify(
                &loaded.design.design,
                &loaded.graph,
                initial,
                &self.clocks,
                self.options,
                solver,
            )
            .map(|report| CheckResult::Proof(Box::new(report)))
            .map_err(|e| e.to_string())
        });
        checked.unwrap_or_else(CheckResult::Rejected)
    }

    pub fn describe(&self) -> Description<'_> {
        let mut requested = self.baseline.graph.state_expressions();
        requested.extend_from_slice(self.initial.expressions());
        let transitions = crate::symbolic::transition::TransitionSystem::with_options(
            &self.baseline.design.design,
            &requested,
            self.options,
        )
        .and_then(|mut system| {
            system.schedule_clocks(&self.baseline.design.design, &self.clocks)?;
            Ok(system)
        })
        .map_err(|e| e.to_string());
        Description {
            target: &self.target,
            scope: &self.scope,
            initial: &self.initial,
            startup: self.startup.as_ref(),
            request: &self.request,
            baseline: &self.baseline,
            transitions,
        }
    }

    pub fn target(&self) -> &str {
        &self.target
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
