//! Fixed RTL obligations with untrusted native SVA certificates.
use crate::ffi::CompileRequest;
use crate::frontend::{self, LoweredModel};
use crate::liveness;
use crate::solver::Portfolio;
use crate::symbolic::transition::{TransitionOptions, TransitionSystem};
use crate::verification::InitialState;
use serde_json::{Value, json};
use std::path::Path;

pub const MAX_CERTIFICATE_BYTES: usize = 1024 * 1024;

pub struct Problem {
    options: TransitionOptions,
    request: CompileRequest,
    baseline: LoweredModel,
    initial: InitialState,
    target: String,
    scope: String,
}

impl Problem {
    pub fn new(
        request: CompileRequest,
        target: String,
        initial: InitialState,
    ) -> Result<Self, String> {
        Self::with_options(request, target, initial, TransitionOptions::default())
    }

    pub fn with_options(
        request: CompileRequest,
        target: String,
        initial: InitialState,
        options: TransitionOptions,
    ) -> Result<Self, String> {
        if target.is_empty()
            || !target
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            return Err("the fixed target requires a simple assertion identifier".into());
        }
        // Resolve the assertion's elaborated instance before binding the proof.
        // Bound monitors and generate blocks need not be in the top-level scope.
        let rtl = frontend::lower(&request).map_err(|e| e.to_string())?;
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
        let baseline = frontend::lower_with_model(&request, &scaffold, "host-obligation.sva")
            .map_err(|e| e.to_string())?;
        // Refuse unsupported targets before spending an agent invocation.
        crate::liveness::prepare_with_options(&baseline.design.design, &baseline.graph, options)
            .map_err(|e| e.to_string())?;
        Ok(Self {
            options,
            request,
            baseline,
            initial,
            target,
            scope,
        })
    }

    pub fn lower(&self, source: &str) -> Result<LoweredModel, String> {
        if source.len() > MAX_CERTIFICATE_BYTES || source.contains('\0') || source.contains('`') {
            return Err("certificate must be at most one MiB, without NUL or preprocessing".into());
        }
        let loaded = frontend::lower_with_model(&self.request, source, "candidate.sva")
            .map_err(|e| e.to_string())?;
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
        Ok(loaded)
    }

    pub fn check(&self, source: &str, solver: &Portfolio) -> Value {
        let checked = self.lower(source).and_then(|loaded| {
            liveness::verify_with_options(
                &loaded.design.design,
                &loaded.graph,
                self.initial,
                self.options,
                solver,
            )
            .map_err(|e| e.to_string())
        });
        match checked {
            Ok(report) => super::feedback::feedback(&report),
            Err(error) => json!({
                "verdict":"RejectedInput", "detail":error,
                "classification":"invalid_or_unsupported_certificate_not_rtl_counterexample"
            }),
        }
    }

    pub fn write_context(&self, directory: &Path) -> Result<(), String> {
        std::fs::create_dir(directory).map_err(|e| e.to_string())?;
        let system = TransitionSystem::with_options(
            &self.baseline.design.design,
            &self.baseline.graph.state_expressions(),
            self.options,
        )
        .map_err(|e| e.to_string())?;
        let target = self
            .baseline
            .design
            .design
            .property(self.baseline.graph.contract().target.unwrap());
        let text = format!(
            "Fixed target: {}\nFixed proof scope (vig_scope): {}\nInitial policy: {:?}\nParameters: {:?}\nDefines: {:?}\nTarget VIR: {target:#?}\n\n{}",
            self.target,
            self.scope,
            self.initial,
            self.request.parameters,
            self.request.defines,
            system.describe_transitions(&self.baseline.design.design)
        );
        std::fs::write(directory.join("obligation.txt"), text).map_err(|e| e.to_string())?;
        for (index, source) in self.request.source_files.iter().enumerate() {
            let bytes = std::fs::read(source).map_err(|e| e.to_string())?;
            std::fs::write(directory.join(format!("source-{index}.sv")), bytes)
                .map_err(|e| e.to_string())?;
        }
        Ok(())
    }

    pub fn target(&self) -> &str {
        &self.target
    }
}

pub fn read_candidate(path: &Path) -> Result<String, String> {
    use std::io::Read;
    use std::os::unix::fs::OpenOptionsExt;
    let file = std::fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)
        .map_err(|e| format!("cannot read candidate: {e}"))?;
    let metadata = file.metadata().map_err(|e| e.to_string())?;
    if !metadata.is_file() || metadata.len() > MAX_CERTIFICATE_BYTES as u64 {
        return Err("candidate must be a regular file of at most one MiB".into());
    }
    let mut bytes = Vec::new();
    file.take(MAX_CERTIFICATE_BYTES as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    if bytes.len() > MAX_CERTIFICATE_BYTES {
        return Err("candidate exceeds one MiB".into());
    }
    String::from_utf8(bytes).map_err(|_| "candidate is not UTF-8".into())
}
