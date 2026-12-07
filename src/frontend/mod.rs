//! Owned Slang-to-VIR conversion. No JSON, subprocesses, or borrowed C++ AST escapes.
mod declarations;
mod expressions;
mod model;
mod startup;
mod statements;
mod static_locals;
mod temporal;
mod types;

use crate::ffi::{CompileRequest, bridge};
use crate::vir::*;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

#[derive(Debug)]
pub struct FrontendError(pub String);
impl std::fmt::Display for FrontendError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for FrontendError {}
impl From<cxx::Exception> for FrontendError {
    fn from(error: cxx::Exception) -> Self {
        Self(error.to_string())
    }
}
type Result<T> = std::result::Result<T, FrontendError>;

/// Clock inference context, not the value-sampling mode of an expression.
/// Property operands, disable conditions, and action blocks retain their own
/// value semantics in the enclosing VIR nodes.
#[derive(Clone, Copy)]
enum ExprContext {
    Procedural,
    /// Slang's output connection RHS uses an EmptyArgument for the port value.
    PortOutput(SignalId),
    Clocked(TimingId),
    /// IEEE 16.9.3: no clock flow into disable conditions or clock expressions.
    ExplicitClockOnly,
}

impl ExprContext {
    fn inherited_clock(self) -> Option<TimingId> {
        match self {
            Self::Clocked(clock) => Some(clock),
            Self::Procedural | Self::PortOutput(_) | Self::ExplicitClockOnly => None,
        }
    }
}

#[derive(Debug, Eq, PartialEq)]
pub struct LoweredDesign {
    pub design: Design,
    /// SourceSpan.file indexes this owned table; no Slang buffers remain borrowed.
    pub source_files: Vec<String>,
    pub diagnostics: Vec<String>,
    pub slang_version: String,
}

pub fn lower(request: &CompileRequest) -> Result<LoweredDesign> {
    Lowering::unprojected().design(request)
}

#[derive(Debug, Eq, PartialEq)]
pub struct LoweredModel {
    pub design: LoweredDesign,
    pub graph: crate::abstraction::Graph,
    /// Snapshot before model-only helper declarations and expressions are added.
    pub(crate) rtl_design: Arc<Design>,
}

/// Bind annotated SVA state predicates to the same elaborated RTL and VIR arena.
/// Successful construction checks structure and types, not abstraction validity.
pub fn lower_with_model(
    request: &CompileRequest,
    source: &str,
    path: &str,
) -> Result<LoweredModel> {
    Lowering::unprojected().model(request, source, path)
}

/// A task-local snapshot of the preprocessed RTL, including its source locations.
/// No session can mix trees from one request with the VIR name of another.
pub(crate) struct ParsedRtl {
    trees: cxx::UniquePtr<bridge::ParsedRtl>,
    request: CompileRequest,
}

impl ParsedRtl {
    pub(crate) fn new(request: &CompileRequest) -> Result<Self> {
        Ok(Self {
            trees: bridge::parse_rtl(request)?,
            request: request.clone(),
        })
    }

    pub(crate) fn request(&self) -> &CompileRequest {
        &self.request
    }

    fn name(&self) -> &str {
        self.request
            .top_modules
            .first()
            .map_or("design", String::as_str)
    }

    fn session(
        &self,
        lowering: Lowering<'_>,
        model: Option<(&str, &str)>,
        startup: &str,
    ) -> Result<cxx::UniquePtr<bridge::SlangSession>> {
        if let Some((source, path)) = lowering.lemmas {
            validate_lemmas_source(source)?;
            if path.is_empty() {
                return Err(FrontendError(
                    "temporal lemma source name cannot be empty".into(),
                ));
            }
        }
        if model.is_some_and(|(_, path)| path.is_empty()) {
            return Err(FrontendError("model source name cannot be empty".into()));
        }
        let (source, path) = model.unwrap_or_default();
        let (lemmas, name) = lowering.lemmas.unwrap_or_default();
        Ok(bridge::open_parsed_session(
            &self.trees,
            source,
            path,
            startup,
            lemmas,
            name,
        )?)
    }
}

/// A host-selected set of assertion labels, never derived from proof input.
/// An empty selection slice means all assertion targets; `None` is the
/// unprojected design-inspection API and retains covers as well.
#[derive(Clone, Copy)]
pub struct Lowering<'a> {
    fixed: Option<&'a Arc<Design>>,
    targets: Option<&'a [String]>,
    lemmas: Option<(&'a str, &'a str)>,
}

fn validate_lemmas_source(source: &str) -> Result<()> {
    if source.len() > 1024 * 1024 || source.contains('\0') || source.contains('`') {
        return Err(FrontendError(
            "temporal lemmas file must be at most one MiB, without NUL or preprocessing".into(),
        ));
    }
    Ok(())
}

impl<'a> Lowering<'a> {
    fn unprojected() -> Self {
        Self {
            targets: None,
            lemmas: None,
            fixed: None,
        }
    }

    pub fn for_targets(names: &'a [String]) -> Self {
        Self {
            targets: Some(names),
            lemmas: None,
            fixed: None,
        }
    }

    pub fn with_lemmas(mut self, source: &'a str, path: &'a str) -> Self {
        self.lemmas = Some((source, path));
        self
    }

    pub(crate) fn with_fixed(mut self, fixed: &'a Arc<Design>) -> Self {
        self.fixed = Some(fixed);
        self
    }

    fn snapshot(self, rtl: &Design) -> Arc<Design> {
        // Only a full comparison of this session's independently lowered RTL
        // authorizes sharing. On mismatch keep the real projection, so graph
        // lowering (and its diagnostics) still precedes Task's integrity gate.
        if let Some(fixed) = self.fixed
            && fixed.as_ref() == rtl
        {
            Arc::clone(fixed)
        } else {
            Arc::new(rtl.clone())
        }
    }

    pub fn design(self, request: &CompileRequest) -> Result<LoweredDesign> {
        self.design_parsed(&ParsedRtl::new(request)?)
    }

    pub(crate) fn design_parsed(self, parsed: &ParsedRtl) -> Result<LoweredDesign> {
        let session = parsed.session(self, None, "")?;
        let mut lowerer = lower_session(parsed.name(), session, self)?;
        lowerer.lower_temporal_lemmas()?;
        Ok(lowerer.finish())
    }

    pub(crate) fn design_with_rtl_snapshot(
        self,
        parsed: &ParsedRtl,
    ) -> Result<(LoweredDesign, Design)> {
        let session = parsed.session(self, None, "")?;
        let mut lowerer = lower_session(parsed.name(), session, self)?;
        let rtl_design = lowerer.design.clone();
        lowerer.lower_temporal_lemmas()?;
        Ok((lowerer.finish(), rtl_design))
    }

    pub(crate) fn model(
        self,
        request: &CompileRequest,
        source: &str,
        path: &str,
    ) -> Result<LoweredModel> {
        self.model_parsed(&ParsedRtl::new(request)?, source, path)
    }

    pub(crate) fn model_parsed(
        self,
        parsed: &ParsedRtl,
        source: &str,
        path: &str,
    ) -> Result<LoweredModel> {
        let session = parsed.session(self, Some((source, path)), "")?;
        let mut lowerer = lower_session(parsed.name(), session, self)?;
        let rtl_design = self.snapshot(&lowerer.design);
        lowerer.lower_temporal_lemmas()?;
        let graph = lowerer.abstraction()?;
        Ok(LoweredModel {
            design: lowerer.finish(),
            graph,
            rtl_design,
        })
    }
}

/// Bind trusted startup predicates independently of the agent's certificate.
/// Both are lowered in the same session; startup expressions never become RTL assumptions.
pub fn lower_with_startup(
    request: &CompileRequest,
    source: &str,
    path: &str,
    startup: &crate::initialization::Sequence,
) -> Result<(LoweredModel, crate::initialization::ResolvedSequence)> {
    Lowering::unprojected().startup(request, source, path, startup)
}

impl Lowering<'_> {
    pub(crate) fn startup(
        self,
        request: &CompileRequest,
        source: &str,
        path: &str,
        startup: &crate::initialization::Sequence,
    ) -> Result<(LoweredModel, crate::initialization::ResolvedSequence)> {
        self.startup_parsed(&ParsedRtl::new(request)?, source, path, startup)
    }

    pub(crate) fn startup_parsed(
        self,
        parsed: &ParsedRtl,
        source: &str,
        path: &str,
        startup: &crate::initialization::Sequence,
    ) -> Result<(LoweredModel, crate::initialization::ResolvedSequence)> {
        let text = self::startup::source(startup).map_err(FrontendError)?;
        let session = parsed.session(self, Some((source, path)), &text)?;
        let mut lowerer = lower_session(parsed.name(), session, self)?;
        let rtl_design = self.snapshot(&lowerer.design);
        lowerer.lower_temporal_lemmas()?;
        let model = lowerer.session.pin_mut().startup()?;
        if !model.functions.is_empty() || model.entries.len() != startup.steps.len() {
            return Err(FrontendError(
                "startup must contain only boundary predicates".into(),
            ));
        }
        let scope = *lowerer
            .scopes
            .get(&model.scope)
            .ok_or_else(|| FrontendError("startup scope was not lowered".into()))?;
        let mut expressions = Vec::new();
        for (i, entry) in model.entries.iter().enumerate() {
            if entry.role != "vig_node" || entry.name != format!("Boundary{i}") {
                return Err(FrontendError("invalid startup boundary".into()));
            }
            expressions.push(lowerer.expression(
                entry.expr,
                scope,
                ExprContext::ExplicitClockOnly,
            )?);
        }
        let resolved =
            self::startup::resolve(startup, &lowerer.design, expressions).map_err(FrontendError)?;
        let graph = lowerer.abstraction()?;
        Ok((
            LoweredModel {
                design: lowerer.finish(),
                graph,
                rtl_design,
            },
            resolved,
        ))
    }
}

fn lower_session(
    name: &str,
    session: cxx::UniquePtr<bridge::SlangSession>,
    selection: Lowering<'_>,
) -> Result<Lowerer> {
    let status = session.status();
    if !status.ok {
        return Err(FrontendError(status.diagnostics.join("\n")));
    }
    let revision = include_str!("../../cpp/slang_config/revision.txt").trim();
    if !status
        .slang_version
        .rsplit_once('+')
        .is_some_and(|(_, hash)| hash.len() >= 7 && revision.starts_with(hash))
    {
        return Err(FrontendError(format!(
            "unsupported Slang version: {}",
            status.slang_version
        )));
    }
    let mut lowerer = Lowerer {
        session,
        design: Design::new(name),
        scopes: HashMap::new(),
        assertion_defaults: HashMap::new(),
        procedure_edge: None,
        bindings: HashMap::new(),
        declarations: Vec::new(),
        declared: HashSet::new(),
        parameter_members: HashSet::new(),
        types: HashMap::new(),
        loop_indices: HashMap::new(),
        loop_multiplier: 1,
        in_foreach_body: false,
    };
    let roots = lowerer.session.pin_mut().roots(
        selection.targets.is_some(),
        selection.targets.unwrap_or_default(),
    )?;
    if status.top_instance_count == 0 {
        return Err(FrontendError("no elaborated top instances".into()));
    }
    for root in roots {
        lowerer.declare(root, ScopeId::ROOT, false)?;
    }
    lowerer.fill()?;
    lowerer.materialize_static_locals();
    Ok(lowerer)
}

#[derive(Clone, Copy)]
enum Binding {
    Package(PackageId),
    Signal(SignalId),
    Variable(VariableId),
    Function(FunctionId),
    Constant(ExprId),
    Instance(InstanceId),
}

struct Lowerer {
    session: cxx::UniquePtr<bridge::SlangSession>,
    design: Design,
    scopes: HashMap<u32, ScopeId>,
    assertion_defaults: HashMap<ScopeId, bridge::AstAssertionDefaults>,
    procedure_edge: Option<(ScopeId, TimingId)>,
    bindings: HashMap<u32, Binding>,
    declarations: Vec<(u32, bridge::AstSymbol, ScopeId)>,
    declared: HashSet<u32>,
    parameter_members: HashSet<u32>,
    types: HashMap<u32, VirType>,
    loop_indices: HashMap<u32, ExprId>,
    loop_multiplier: usize,
    in_foreach_body: bool,
}

impl Lowerer {
    fn lower_temporal_lemmas(&mut self) -> Result<()> {
        let lemmas = self.session.pin_mut().temporal_lemmas()?;
        for lemma in lemmas {
            if lemma.name.is_empty()
                || !lemma
                    .name
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                return Err(FrontendError(format!(
                    "temporal lemma requires a simple identifier: {}",
                    lemma.name
                )));
            }
            if self
                .design
                .properties()
                .iter()
                .any(|p| p.name == lemma.name)
            {
                return Err(FrontendError(format!(
                    "temporal lemma collides with an existing RTL property: {}",
                    lemma.name
                )));
            }
            let scope = *self
                .scopes
                .get(&lemma.scope)
                .ok_or_else(|| FrontendError("temporal lemma scope was not lowered".into()))?;
            let (expression, _) = self.clocked_temporal(
                lemma.temporal,
                0,
                false,
                &lemma.source,
                scope,
                TemporalCategory::Property,
            )?;
            let source = self.source(&lemma.source);
            self.design.add_property(Property {
                id: PropertyId(0),
                name: lemma.name,
                scope,
                kind: PropertyKind::Assert,
                procedural: false,
                auxiliary: true,
                expression,
                actions: AssertionActionBlock::default(),
                source,
            });
        }
        Ok(())
    }

    fn finish(self) -> LoweredDesign {
        let status = self.session.status();
        LoweredDesign {
            source_files: self.design.source_files.clone(),
            design: self.design,
            diagnostics: status.diagnostics,
            slang_version: status.slang_version,
        }
    }
    fn source(&mut self, source: &bridge::AstSource) -> Option<SourceSpan> {
        if source.file.is_empty() {
            return None;
        }
        let files = &mut self.design.source_files;
        let file = files
            .iter()
            .position(|file| file == &source.file)
            .unwrap_or_else(|| {
                files.push(source.file.clone());
                files.len() - 1
            });
        Some(SourceSpan {
            file: file as u32,
            start: source.start,
            end: source.end,
        })
    }
    fn unsupported(&self, category: &str, kind: &str, source: &bridge::AstSource) -> FrontendError {
        FrontendError(format!(
            "unsupported {category} {kind} at {}:{}",
            source.file, source.start
        ))
    }
    fn binding(&self, id: u32) -> Result<Binding> {
        self.bindings
            .get(&id)
            .copied()
            .ok_or_else(|| FrontendError(format!("unbound Slang symbol {id}")))
    }
}
