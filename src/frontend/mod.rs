//! Owned Slang-to-VIR conversion. No JSON, subprocesses, or borrowed C++ AST escapes.
mod declarations;
mod expressions;
mod model;
mod startup;
mod statements;
mod temporal;
mod types;

use crate::ffi::{CompileRequest, bridge};
use crate::vir::*;
use std::collections::{HashMap, HashSet};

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
    Property(TimingId),
    AssertionAction(TimingId),
    /// IEEE 16.9.3: no clock flow into disable conditions or clock expressions.
    ExplicitClockOnly,
}

impl ExprContext {
    fn inherited_clock(self) -> Option<TimingId> {
        match self {
            Self::Property(clock) | Self::AssertionAction(clock) => Some(clock),
            Self::Procedural | Self::PortOutput(_) | Self::ExplicitClockOnly => None,
        }
    }
}

#[derive(Debug)]
pub struct LoweredDesign {
    pub design: Design,
    /// SourceSpan.file indexes this owned table; no Slang buffers remain borrowed.
    pub source_files: Vec<String>,
    pub diagnostics: Vec<String>,
    pub slang_version: String,
}

pub fn lower(request: &CompileRequest) -> Result<LoweredDesign> {
    let session = bridge::open_session(request)?;
    Ok(lower_session(request, session)?.finish())
}

#[derive(Debug)]
pub struct LoweredModel {
    pub design: LoweredDesign,
    pub graph: crate::abstraction::Graph,
    /// Snapshot before model-only helper declarations and expressions are added.
    pub(crate) rtl_design: Design,
}

/// Bind annotated SVA state predicates to the same elaborated RTL and VIR arena.
/// Successful construction checks structure and types, not abstraction validity.
pub fn lower_with_model(
    request: &CompileRequest,
    source: &str,
    path: &str,
) -> Result<LoweredModel> {
    let session = bridge::open_model_session(request, source, path)?;
    let mut lowerer = lower_session(request, session)?;
    let rtl_design = lowerer.design.clone();
    let graph = lowerer.abstraction()?;
    Ok(LoweredModel {
        design: lowerer.finish(),
        graph,
        rtl_design,
    })
}

/// Bind trusted startup predicates independently of the agent's certificate.
/// Both are lowered in the same session; startup expressions never become RTL assumptions.
pub fn lower_with_startup(
    request: &CompileRequest,
    source: &str,
    path: &str,
    startup: &crate::initialization::Sequence,
) -> Result<(LoweredModel, crate::initialization::ResolvedSequence)> {
    let text = self::startup::source(startup).map_err(FrontendError)?;
    let session = bridge::open_startup_session(request, source, path, &text)?;
    let mut lowerer = lower_session(request, session)?;
    let rtl_design = lowerer.design.clone();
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
        expressions.push(lowerer.expression(entry.expr, scope, ExprContext::ExplicitClockOnly)?);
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

fn lower_session(
    request: &CompileRequest,
    session: cxx::UniquePtr<bridge::SlangSession>,
) -> Result<Lowerer> {
    let status = session.status();
    if !status.ok {
        return Err(FrontendError(status.diagnostics.join("\n")));
    }
    if !status.slang_version.starts_with("12.0.") && status.slang_version != "12.0" {
        return Err(FrontendError(format!(
            "unsupported Slang version: {}",
            status.slang_version
        )));
    }
    let mut lowerer = Lowerer {
        session,
        design: Design::new(
            request
                .top_modules
                .first()
                .map(String::as_str)
                .unwrap_or("design"),
        ),
        files: Vec::new(),
        scopes: HashMap::new(),
        bindings: HashMap::new(),
        declarations: Vec::new(),
        declared: HashSet::new(),
        types: HashMap::new(),
    };
    let roots = lowerer.session.pin_mut().roots()?;
    if status.top_instance_count == 0 {
        return Err(FrontendError("no elaborated top instances".into()));
    }
    for root in roots {
        lowerer.declare(root, ScopeId::ROOT, false)?;
    }
    lowerer.fill()?;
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
    files: Vec<String>,
    scopes: HashMap<u32, ScopeId>,
    bindings: HashMap<u32, Binding>,
    declarations: Vec<(u32, bridge::AstSymbol, ScopeId)>,
    declared: HashSet<u32>,
    types: HashMap<u32, VirType>,
}

impl Lowerer {
    fn finish(self) -> LoweredDesign {
        let status = self.session.status();
        LoweredDesign {
            design: self.design,
            source_files: self.files,
            diagnostics: status.diagnostics,
            slang_version: status.slang_version,
        }
    }
    fn source(&mut self, source: &bridge::AstSource) -> Option<SourceSpan> {
        if source.file.is_empty() {
            return None;
        }
        let file = self
            .files
            .iter()
            .position(|file| file == &source.file)
            .unwrap_or_else(|| {
                self.files.push(source.file.clone());
                self.files.len() - 1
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
