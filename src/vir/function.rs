//! Non-method functions modeled after Slang's SubroutineSymbol and FormalArgumentSymbol.

use super::{ExprId, FunctionId, LValue, ScopeId, SourceSpan, StatementId, VariableId, VirType};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum VariableLifetime {
    Static,
    Automatic,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ArgumentDirection {
    Input,
    Output,
    InOut,
    Ref,
    ConstRef,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FormalArgument {
    pub variable: VariableId,
    pub direction: ArgumentDirection,
    pub default: Option<ExprId>,
}

/// Actual arguments in formal declaration order, after named/default binding.
/// Writable and reference actuals remain lvalues, rather than copied input values.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CallArgument {
    Input(ExprId),
    Output(Option<LValue>),
    InOut(LValue),
    Ref(LValue),
    ConstRef(LValue),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Function {
    pub id: FunctionId,
    pub name: String,
    pub scope: ScopeId,
    pub return_type: VirType,
    /// The implicit variable used by assignments to the function name.
    pub return_variable: Option<VariableId>,
    pub default_lifetime: VariableLifetime,
    pub arguments: Vec<FormalArgument>,
    /// `None` is an unfilled declaration, not an empty executable function.
    pub body: Option<StatementId>,
    pub source: Option<SourceSpan>,
}
