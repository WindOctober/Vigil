use super::{ExprId, ScopeId, SignalId, SourceSpan, VariableId, VariableLifetime, VirType};

/// Analysis or interface role, independent of the declaration's net/variable kind.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SignalKind {
    Input,
    Output,
    State,
    Wire,
    Auxiliary,
}

/// Built-in net kinds without charge-storage behavior or user-defined resolution.
/// This distinction is structural; VIR does not yet implement net resolution.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NetKind {
    Wire,
    Tri,
    UWire,
    WAnd,
    WOr,
    TriAnd,
    TriOr,
    Tri0,
    Tri1,
    Supply0,
    Supply1,
}

/// Module storage category, corresponding to Slang's VariableSymbol / NetSymbol.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SignalStorage {
    /// Module variables have static lifetime. Their declaration initialization
    /// precedes procedural execution and must not become an ordinary initial block.
    Variable {
        /// None preserves the absence of an explicit declaration initializer;
        /// it does not imply a zero value. Default values depend on the type.
        initializer: Option<ExprId>,
        is_const: bool,
    },
    /// A net declaration assignment is represented by a ContinuousAssign in the
    /// owning scope, including its delay and strength, not by a variable initializer.
    Net(NetKind),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Signal {
    pub id: SignalId,
    pub name: String,
    pub scope: ScopeId,
    pub ty: VirType,
    pub kind: SignalKind,
    pub storage: SignalStorage,
    pub source: Option<SourceSpan>,
}

/// Function formals, return variables, and block-local declarations.
/// A VariableId identifies a declaration, not an automatic invocation's storage.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Variable {
    pub id: VariableId,
    pub name: String,
    pub scope: ScopeId,
    pub ty: VirType,
    pub lifetime: VariableLifetime,
    pub is_const: bool,
    pub initializer: Option<ExprId>,
    pub source: Option<SourceSpan>,
}
