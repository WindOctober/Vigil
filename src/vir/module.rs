//! Module identity and elaborated instance bodies, following Slang's
//! DefinitionSymbol / InstanceSymbol / InstanceBodySymbol separation.

use super::{
    Design, ExprId, ExprKind, InstanceId, LValue, ModuleId, ScopeId, ScopeKind, ScopeMember,
    SignalId, SourceSpan, VirType,
};

/// Source-level identity only. Parameterized syntax is owned by Slang, not VIR.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModuleDefinition {
    pub id: ModuleId,
    pub name: String,
    pub source: Option<SourceSpan>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PortDirection {
    Input,
    Output,
    InOut,
    Ref,
}

/// Bound actuals in the enclosing instance. `None` on a port denotes no actual.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PortConnection {
    Input(ExprId),
    Output(LValue),
    InOut(LValue),
    Ref(LValue),
}

/// Simple signal ports; interface and composite ports are not represented here.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModulePort {
    pub name: String,
    pub direction: PortDirection,
    pub internal: SignalId,
    pub connection: Option<PortConnection>,
    pub source: Option<SourceSpan>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ParameterValue {
    /// Resolved constant expression; not a runtime input.
    Value(ExprId),
    Type(VirType),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Parameter {
    pub name: String,
    pub value: ParameterValue,
    pub is_local: bool,
    pub source: Option<SourceSpan>,
}

/// Each instance owns a distinct elaborated scope, including specialized functions.
/// Signals, continuous drivers, processes, properties, and nested scopes refer
/// to this scope by ID. The body scope indexes direct members; use
/// Design::instance_members to include nested generate members without entering
/// child instances or function / procedural block scopes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModuleInstance {
    pub id: InstanceId,
    pub definition: ModuleId,
    pub scope: ScopeId,
    pub parameters: Vec<Parameter>,
    /// Declaration order is preserved; named connections are resolved by Slang.
    pub ports: Vec<ModulePort>,
    pub source: Option<SourceSpan>,
}

impl Design {
    /// Only root-instance input ports are independent environment inputs.
    pub fn top_input_signals(&self) -> impl Iterator<Item = SignalId> + '_ {
        self.instances()
            .iter()
            .filter(|i| self.scope(i.scope).parent == Some(ScopeId::ROOT))
            .flat_map(|i| &i.ports)
            .filter(|p| p.direction == PortDirection::Input)
            .map(|p| p.internal)
    }

    /// Follow value-preserving input-port wires. Arbitrary port expressions are
    /// not clock aliases; they need an event scheduler rather than edge renaming.
    pub fn resolve_input_alias(&self, mut signal: SignalId) -> Option<SignalId> {
        for _ in 0..=self.signals().len() {
            let connection = self
                .instances()
                .iter()
                .flat_map(|i| &i.ports)
                .find(|p| p.internal == signal && p.direction == PortDirection::Input)
                .and_then(|p| p.connection.as_ref());
            let Some(PortConnection::Input(value)) = connection else {
                return Some(signal);
            };
            let mut value = *value;
            loop {
                let expression = self.expression(value);
                match expression.kind {
                    ExprKind::Signal(source) if self.signal(signal).ty == expression.ty => {
                        signal = source;
                        break;
                    }
                    ExprKind::Cast { value: operand, .. }
                        if expression.ty == self.expression(operand).ty =>
                    {
                        value = operand
                    }
                    _ => return None,
                }
            }
        }
        None
    }
}

/// A borrowed structural walk of one instance, including selected generate scopes.
/// Child instances and functions are yielded as members but their bodies are not entered.
pub struct InstanceMembers<'a> {
    design: &'a Design,
    stack: Vec<std::slice::Iter<'a, ScopeMember>>,
}

impl<'a> InstanceMembers<'a> {
    pub(super) fn new(design: &'a Design, instance: InstanceId) -> Self {
        let scope = design.instance(instance).scope;
        Self {
            design,
            stack: vec![design.scope(scope).members().iter()],
        }
    }
}

impl Iterator for InstanceMembers<'_> {
    type Item = ScopeMember;

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            let iter = self.stack.last_mut()?;
            if let Some(&member) = iter.next() {
                if let ScopeMember::Scope(id) = member {
                    let scope = self.design.scope(id);
                    if scope.kind == ScopeKind::Generate {
                        self.stack.push(scope.members().iter());
                    }
                }
                return Some(member);
            }
            self.stack.pop();
        }
    }
}
