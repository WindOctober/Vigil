use super::{SignalId, SourceSpan, VirType};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SignalKind {
    Input,
    Output,
    State,
    Wire,
    Auxiliary,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Signal {
    pub id: SignalId,
    pub name: String,
    pub ty: VirType,
    pub kind: SignalKind,
    pub source: Option<SourceSpan>,
}
