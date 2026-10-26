#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct SourceSpan {
    pub file: u32,
    pub start: u32,
    pub end: u32,
}
