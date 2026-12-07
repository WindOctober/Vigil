use super::{
    AssignmentExpr, BitVector, CallArgument, ExprId, FunctionId, SampledValueExpr, ScopeId,
    SignalId, SourceSpan, VariableId, VirType,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnaryOp {
    Not,
    BitwiseNot,
    Negate,
    Plus,
    ReduceAnd,
    ReduceOr,
    ReduceXor,
    ReduceNand,
    ReduceNor,
    ReduceXnor,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BinaryOp {
    Add,
    Subtract,
    Multiply,
    Divide,
    Modulo,
    Power,
    BitAnd,
    BitOr,
    BitXor,
    BitXnor,
    LogicalAnd,
    LogicalOr,
    LogicalImplication,
    LogicalEquivalence,
    Equal,
    NotEqual,
    CaseEqual,
    CaseNotEqual,
    WildcardEqual,
    WildcardNotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    LogicalShiftLeft,
    LogicalShiftRight,
    ArithmeticShiftLeft,
    ArithmeticShiftRight,
}

/// Corresponds to Slang's simple, indexed-up, and indexed-down range selections.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RangeSelectionKind {
    Simple,
    IndexedUp,
    IndexedDown,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RangeSelection {
    pub kind: RangeSelectionKind,
    /// Left bound for `[left:right]`, or base for `[base +: width]` / `[base -: width]`.
    pub left: ExprId,
    /// Right bound for a simple selection, otherwise the width expression.
    pub right: ExprId,
}

/// Stream ordering, not an arithmetic or logical shift operation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StreamingDirection {
    /// `>>`: retain left-to-right stream order.
    LeftToRight,
    /// `<<`: reverse the order of slices, retaining the bit order within each slice.
    RightToLeft,
}

/// The optional `with [...]` selector of an individual stream operand.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StreamRange {
    Index(ExprId),
    Range(RangeSelection),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StreamElement<T> {
    pub operand: T,
    pub with: Option<StreamRange>,
}

/// Streaming structure shared by value expressions and assignment targets.
/// The frontend resolves type-valued slice sizes to bit counts. Operand order and
/// selectors are retained; packing, unpacking, and resizing are not evaluated here.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StreamingConcat<T> {
    pub direction: StreamingDirection,
    /// Positive elaborated slice width; an omitted slice size resolves to one bit.
    pub slice_size: u64,
    pub streams: Vec<StreamElement<T>>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LValue {
    Signal(SignalId),
    Variable(VariableId),
    Member {
        value: Box<LValue>,
        field: u32,
    },
    ElementSelect {
        value: Box<LValue>,
        index: ExprId,
    },
    RangeSelect {
        value: Box<LValue>,
        selection: RangeSelection,
    },
    Concat(Vec<LValue>),
    StreamingConcat(StreamingConcat<LValue>),
}

impl LValue {
    /// Collect storage roots only; index expressions are reads, not write targets.
    pub(crate) fn collect_signals(&self, output: &mut Vec<SignalId>) {
        match self {
            Self::Signal(signal) => output.push(*signal),
            Self::Variable(_) => {}
            Self::Member { value, .. }
            | Self::ElementSelect { value, .. }
            | Self::RangeSelect { value, .. } => {
                value.collect_signals(output);
            }
            Self::Concat(values) => {
                for value in values {
                    value.collect_signals(output);
                }
            }
            Self::StreamingConcat(stream) => {
                for element in &stream.streams {
                    element.operand.collect_signals(output);
                }
            }
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InsideItem {
    Value(ExprId),
    /// Inclusive bounds; a missing endpoint denotes `$`.
    Range {
        lower: Option<ExprId>,
        upper: Option<ExprId>,
    },
}

impl InsideItem {
    pub(crate) fn operands(self) -> impl DoubleEndedIterator<Item = ExprId> {
        match self {
            Self::Value(id) => [Some(id), None],
            Self::Range { lower, upper } => [lower, upper],
        }
        .into_iter()
        .flatten()
    }
}

/// Common single-argument integral system functions, not arbitrary subroutine calls.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IntegralBuiltin {
    IsUnknown,
    CountOnes,
    OneHot,
    OneHot0,
    Clog2,
}

/// Diagnostic operations are retained, not executed or treated as pure functions.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DiagnosticBuiltin {
    Error,
    Warning,
    Info,
    Fatal,
    Display,
    Strobe,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ConversionKind {
    Implicit,
    Explicit,
    /// Reinterpret the same bits using the result type's signedness (§11.7).
    Signing,
    Propagated,
    /// Conversion context only; the stream operation has its own expression node.
    StreamingConcat,
    BitstreamCast,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExprKind {
    Assignment(AssignmentExpr),
    /// Read the place already selected by the enclosing compound assignment.
    LValueReference,
    /// Read-modify-write with a single evaluation of the lvalue selectors.
    Update {
        target: LValue,
        decrement: bool,
        postfix: bool,
    },
    Urandom,
    Constant(BitVector),
    /// Fixed unpacked array constant elements in declaration (left-to-right) order.
    ArrayConstant(Vec<ExprId>),
    /// Decoded string bytes; packed integral string literals use Constant instead.
    StringConstant(Vec<u8>),
    Signal(SignalId),
    Variable(VariableId),
    Member {
        value: ExprId,
        field: u32,
    },
    Call {
        function: FunctionId,
        arguments: Vec<CallArgument>,
    },
    Unary {
        op: UnaryOp,
        operand: ExprId,
    },
    Binary {
        op: BinaryOp,
        left: ExprId,
        right: ExprId,
    },
    Ternary {
        condition: ExprId,
        when_true: ExprId,
        when_false: ExprId,
    },
    ElementSelect {
        value: ExprId,
        index: ExprId,
    },
    RangeSelect {
        value: ExprId,
        selection: RangeSelection,
    },
    Concat(Vec<ExprId>),
    /// Slang-resolved struct fields or fixed-size array elements in declaration order.
    AssignmentPattern(Vec<ExprId>),
    StreamingConcat(StreamingConcat<ExprId>),
    Replication {
        count: ExprId,
        value: ExprId,
    },
    Inside {
        value: ExprId,
        items: Vec<InsideItem>,
    },
    /// The destination type is the enclosing expression's resolved `ty`.
    Cast {
        kind: ConversionKind,
        is_const_cast: bool,
        value: ExprId,
    },
    SampledValue(SampledValueExpr),
    IntegralCall {
        function: IntegralBuiltin,
        argument: ExprId,
    },
    /// Only receiver and count are operands; the table is elaborated type metadata.
    EnumStep {
        receiver: ExprId,
        count: Option<ExprId>,
        backwards: bool,
        members: Vec<ExprId>,
        default: ExprId,
    },
    DiagnosticCall {
        kind: DiagnosticBuiltin,
        /// Evaluated operands, with diagnostic-only formatting wrappers removed.
        arguments: Vec<ExprId>,
        scope: ScopeId,
    },
    /// `$time`, with the resolved decimal exponent of the calling scope's time unit.
    Time {
        unit_exponent: i8,
    },
}

/// Every node retains its frontend-resolved result type, including intermediate nodes.
/// Construction does not perform type inference, evaluation, or legality checking.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Expr {
    pub kind: ExprKind,
    pub ty: VirType,
    pub source: Option<SourceSpan>,
}

impl Expr {
    pub fn new(kind: ExprKind, ty: VirType) -> Self {
        Self {
            kind,
            ty,
            source: None,
        }
    }

    pub fn constant(value: BitVector, signed: bool, four_state: bool) -> Self {
        let ty = VirType::Integral {
            width: value.width,
            signed,
            four_state,
        };
        Self::new(ExprKind::Constant(value), ty)
    }
}
