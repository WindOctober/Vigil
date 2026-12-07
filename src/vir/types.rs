use std::fmt;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct BitWidth(pub u32);

impl BitWidth {
    pub fn new(width: u32) -> Result<Self, WidthError> {
        if width == 0 {
            Err(WidthError)
        } else {
            Ok(Self(width))
        }
    }

    pub fn get(self) -> u32 {
        self.0
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct WidthError;

impl fmt::Display for WidthError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("VIR bit widths must be non-zero")
    }
}

impl std::error::Error for WidthError {}

/// Elaborated declaration bounds. Direction and negative indices are preserved.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IndexRange {
    pub left: i32,
    pub right: i32,
}

/// RTL value types; array dimensions are ordered from outermost to innermost.
/// This is a structural subset, not a replacement for Slang's type checking.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum VirType {
    Void,
    String,
    Integral {
        width: BitWidth,
        signed: bool,
        four_state: bool,
    },
    PackedArray {
        element: Box<VirType>,
        range: IndexRange,
        signed: bool,
    },
    PackedAggregate {
        kind: PackedAggregateKind,
        width: BitWidth,
        signed: bool,
        four_state: bool,
        fields: std::sync::Arc<[RecordField]>,
    },
    UnpackedStruct {
        fields: std::sync::Arc<[RecordField]>,
    },
    FixedArray {
        element: Box<VirType>,
        range: IndexRange,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RecordField {
    pub name: String,
    /// Offset in the storage encoding, not an SV bit index for an unpacked record.
    pub offset: u32,
    pub ty: VirType,
}

impl VirType {
    pub fn is_unpacked_storage(&self) -> bool {
        matches!(self, Self::FixedArray { .. } | Self::UnpackedStruct { .. })
    }

    pub fn record_field(&self, index: u32) -> Option<&RecordField> {
        match self {
            Self::PackedAggregate { fields, .. } | Self::UnpackedStruct { fields } => {
                fields.get(index as usize)
            }
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PackedAggregateKind {
    Struct,
    /// Equal-width, untagged views of one word.
    Union,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BitVector {
    pub width: BitWidth,
    pub value: Vec<u64>,
    pub x_mask: Vec<u64>,
    pub z_mask: Vec<u64>,
}

impl BitVector {
    pub fn zero(width: BitWidth) -> Self {
        let words = usize::try_from(width.get().div_ceil(64)).expect("width fits usize");
        Self {
            width,
            value: vec![0; words],
            x_mask: vec![0; words],
            z_mask: vec![0; words],
        }
    }
}
