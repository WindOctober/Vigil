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
    PackedStruct {
        width: BitWidth,
        signed: bool,
        four_state: bool,
        fields: std::sync::Arc<[PackedField]>,
    },
    FixedArray {
        element: Box<VirType>,
        range: IndexRange,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackedField {
    pub name: String,
    /// Offset from the least significant bit of the containing struct.
    pub offset: u32,
    pub ty: VirType,
}

impl VirType {
    pub fn packed_field(&self, index: u32) -> Option<&PackedField> {
        match self {
            Self::PackedStruct { fields, .. } => fields.get(index as usize),
            _ => None,
        }
    }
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
