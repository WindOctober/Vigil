use crate::vir::{BitVector, BitWidth, IndexRange, VirType};

use super::{Result, Symbol, SymbolicError};

/// The VIR type retains signedness, four-state capability, and array bounds.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Value {
    ty: VirType,
    kind: ValueKind,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ValueKind {
    /// An arbitrary value of the entire declared type, including array values.
    /// An unknown four-state bit is a concrete X, not a fresh symbolic bit.
    Symbol(Symbol),
    Bits(BitVector),
    String(Vec<u8>),
    /// Elements are in declaration order, not ascending numeric-index order.
    Array(Vec<Value>),
    Record(Vec<Value>),
    /// Compact representation of an array whose elements have the same value.
    RepeatedArray {
        element: Box<Value>,
        length: u64,
    },
}

impl Value {
    pub fn ty(&self) -> &VirType {
        &self.ty
    }

    pub fn kind(&self) -> &ValueKind {
        &self.kind
    }

    pub(super) fn symbol(ty: &VirType, symbol: Symbol) -> Result<Self> {
        validate_type(ty)?;
        Ok(Self {
            ty: ty.clone(),
            kind: ValueKind::Symbol(symbol),
        })
    }

    /// IEEE variable defaults, before declaration initializers and processes.
    pub fn default_variable(ty: &VirType) -> Result<Self> {
        validate_type(ty)?;
        let kind = match ty {
            VirType::Integral { .. }
            | VirType::PackedAggregate { .. }
            | VirType::PackedArray { .. } => {
                let (width, four_state) = integral_shape(ty)?;
                let mut bits = BitVector::zero(
                    BitWidth::new(width).map_err(|e| SymbolicError(e.to_string()))?,
                );
                if four_state {
                    bits.x_mask.fill(u64::MAX);
                    if width % 64 != 0 {
                        *bits.x_mask.last_mut().unwrap() = (1u64 << (width % 64)) - 1;
                    }
                }
                ValueKind::Bits(bits)
            }
            VirType::UnpackedStruct { fields } => ValueKind::Record(
                fields
                    .iter()
                    .map(|f| Self::default_variable(&f.ty))
                    .collect::<Result<_>>()?,
            ),
            VirType::FixedArray { element, range } => ValueKind::RepeatedArray {
                element: Box::new(Self::default_variable(element)?),
                length: range_length(*range),
            },
            VirType::String => ValueKind::String(Vec::new()),
            VirType::Void => unreachable!("validated value type"),
        };
        Ok(Self {
            ty: ty.clone(),
            kind,
        })
    }

    pub(super) fn bits(ty: &VirType, bits: &BitVector) -> Result<Self> {
        let (width, four_state) = integral_shape(ty)?;
        let words = width.div_ceil(64) as usize;
        if bits.width.get() != width
            || bits.value.len() != words
            || bits.x_mask.len() != words
            || bits.z_mask.len() != words
        {
            return Err(SymbolicError(
                "constant width or word count does not match its type".into(),
            ));
        }
        for index in 0..words {
            let x = bits.x_mask[index];
            let z = bits.z_mask[index];
            if x & z != 0 || (!four_state && (x | z) != 0) {
                return Err(SymbolicError(
                    "constant has invalid X/Z masks for its type".into(),
                ));
            }
            if index + 1 == words && width % 64 != 0 {
                let padding = u64::MAX << (width % 64);
                if (bits.value[index] | x | z) & padding != 0 {
                    return Err(SymbolicError(
                        "constant contains nonzero padding bits".into(),
                    ));
                }
            }
        }
        let mut bits = bits.clone();
        for ((value, x), z) in bits.value.iter_mut().zip(&bits.x_mask).zip(&bits.z_mask) {
            *value &= !(x | z);
        }
        Ok(Self {
            ty: ty.clone(),
            kind: ValueKind::Bits(bits),
        })
    }

    pub(super) fn string(ty: &VirType, bytes: &[u8]) -> Result<Self> {
        if *ty != VirType::String {
            return Err(SymbolicError(
                "string constant has a non-string type".into(),
            ));
        }
        Ok(Self {
            ty: ty.clone(),
            kind: ValueKind::String(bytes.to_vec()),
        })
    }

    pub(super) fn array(ty: &VirType, elements: Vec<Value>) -> Result<Self> {
        let VirType::FixedArray { element, range } = ty else {
            return Err(SymbolicError("array constant has a non-array type".into()));
        };
        if elements.len() as u64 != range_length(*range)
            || elements.iter().any(|value| value.ty() != element.as_ref())
        {
            return Err(SymbolicError(
                "array constant does not match its declared shape".into(),
            ));
        }
        Ok(Self {
            ty: ty.clone(),
            kind: ValueKind::Array(elements),
        })
    }

    /// Inspect a concrete unpacked array without flattening its declared indices.
    /// Symbolic arrays require a future select term and are not evaluated here.
    pub fn element(&self, index: i32) -> Result<&Value> {
        let VirType::FixedArray { range, .. } = self.ty else {
            return Err(SymbolicError("value is not an unpacked array".into()));
        };
        if index < range.left.min(range.right) || index > range.left.max(range.right) {
            return Err(SymbolicError(format!(
                "array index {index} is outside its declared range"
            )));
        }
        let offset = (i64::from(index) - i64::from(range.left)).unsigned_abs();
        match &self.kind {
            ValueKind::Array(elements) => Ok(&elements[offset as usize]),
            ValueKind::RepeatedArray { element, .. } => Ok(element),
            _ => Err(SymbolicError(
                "symbolic array selection requires expression evaluation".into(),
            )),
        }
    }
}

pub(super) fn integral_shape(ty: &VirType) -> Result<(u32, bool)> {
    match ty {
        VirType::Integral {
            width, four_state, ..
        }
        | VirType::PackedAggregate {
            width, four_state, ..
        } if width.get() != 0 => Ok((width.get(), *four_state)),
        VirType::PackedArray { element, range, .. } => {
            let (element_width, four_state) = integral_shape(element)?;
            let width = u64::from(element_width) * range_length(*range);
            let width = u32::try_from(width).map_err(|_| {
                SymbolicError("packed width exceeds the VIR width representation".into())
            })?;
            Ok((width, four_state))
        }
        _ => Err(SymbolicError(
            "expected a nonempty integral value type".into(),
        )),
    }
}

fn validate_type(ty: &VirType) -> Result<()> {
    match ty {
        VirType::Integral { .. }
        | VirType::PackedAggregate { .. }
        | VirType::PackedArray { .. } => {
            integral_shape(ty)?;
            Ok(())
        }
        VirType::UnpackedStruct { fields } => fields.iter().try_for_each(|f| validate_type(&f.ty)),
        VirType::FixedArray { element, .. } => validate_type(element),
        VirType::String => Ok(()),
        VirType::Void => Err(SymbolicError("void has no symbolic value".into())),
    }
}

fn range_length(range: IndexRange) -> u64 {
    (i64::from(range.left) - i64::from(range.right)).unsigned_abs() + 1
}
