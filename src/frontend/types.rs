use super::*;

impl Lowerer {
    pub(super) fn ty(&mut self, id: u32) -> Result<VirType> {
        if let Some(ty) = self.types.get(&id) {
            return Ok(ty.clone());
        }
        let info = self.session.pin_mut().type_info(id)?;
        let ty = match info.kind.as_str() {
            "VoidType" => VirType::Void,
            "StringType" => VirType::String,
            // Slang has already checked enum assignment compatibility. Its
            // elaborated integral type supplies the runtime bit representation.
            "ScalarType" | "PredefinedIntegerType" | "EnumType" => VirType::Integral {
                width: BitWidth::new(info.width).map_err(|e| FrontendError(e.to_string()))?,
                signed: info.is_signed,
                four_state: info.four_state,
            },
            "PackedStructType" | "PackedUnionType" | "UnpackedStructType" => {
                let fields = info
                    .fields
                    .into_iter()
                    .map(|f| {
                        Ok(RecordField {
                            name: f.name,
                            offset: f.offset,
                            ty: self.ty(f.ty)?,
                        })
                    })
                    .collect::<Result<Vec<_>>>()?
                    .into();
                if info.kind == "UnpackedStructType" {
                    VirType::UnpackedStruct { fields }
                } else {
                    VirType::PackedAggregate {
                        kind: if info.kind == "PackedUnionType" {
                            PackedAggregateKind::Union
                        } else {
                            PackedAggregateKind::Struct
                        },
                        width: BitWidth::new(info.width)
                            .map_err(|e| FrontendError(e.to_string()))?,
                        signed: info.is_signed,
                        four_state: info.four_state,
                        fields,
                    }
                }
            }
            "PackedArrayType" => VirType::PackedArray {
                element: Box::new(self.ty(info.element)?),
                range: IndexRange {
                    left: info.left,
                    right: info.right,
                },
                signed: info.is_signed,
            },
            "FixedSizeUnpackedArrayType" => VirType::FixedArray {
                element: Box::new(self.ty(info.element)?),
                range: IndexRange {
                    left: info.left,
                    right: info.right,
                },
            },
            kind => return Err(FrontendError(format!("unsupported Slang type {kind}"))),
        };
        self.types.insert(id, ty.clone());
        Ok(ty)
    }

    pub(super) fn constant(
        &mut self,
        id: u32,
        ty: VirType,
        source: Option<SourceSpan>,
    ) -> Result<ExprId> {
        let value = self.session.pin_mut().constant(id)?;
        let kind = match value.kind.as_str() {
            "Integer" => ExprKind::Constant(BitVector {
                width: BitWidth::new(value.width).map_err(|e| FrontendError(e.to_string()))?,
                value: value.value,
                x_mask: value.x,
                z_mask: value.z,
            }),
            "String" => ExprKind::StringConstant(value.bytes),
            "Array" if let VirType::UnpackedStruct { fields } = &ty => {
                if fields.len() != value.elements.len() {
                    return Err(FrontendError("invalid Slang struct constant".into()));
                }
                ExprKind::AssignmentPattern(
                    fields
                        .iter()
                        .zip(value.elements)
                        .map(|(f, id)| self.constant(id, f.ty.clone(), source))
                        .collect::<Result<_>>()?,
                )
            }
            "Array" => {
                let VirType::FixedArray { element, .. } = &ty else {
                    return Err(FrontendError(
                        "array constant requires a fixed array type".into(),
                    ));
                };
                let mut elements = Vec::new();
                for id in value.elements {
                    elements.push(self.constant(id, *element.clone(), source)?);
                }
                ExprKind::ArrayConstant(elements)
            }
            kind => return Err(FrontendError(format!("unsupported constant {kind}"))),
        };
        Ok(self.design.add_expr(Expr { kind, ty, source }))
    }
}
