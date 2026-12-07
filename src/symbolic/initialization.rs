use crate::vir::{Design, ExprId, ExprKind, SignalStorage, VariableLifetime, VirType};

use super::{Result, StorageId, SymbolicError, Value};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Initializer {
    Value(Value),
    /// Not executed. The evaluator must preserve initialization scheduling and
    /// side effects; this expression is never silently replaced by a free value.
    Expression(ExprId),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VariableInitialization {
    pub target: StorageId,
    /// Type default before any explicit declaration initializer is evaluated.
    pub default: Value,
    pub initializer: Option<Initializer>,
}

impl VariableInitialization {
    /// Available only when no runtime evaluation is needed for this declaration.
    pub fn constant_value(&self) -> Result<&Value> {
        match &self.initializer {
            None => Ok(&self.default),
            Some(Initializer::Value(value)) => Ok(value),
            Some(Initializer::Expression(id)) => Err(SymbolicError(format!(
                "declaration initializer {id:?} requires execution"
            ))),
        }
    }
}

/// Storage initialization only, not a complete Init relation or a post-reset state.
/// Nets require driver resolution; automatic locals require activation-specific
/// initialization. Port connections, initial processes, and time-zero activation
/// of always_comb are deliberately not executed here. Entry order does not assert
/// an execution order between runtime declaration initializers.
#[derive(Debug)]
pub struct DeclarationInitialization<'design> {
    design: &'design Design,
    variables: Vec<VariableInitialization>,
}

impl<'design> DeclarationInitialization<'design> {
    pub fn from_design(design: &'design Design) -> Result<Self> {
        let mut result = Self {
            design,
            variables: Vec::new(),
        };
        for signal in design.signals() {
            if let SignalStorage::Variable { initializer, .. } = signal.storage {
                result.add(StorageId::Signal(signal.id), &signal.ty, initializer)?;
            }
        }
        for variable in design.variables() {
            if variable.lifetime == VariableLifetime::Static
                && !design.static_slots.contains_key(&variable.id)
                && !design.call_scratch.contains(&variable.id)
            {
                result.add(
                    StorageId::Variable(variable.id),
                    &variable.ty,
                    variable.initializer,
                )?;
            }
        }
        Ok(result)
    }

    pub fn design(&self) -> &'design Design {
        self.design
    }

    pub fn variables(&self) -> &[VariableInitialization] {
        &self.variables
    }

    fn add(&mut self, target: StorageId, ty: &VirType, expression: Option<ExprId>) -> Result<()> {
        let initializer = expression
            .map(|id| {
                let expr = self.design.expressions.get(id.0 as usize).ok_or_else(|| {
                    SymbolicError(format!("invalid initializer expression {id:?}"))
                })?;
                if expr.ty != *ty {
                    return Err(SymbolicError(format!(
                        "initializer type does not match {target:?}"
                    )));
                }
                Ok(match constant(self.design, id)? {
                    Some(value) => Initializer::Value(value),
                    None => Initializer::Expression(id),
                })
            })
            .transpose()?;
        self.variables.push(VariableInitialization {
            target,
            default: Value::default_variable(ty)?,
            initializer,
        });
        Ok(())
    }
}

fn constant(design: &Design, id: ExprId) -> Result<Option<Value>> {
    let expression = design
        .expressions
        .get(id.0 as usize)
        .ok_or_else(|| SymbolicError(format!("invalid constant expression {id:?}")))?;
    Ok(Some(match &expression.kind {
        ExprKind::Constant(bits) => Value::bits(&expression.ty, bits)?,
        ExprKind::StringConstant(bytes) => Value::string(&expression.ty, bytes)?,
        ExprKind::ArrayConstant(elements) => {
            let mut values = Vec::with_capacity(elements.len());
            for element in elements {
                let Some(value) = constant(design, *element)? else {
                    return Ok(None);
                };
                values.push(value);
            }
            Value::array(&expression.ty, values)?
        }
        _ => return Ok(None),
    }))
}
