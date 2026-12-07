//! Explicit interpretation of ordinary, completely undriven nets.
use super::*;

#[derive(
    Clone,
    Copy,
    Debug,
    Default,
    Eq,
    PartialEq,
    serde::Deserialize,
    serde::Serialize,
    clap::ValueEnum,
)]
#[serde(rename_all = "snake_case")]
pub enum UndrivenNets {
    #[default]
    Ieee,
    Symbolic,
}

#[derive(Clone, Debug, serde::Serialize)]
pub struct NetSemantics {
    pub mode: UndrivenNets,
    /// Scope-qualified nets exposed as independent, known-bit inputs each step.
    pub symbolic_signals: Vec<String>,
}

impl Builder<'_> {
    pub(super) fn undriven_net(&mut self, signal: &Signal, mode: UndrivenNets) -> Result<()> {
        if !matches!(
            signal.storage,
            SignalStorage::Net(NetKind::Wire | NetKind::Tri | NetKind::UWire)
        ) {
            return Err(unsupported(format!(
                "unsupported resolved/pull net {}",
                signal.name
            )));
        }
        let (width, signed, _) = storage_shape(&signal.ty)?;
        match mode {
            UndrivenNets::Ieee => {
                let z = if matches!(signal.ty, VirType::FixedArray { .. }) {
                    ArrayLayout::new(&signal.ty)?.default(&mut self.formula, true)
                } else {
                    self.formula.logic_z(width, signed)
                };
                self.net_constants.insert(
                    signal.id,
                    if signal.ty.is_unpacked_storage() {
                        arrays::cast_storage(&mut self.formula, z, &signal.ty)?
                    } else {
                        z
                    },
                );
            }
            UndrivenNets::Symbolic => {
                self.inputs.insert(
                    signal.id,
                    Input {
                        signal: signal.id,
                        before: storage_input(
                            &mut self.formula,
                            &format!("net_{}_old", signal.id.0),
                            &signal.ty,
                            false,
                        )?,
                        sampled: storage_input(
                            &mut self.formula,
                            &format!("net_{}_sampled", signal.id.0),
                            &signal.ty,
                            false,
                        )?,
                    },
                );
                self.net_semantics
                    .symbolic_signals
                    .push(crate::symbolic::state::qualified_name(
                        self.design,
                        signal.scope,
                        &signal.name,
                    ));
            }
        }
        Ok(())
    }
}
