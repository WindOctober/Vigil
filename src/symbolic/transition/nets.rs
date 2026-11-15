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
        let (width, signed, _) = shape(&signal.ty)?;
        match mode {
            UndrivenNets::Ieee => {
                self.net_constants
                    .insert(signal.id, self.formula.logic_z(width, signed));
            }
            UndrivenNets::Symbolic => {
                self.inputs.insert(
                    signal.id,
                    Input {
                        signal: signal.id,
                        before: self.formula.logic_input(
                            &format!("net_{}_old", signal.id.0),
                            width,
                            signed,
                            false,
                        ),
                        sampled: self.formula.logic_input(
                            &format!("net_{}_sampled", signal.id.0),
                            width,
                            signed,
                            false,
                        ),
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
