//! Trusted environment domains, independent of the RTL's declared types.
use super::UndrivenNets;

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
pub enum InputDomain {
    /// External ports carry arbitrary known bits; internal values remain four-state.
    #[default]
    TwoState,
    /// External ports range over all values permitted by their declared types.
    FourState,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct TransitionOptions {
    pub input_domain: InputDomain,
    pub undriven_nets: UndrivenNets,
}

impl From<UndrivenNets> for TransitionOptions {
    fn from(undriven_nets: UndrivenNets) -> Self {
        Self {
            undriven_nets,
            ..Self::default()
        }
    }
}
