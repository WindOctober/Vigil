//! Trusted environment domains, independent of the RTL's declared types.
use super::{ClockSpec, Design, Result, SignalId, UndrivenNets, VirType, unsupported};
use std::collections::BTreeSet;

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
pub enum ResetMode {
    /// Declared resets are inactive at every running boundary.
    #[default]
    Locked,
    /// Declared resets remain ordinary external inputs after startup.
    Dynamic,
}

#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
pub struct ResetConfig {
    pub signal: String,
    pub active_level: u8,
}

impl ResetConfig {
    pub(crate) fn validate(resets: &[Self], clocks: &[ClockSpec]) -> Result<()> {
        let mut names = BTreeSet::new();
        for r in resets {
            if r.signal.trim().is_empty() || r.active_level > 1 {
                return Err(unsupported(
                    "reset requires a nonempty signal and active_level 0 or 1",
                ));
            }
            if !names.insert(&r.signal) {
                return Err(unsupported(format!("duplicate reset signal: {}", r.signal)));
            }
            if clocks.iter().any(|c| {
                c.name() == r.signal
                    || matches!(c, ClockSpec::Config(c) if c.rate_inputs.contains(&r.signal))
            }) {
                return Err(unsupported(format!(
                    "reset {} cannot also be a clock or rate_input",
                    r.signal
                )));
            }
        }
        Ok(())
    }

    pub fn resolve(&self, design: &Design) -> Result<SignalId> {
        let mut ids = design
            .top_input_signals()
            .filter(|&id| design.signal(id).name == self.signal);
        if let Some(id) = ids.next()
            && ids.next().is_none()
            && matches!(&design.signal(id).ty, VirType::Integral { width, .. } if width.get() == 1)
        {
            Ok(id)
        } else {
            Err(unsupported(format!(
                "reset {} must resolve uniquely to a scalar top-level input",
                self.signal
            )))
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct TransitionOptions {
    pub input_domain: InputDomain,
    pub undriven_nets: UndrivenNets,
    pub reset_mode: ResetMode,
    pub resets: Vec<ResetConfig>,
}

impl From<UndrivenNets> for TransitionOptions {
    fn from(undriven_nets: UndrivenNets) -> Self {
        Self {
            undriven_nets,
            ..Self::default()
        }
    }
}
