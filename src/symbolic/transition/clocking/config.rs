//! Trusted clock contracts. Certificates cannot constrain the scheduler.
use super::*;
use serde::Deserialize;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum ClockSpec {
    Signal(String),
    Config(ClockConfig),
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ClockConfig {
    pub signal: String,
    /// Clocks with the same group share a symbolic advance; otherwise it is private.
    #[serde(default)]
    pub advance_group: Option<String>,
    #[serde(default = "default_period")]
    pub period: u32,
    #[serde(default = "default_low")]
    pub low_ticks: u32,
    #[serde(default)]
    pub initial_phase: Option<u32>,
    /// Explicit environment justice: this clock advances infinitely often.
    /// It constrains infinite executions, not the local transition relation.
    #[serde(default)]
    pub progress: bool,
    /// Data held at this clock's edges. Unassigned data belongs to every clock.
    #[serde(default)]
    pub inputs: Vec<String>,
}

fn default_period() -> u32 {
    4
}
fn default_low() -> u32 {
    2
}

impl ClockSpec {
    pub fn name(&self) -> &str {
        match self {
            Self::Signal(s) => s,
            Self::Config(c) => &c.signal,
        }
    }

    pub(crate) fn resolve(&self) -> Result<ClockConfig> {
        let config = match self {
            Self::Signal(signal) => ClockConfig {
                signal: signal.clone(),
                advance_group: None,
                period: 4,
                low_ticks: 2,
                initial_phase: None,
                progress: false,
                inputs: Vec::new(),
            },
            Self::Config(config) => config.clone(),
        };
        if config.signal.trim().is_empty()
            || config
                .advance_group
                .as_ref()
                .is_some_and(|group| group.trim().is_empty())
            || config.period < 2
            || config.low_ticks == 0
            || config.low_ticks >= config.period
            || config.initial_phase.is_some_and(|p| p >= config.period)
        {
            return Err(unsupported(
                "invalid clock signal, advance_group, period, low_ticks, or initial_phase",
            ));
        }
        Ok(config)
    }
}

impl From<String> for ClockSpec {
    fn from(value: String) -> Self {
        Self::Signal(value)
    }
}
impl From<&str> for ClockSpec {
    fn from(value: &str) -> Self {
        Self::Signal(value.into())
    }
}
impl std::str::FromStr for ClockSpec {
    type Err = String;
    fn from_str(value: &str) -> std::result::Result<Self, String> {
        if value.starts_with('{') {
            serde_json::from_str(value).map_err(|e| e.to_string())
        } else if value.trim().is_empty() {
            Err("clock signal cannot be empty".into())
        } else {
            Ok(value.into())
        }
    }
}
