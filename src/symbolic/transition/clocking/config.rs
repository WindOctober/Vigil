//! Trusted clock contracts. Certificates cannot constrain the scheduler.
use super::*;
use serde::Deserialize;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum ClockSpec {
    Signal(String),
    Config(ClockConfig),
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ClockEdges {
    Posedge,
    #[default]
    BothEdges,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ClockInterval {
    pub reference: String,
    pub min_edges: u32,
    pub max_edges: u32,
    #[serde(default)]
    pub reference_edges: ClockEdges,
    #[serde(default)]
    pub child_edges: ClockEdges,
    #[serde(default)]
    pub initial_gap: Option<u32>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ClockConfig {
    pub signal: String,
    #[serde(default)]
    pub initial_phase: Option<u32>,
    /// Optional non-toggle phase at which owned data may change on advance.
    #[serde(default)]
    pub change_phase: Option<u32>,
    /// Explicit environment justice: this clock advances infinitely often.
    /// It constrains infinite executions, not the local transition relation.
    #[serde(default)]
    pub progress: bool,
    #[serde(default)]
    pub interval: Option<ClockInterval>,
    /// Data held at this clock's edges. Unassigned data belongs to every clock.
    #[serde(default)]
    pub inputs: Vec<String>,
    /// External flip-flop outputs: read before the edge, updated at commit.
    #[serde(default)]
    pub rate_inputs: Vec<String>,
    #[serde(default = "default_rate_edges")]
    pub rate_edges: ClockEdges,
}

fn default_rate_edges() -> ClockEdges {
    ClockEdges::Posedge
}

impl ClockInterval {
    pub fn gap_width(&self) -> u32 {
        u32::BITS - self.max_edges.leading_zeros()
    }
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
                interval: None,
                initial_phase: None,
                change_phase: None,
                progress: false,
                inputs: Vec::new(),
                rate_inputs: Vec::new(),
                rate_edges: default_rate_edges(),
            },
            Self::Config(config) => config.clone(),
        };
        if config.signal.trim().is_empty()
            || config.initial_phase.is_some_and(|p| p >= PHASE_PERIOD)
            || config
                .change_phase
                .is_some_and(|p| p != 0 && p != PHASE_LOW)
        {
            return Err(unsupported("invalid clock signal or phase"));
        }
        if let Some(iv) = &config.interval
            && (iv.reference.trim().is_empty()
                || iv.reference == config.signal
                || iv.min_edges == 0
                || iv.min_edges > iv.max_edges
                || iv.max_edges == u32::MAX
                || iv.initial_gap.is_some_and(|g| g > iv.max_edges))
        {
            return Err(unsupported(format!(
                "invalid interval for clock {}",
                config.signal
            )));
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
