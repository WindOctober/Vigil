//! Initialization policy shared by direct checks and proof-search tasks.
use crate::symbolic::transition::{InitialOptions, Uninitialized};
use crate::vir::{Design, ExprId, SignalId};
use serde::Deserialize;

/// Trusted startup configuration, separate from agent-authored certificates.
#[derive(Clone, Debug, Default, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Initialization {
    #[default]
    Source,
    Reset {
        signal: String,
        active_level: u8,
    },
}

impl Initialization {
    pub fn resolve(&self, design: &Design) -> Result<InitialState, String> {
        match self {
            Self::Source => Ok(InitialState::Auto),
            Self::Reset {
                signal,
                active_level,
            } => {
                if *active_level > 1 {
                    return Err("reset active_level must be 0 or 1".into());
                }
                let mut matches = design.signals().iter().filter(|s| &s.name == signal);
                let found = matches
                    .next()
                    .ok_or_else(|| format!("reset signal not found: {signal}"))?;
                if matches.next().is_some() {
                    return Err(format!("reset signal must resolve uniquely: {signal}"));
                }
                Ok(InitialState::AfterReset {
                    signal: found.id,
                    active_level: *active_level == 1,
                })
            }
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InitialState {
    /// Use the source initialization and language-default storage policy.
    Auto,
    /// Symbolic unspecified storage; source initialization and source premises remain enforced.
    Symbolic,
    /// Language defaults for unspecified storage; retain source initialization and source premises.
    Declarations,
    /// Execute an asynchronous reset pulse and release before the proof boundary.
    AfterReset {
        signal: SignalId,
        active_level: bool,
    },
}

impl InitialState {
    pub(crate) fn options(self, assumptions: impl IntoIterator<Item = ExprId>) -> InitialOptions {
        let mut options = InitialOptions {
            uninitialized: if self == Self::Symbolic {
                Uninitialized::SymbolicBits
            } else {
                Uninitialized::LanguageDefault
            },
            assumptions: assumptions.into_iter().collect(),
            ..Default::default()
        };
        if let Self::AfterReset {
            signal,
            active_level,
        } = self
        {
            options.after_reset = Some(signal);
            options.reset_active_level = Some(active_level);
        }
        options
    }
}
