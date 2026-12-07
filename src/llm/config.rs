use std::path::PathBuf;
use std::time::Duration;

use super::{Error, ErrorKind, Result};

/// Process settings only. Codex owns configuration and authentication discovery.
#[derive(Clone, Debug)]
pub struct Config {
    pub(crate) executable: PathBuf,
    pub(crate) model: Option<String>,
    pub(crate) fallback_model: Option<String>,
    pub(crate) profile: Option<String>,
    pub(crate) config_overrides: Vec<String>,
    pub(crate) effort: String,
    pub(crate) timeout: Duration,
    pub(crate) max_request_bytes: usize,
    pub(crate) max_response_bytes: usize,
}

impl Default for Config {
    fn default() -> Self {
        Self {
            executable: "codex".into(),
            model: Some("gpt-6.2-sol".into()),
            fallback_model: Some("gpt-6.1-sol".into()),
            profile: None,
            config_overrides: Vec::new(),
            effort: "medium".into(),
            timeout: Duration::from_secs(900),
            max_request_bytes: 1024 * 1024,
            max_response_bytes: 4 * 1024 * 1024,
        }
    }
}

impl Config {
    pub fn with_executable(mut self, executable: impl Into<PathBuf>) -> Result<Self> {
        let executable = executable.into();
        if executable.as_os_str().is_empty() {
            return Err(Error::new(
                ErrorKind::Configuration,
                "empty Codex executable",
            ));
        }
        // Resolve relative paths before moving the subprocess to its private directory.
        self.executable = if executable.is_relative() && executable.components().count() > 1 {
            std::env::current_dir()
                .map_err(|_| {
                    Error::new(ErrorKind::Configuration, "cannot resolve Codex executable")
                })?
                .join(executable)
        } else {
            executable
        };
        Ok(self)
    }

    pub fn with_model(mut self, model: String) -> Result<Self> {
        validate_name(&model)?;
        if model != "gpt-6.2-sol" {
            self.fallback_model = None;
        }
        self.model = Some(model);
        Ok(self)
    }

    pub fn with_fallback_model(mut self, model: Option<String>) -> Result<Self> {
        if let Some(m) = &model {
            validate_name(m)?;
        }
        self.fallback_model = model;
        Ok(self)
    }

    pub fn with_profile(mut self, profile: String) -> Result<Self> {
        validate_name(&profile)?;
        self.profile = Some(profile);
        Ok(self)
    }

    pub fn with_config_override(mut self, entry: String) -> Result<Self> {
        if entry.trim().is_empty()
            || entry.len() > 4096
            || entry.chars().any(|c| c == '\0' || c == '\n' || c == '\r')
        {
            return Err(Error::new(
                ErrorKind::Configuration,
                "invalid Codex config override",
            ));
        }
        self.config_overrides.push(entry);
        Ok(self)
    }

    pub fn with_effort(mut self, effort: String) -> Result<Self> {
        if !matches!(effort.as_str(), "low" | "medium" | "high" | "xhigh") {
            return Err(Error::new(
                ErrorKind::Configuration,
                "invalid Codex reasoning effort",
            ));
        }
        self.effort = effort;
        Ok(self)
    }

    pub fn with_limits(
        mut self,
        timeout: Duration,
        request_bytes: usize,
        response_bytes: usize,
    ) -> Result<Self> {
        if timeout.is_zero() || request_bytes == 0 || response_bytes == 0 {
            return Err(Error::new(
                ErrorKind::Configuration,
                "invalid LLM resource limits",
            ));
        }
        self.timeout = timeout;
        self.max_request_bytes = request_bytes;
        self.max_response_bytes = response_bytes;
        Ok(self)
    }

    pub fn from_env() -> Result<Self> {
        fn get(name: &str) -> Result<Option<String>> {
            match std::env::var(name) {
                Ok(value) => Ok(Some(value)),
                Err(std::env::VarError::NotPresent) => Ok(None),
                Err(_) => Err(Error::new(
                    ErrorKind::Configuration,
                    format!("invalid {name}"),
                )),
            }
        }
        fn number(name: &str, default: u64) -> Result<u64> {
            get(name)?
                .map(|value| {
                    value.parse().map_err(|_| {
                        Error::new(ErrorKind::Configuration, format!("invalid {name}"))
                    })
                })
                .unwrap_or(Ok(default))
        }
        let mut config = Self::default();
        if let Some(executable) = std::env::var_os("VIGIL_CODEX_BIN") {
            config = config.with_executable(executable)?;
        }
        if let Some(model) = get("VIGIL_CODEX_MODEL")? {
            config = config.with_model(model)?;
        }
        if let Some(fallback) = get("VIGIL_CODEX_FALLBACK_MODEL")? {
            config = config.with_fallback_model((!fallback.is_empty()).then_some(fallback))?;
        }
        if let Some(profile) = get("VIGIL_CODEX_PROFILE")? {
            config = config.with_profile(profile)?;
        }
        if let Some(overrides) = get("VIGIL_CODEX_CONFIG")? {
            for entry in overrides.lines().map(str::trim).filter(|s| !s.is_empty()) {
                config = config.with_config_override(entry.to_owned())?;
            }
        }
        if let Some(effort) = get("VIGIL_CODEX_EFFORT")? {
            config = config.with_effort(effort)?;
        }
        let limit = |name: &str, default| -> Result<usize> {
            number(name, default)?
                .try_into()
                .map_err(|_| Error::new(ErrorKind::Configuration, format!("invalid {name}")))
        };
        let timeout = Duration::from_millis(number(
            "VIGIL_LLM_TIMEOUT_MS",
            config.timeout.as_millis() as u64,
        )?);
        let request_bytes = limit(
            "VIGIL_LLM_MAX_REQUEST_BYTES",
            config.max_request_bytes as u64,
        )?;
        let response_bytes = limit(
            "VIGIL_LLM_MAX_RESPONSE_BYTES",
            config.max_response_bytes as u64,
        )?;
        config.with_limits(timeout, request_bytes, response_bytes)
    }
}

fn validate_name(value: &str) -> Result<()> {
    if value.trim().is_empty() || value.len() > 256 || value.chars().any(char::is_control) {
        return Err(Error::new(
            ErrorKind::Configuration,
            "invalid Codex model or profile",
        ));
    }
    Ok(())
}
