//! Machine-readable benchmark compilation and target selection.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use serde::Deserialize;
use serde_json::Value;

use crate::ffi::CompileRequest;
use crate::symbolic::transition::{InputDomain, TransitionOptions, UndrivenNets};
use crate::vir::{Design, PropertyKind};

#[derive(Deserialize)]
struct Descriptor {
    #[serde(default)]
    input_domain: InputDomain,
    #[serde(default)]
    undriven_nets: UndrivenNets,
    schema_version: u32,
    case_id: String,
    top: String,
    configuration: Configuration,
    inputs: Inputs,
    frontend: Frontend,
    targets: Option<Targets>,
    target: Option<Value>,
    #[serde(default)]
    initialization: Initialization,
    clocks: Vec<crate::symbolic::transition::ClockSpec>,
    #[serde(default)]
    assumptions: Vec<Value>,
    #[serde(default)]
    build: Value,
    #[serde(flatten)]
    metadata: BTreeMap<String, Value>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Configuration {
    kind: String,
    #[serde(default)]
    parameters: BTreeMap<String, Value>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Inputs {
    files: Vec<PathBuf>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Frontend {
    defines: Vec<String>,
    include_dirs: Vec<PathBuf>,
    options: Vec<String>,
    profile: String,
}

/// Execution-only configuration. Paths are relative to the configuration file.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RunConfiguration {
    #[serde(default)]
    input_domain: InputDomain,
    #[serde(default)]
    undriven_nets: UndrivenNets,
    top: String,
    files: Vec<PathBuf>,
    targets: Targets,
    #[serde(default)]
    parameters: BTreeMap<String, Value>,
    #[serde(default)]
    defines: Vec<String>,
    #[serde(default)]
    include_dirs: Vec<PathBuf>,
    #[serde(default)]
    allow_hierarchical_const: bool,
    #[serde(default)]
    initialization: Initialization,
    clocks: Vec<crate::symbolic::transition::ClockSpec>,
    /// Optional catalog grouping, not a verification premise.
    suite: Option<String>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(untagged)]
pub enum Targets {
    All(String),
    Named(Vec<String>),
}

pub struct Case {
    pub input_domain: InputDomain,
    pub undriven_nets: UndrivenNets,
    pub id: String,
    pub request: CompileRequest,
    pub targets: Targets,
    pub initialization: Initialization,
    pub clocks: Vec<crate::symbolic::transition::ClockSpec>,
}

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
    pub fn resolve(&self, design: &Design) -> Result<crate::verification::InitialState, String> {
        use crate::verification::InitialState;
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

impl Case {
    pub fn transition_options(&self) -> TransitionOptions {
        TransitionOptions {
            input_domain: self.input_domain,
            undriven_nets: self.undriven_nets,
        }
    }
    pub fn read(path: &Path) -> Result<Self, String> {
        let path = path.canonicalize().map_err(|e| e.to_string())?;
        let value: Value =
            serde_json::from_str(&std::fs::read_to_string(&path).map_err(|e| e.to_string())?)
                .map_err(|e| format!("invalid case configuration: {e}"))?;
        let parent = path.parent().ok_or("case path has no parent")?;
        let local_paths = value.get("files").is_some();
        let descriptor: Descriptor = if local_paths {
            let config: RunConfiguration = serde_json::from_value(value)
                .map_err(|e| format!("invalid case configuration: {e}"))?;
            Descriptor {
                input_domain: config.input_domain,
                undriven_nets: config.undriven_nets,
                schema_version: 1,
                case_id: parent
                    .file_name()
                    .unwrap_or_default()
                    .to_string_lossy()
                    .into_owned(),
                top: config.top,
                configuration: Configuration {
                    kind: "source_files".into(),
                    parameters: config.parameters,
                },
                inputs: Inputs {
                    files: config.files,
                },
                frontend: Frontend {
                    defines: config.defines,
                    include_dirs: config.include_dirs,
                    options: if config.allow_hierarchical_const {
                        vec!["--allow-hierarchical-const".into()]
                    } else {
                        Vec::new()
                    },
                    profile: "plain".into(),
                },
                targets: Some(config.targets),
                target: None,
                initialization: config.initialization,
                clocks: config.clocks,
                assumptions: Vec::new(),
                build: Value::Null,
                metadata: config
                    .suite
                    .map(|s| ("suite".into(), Value::String(s)))
                    .into_iter()
                    .collect(),
            }
        } else {
            serde_json::from_value(value).map_err(|e| format!("invalid case configuration: {e}"))?
        };
        for key in descriptor.metadata.keys() {
            if !["semantic_key", "suite", "design", "notes", "baseline"].contains(&key.as_str()) {
                return Err(format!("unsupported case field: {key}"));
            }
        }
        if descriptor.schema_version != 1
            || descriptor.configuration.kind != "source_files"
            || descriptor.frontend.profile != "plain"
            || descriptor
                .frontend
                .options
                .iter()
                .any(|o| o != "--allow-hierarchical-const")
            || descriptor.inputs.files.is_empty()
            || descriptor.top.is_empty()
        {
            return Err("unsupported case compilation profile or input configuration".into());
        }
        // Source-assumption metadata must not silently stand in for enforced semantics.
        if !descriptor.assumptions.is_empty() {
            return Err("source assumption descriptors require a supported RTL assumption lowering; they are not executable constraints".into());
        }
        if descriptor
            .build
            .get("required_harness")
            .and_then(Value::as_array)
            .is_some_and(|v| !v.is_empty())
        {
            return Err("case still has unmet required_harness entries".into());
        }
        let root = if !local_paths
            && parent
                .parent()
                .is_some_and(|p| p.file_name().is_some_and(|n| n == "cases"))
        {
            parent
                .parent()
                .and_then(Path::parent)
                .ok_or("invalid benchmark layout")?
        } else {
            parent
        };
        let resolve = |p: &Path| -> Result<String, String> {
            root.join(p)
                .canonicalize()
                .map(|p| p.to_string_lossy().into_owned())
                .map_err(|e| format!("case input {}: {e}", p.display()))
        };
        let source_files = descriptor
            .inputs
            .files
            .iter()
            .map(|p| resolve(p))
            .collect::<Result<_, _>>()?;
        let include_dirs = descriptor
            .frontend
            .include_dirs
            .iter()
            .map(|p| resolve(p))
            .collect::<Result<_, _>>()?;
        let parameters = descriptor
            .configuration
            .parameters
            .into_iter()
            .map(|(name, value)| {
                if !name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_') || name.is_empty()
                {
                    return Err("invalid parameter name".into());
                }
                let value =
                    match value {
                        Value::String(v) => v,
                        Value::Number(v) => v.to_string(),
                        _ => return Err(
                            "parameter values must be numbers or SystemVerilog expression strings"
                                .into(),
                        ),
                    };
                Ok(format!("{name}={value}"))
            })
            .collect::<Result<_, String>>()?;
        let targets = descriptor
            .targets
            .or_else(|| {
                descriptor
                    .target
                    .as_ref()?
                    .get("label")?
                    .as_str()
                    .map(|s| Targets::Named(vec![s.into()]))
            })
            .ok_or("case requires targets: a nonempty list or all")?;
        targets.validate()?;
        if descriptor.clocks.is_empty()
            || descriptor.clocks.iter().any(|s| s.name().trim().is_empty())
            || descriptor
                .clocks
                .iter()
                .map(|s| s.name())
                .collect::<BTreeSet<_>>()
                .len()
                != descriptor.clocks.len()
        {
            return Err("clocks must be a nonempty list of distinct input names".into());
        }
        for clock in &descriptor.clocks {
            clock.resolve().map_err(|e| e.to_string())?;
        }
        Ok(Self {
            input_domain: descriptor.input_domain,
            undriven_nets: descriptor.undriven_nets,
            id: descriptor.case_id,
            request: CompileRequest {
                allow_hierarchical_const: descriptor
                    .frontend
                    .options
                    .iter()
                    .any(|o| o == "--allow-hierarchical-const"),
                source_files,
                include_dirs,
                parameters,
                defines: descriptor.frontend.defines,
                top_modules: vec![descriptor.top],
            },
            targets,
            initialization: descriptor.initialization,
            clocks: descriptor.clocks,
        })
    }
}

impl Targets {
    fn validate(&self) -> Result<(), String> {
        match self {
            Self::All(s) if s == "all" => Ok(()),
            Self::Named(names)
                if !names.is_empty()
                    && names.iter().all(|n| !n.is_empty())
                    && names.iter().collect::<BTreeSet<_>>().len() == names.len() =>
            {
                Ok(())
            }
            _ => Err("targets must be all or a nonempty list of distinct assertion names".into()),
        }
    }

    pub fn select(&self, design: &Design) -> Result<Vec<String>, String> {
        self.validate()?;
        let assertions: Vec<_> = design
            .properties()
            .iter()
            .filter(|p| p.kind == PropertyKind::Assert)
            .collect();
        let names = match self {
            Self::All(_) => assertions.iter().map(|p| p.name.clone()).collect(),
            Self::Named(names) => names.clone(),
        };
        if names.is_empty() {
            return Err("no assertions selected".into());
        }
        for name in &names {
            if assertions.iter().filter(|p| &p.name == name).count() != 1 {
                return Err(format!("assertion must resolve uniquely: {name}"));
            }
        }
        Ok(names)
    }
}
