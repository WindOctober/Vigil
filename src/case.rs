//! Machine-readable benchmark compilation and target selection.
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use serde::Deserialize;

use crate::ffi::CompileRequest;
use crate::initialization::Initialization;
use crate::symbolic::transition::{
    ClockConfig, ClockSpec, InputDomain, ResetConfig, ResetMode, TransitionOptions, UndrivenNets,
};
use crate::vir::{Design, PropertyId, PropertyKind, ScopeId};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    version: u32,
    #[serde(rename = "suite")]
    _suite: Option<String>,
    #[serde(default)]
    unsupported_requirements: Vec<String>,
    #[serde(default)]
    reset_mode: ResetMode,
    #[serde(default, rename = "reset")]
    resets: Vec<ResetConfig>,
    design: DesignConfig,
    verify: Verify,
    #[serde(rename = "clock")]
    clocks: Vec<ClockConfig>,
    #[serde(default)]
    initialization: Initialization,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct DesignConfig {
    top: String,
    files: Vec<PathBuf>,
    #[serde(default)]
    include_dirs: Vec<PathBuf>,
    #[serde(default)]
    defines: Vec<String>,
    #[serde(default)]
    parameters: BTreeMap<String, ParameterValue>,
    #[serde(default)]
    allow_hierarchical_const: bool,
    #[serde(default)]
    input_domain: InputDomain,
    #[serde(default)]
    undriven_nets: UndrivenNets,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum ParameterValue {
    Int(i64),
    Str(String),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Verify {
    targets: Targets,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(untagged)]
pub enum Targets {
    All(String),
    Named(Vec<String>),
}

pub struct Case {
    pub reset_mode: ResetMode,
    pub resets: Vec<ResetConfig>,
    pub input_domain: InputDomain,
    pub undriven_nets: UndrivenNets,
    pub id: String,
    pub request: CompileRequest,
    pub targets: Targets,
    pub initialization: Initialization,
    pub clocks: Vec<ClockSpec>,
}

impl Case {
    /// Prepare one fixed verification task from this configuration.
    pub fn task(&self, target: String) -> Result<crate::verification::task::Task, String> {
        crate::verification::task::Task::from_configuration(
            self.request.clone(),
            target,
            self.clocks.clone(),
            self.transition_options(),
            &self.initialization,
        )
    }

    pub fn transition_options(&self) -> TransitionOptions {
        TransitionOptions {
            reset_mode: self.reset_mode,
            resets: self.resets.clone(),
            input_domain: self.input_domain,
            undriven_nets: self.undriven_nets,
        }
    }

    pub fn read(path: &Path) -> Result<Self, String> {
        if path.extension().and_then(|e| e.to_str()) != Some("toml") {
            return Err("case configuration must use the TOML format (e.g. vigil.toml); JSON case files are no longer supported".into());
        }
        let manifest: Manifest = toml::from_str(
            &std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?,
        )
        .map_err(|e| format!("invalid case configuration: {e}"))?;
        if manifest.version != 1 {
            return Err(format!(
                "unsupported vigil.toml version: {}",
                manifest.version
            ));
        }
        if !manifest.unsupported_requirements.is_empty() {
            return Err(format!(
                "case requires upstream setup not yet supported: {}",
                manifest.unsupported_requirements.join("; ")
            ));
        }
        let design = manifest.design;
        if design.top.trim().is_empty() || design.files.is_empty() {
            return Err("design requires a nonempty top and source file list".into());
        }
        let targets = manifest.verify.targets;
        targets.validate()?;
        let clocks: Vec<_> = manifest.clocks.into_iter().map(ClockSpec::Config).collect();
        let mut names = BTreeSet::new();
        if clocks.is_empty() || !clocks.iter().all(|c| names.insert(c.name())) {
            return Err("clock must be a nonempty list of distinct clock tables".into());
        }
        for clock in &clocks {
            clock.resolve().map_err(|e| e.to_string())?;
        }
        let mut resets = manifest.resets;
        manifest.initialization.include_startup_reset(&mut resets)?;
        ResetConfig::validate(&resets, &clocks).map_err(|e| e.to_string())?;
        let absolute = std::path::absolute(path).map_err(|e| e.to_string())?;
        let parent = absolute
            .parent()
            .ok_or("case path has no parent")?
            .canonicalize()
            .map_err(|e| e.to_string())?;
        let stem = path.file_stem().ok_or("case path has no stem")?;
        let id = if stem == "vigil" {
            parent
                .file_name()
                .ok_or("case directory has no name")?
                .to_string_lossy()
                .into_owned()
        } else {
            let s = stem.to_string_lossy();
            s.strip_suffix(".vigil").unwrap_or(&s).to_owned()
        };
        let paths = |files: Vec<PathBuf>| {
            files
                .into_iter()
                .map(|p| {
                    if p.is_absolute() || p.as_os_str().is_empty() {
                        return Err(format!(
                            "expected a relative case input path: {}",
                            p.display()
                        ));
                    }
                    parent
                        .join(&p)
                        .canonicalize()
                        .map(|p| p.to_string_lossy().into_owned())
                        .map_err(|e| format!("case input {}: {e}", p.display()))
                })
                .collect::<Result<Vec<_>, String>>()
        };
        let parameters = design
            .parameters
            .into_iter()
            .map(|(name, value)| {
                if name.is_empty() || !name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
                {
                    return Err("invalid parameter name");
                }
                let value = match value {
                    ParameterValue::Int(i) => i.to_string(),
                    ParameterValue::Str(s) => s,
                };
                Ok(format!("{name}={value}"))
            })
            .collect::<Result<_, _>>()?;
        Ok(Self {
            id,
            reset_mode: manifest.reset_mode,
            resets,
            input_domain: design.input_domain,
            undriven_nets: design.undriven_nets,
            request: CompileRequest {
                top_modules: vec![design.top],
                source_files: paths(design.files)?,
                include_dirs: paths(design.include_dirs)?,
                defines: design.defines,
                parameters,
                allow_hierarchical_const: design.allow_hierarchical_const,
            },
            targets,
            initialization: manifest.initialization,
            clocks,
        })
    }
}

pub(crate) fn valid_target_path(spec: &str) -> bool {
    spec.split('.').all(|part| {
        let mut bytes = part.bytes();
        bytes
            .next()
            .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
            && bytes.all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'$'))
    })
}

/// Instance-qualified labels may live in a generate block, but must be unique.
pub fn resolve_assert_target(design: &Design, spec: &str) -> Result<PropertyId, String> {
    resolve_scoped_assert_target(design, spec, None)
}

pub(crate) fn resolve_scoped_assert_target(
    design: &Design,
    spec: &str,
    instance: Option<ScopeId>,
) -> Result<PropertyId, String> {
    let qualified = spec.contains('.');
    let label = spec.rsplit('.').next().unwrap();
    if qualified && !valid_target_path(spec) {
        return Err(format!("invalid hierarchical assertion identifier: {spec}"));
    }
    let mut matches = design.properties().iter().filter(|p| {
        if p.kind != PropertyKind::Assert || p.name != label {
            return false;
        }
        let owner = design.instance_scope(p.scope);
        instance.is_none_or(|scope| owner == Some(scope))
            && (!qualified
                || [Some(p.scope), owner]
                    .into_iter()
                    .flatten()
                    .any(|s| crate::symbolic::qualified_name(design, s, label) == spec))
    });
    match (matches.next(), matches.next()) {
        (Some(p), None) => Ok(p.id),
        _ => Err(format!("expected exactly one RTL assertion: {spec}")),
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
            .filter(|p| p.kind == PropertyKind::Assert && !p.auxiliary)
            .collect();
        let names = match self {
            Self::All(_) => {
                let mut counts = BTreeMap::<&str, usize>::new();
                for p in &assertions {
                    *counts.entry(p.name.as_str()).or_default() += 1;
                }
                assertions
                    .iter()
                    .map(|p| {
                        if counts[p.name.as_str()] == 1 {
                            p.name.clone()
                        } else {
                            crate::symbolic::qualified_name(design, p.scope, &p.name)
                        }
                    })
                    .collect()
            }
            Self::Named(names) => names.clone(),
        };
        if names.is_empty() {
            return Err("no assertions selected".into());
        }
        let mut seen = BTreeSet::new();
        for name in &names {
            let id = resolve_assert_target(design, name)?;
            if design.property(id).auxiliary {
                return Err(format!(
                    "auxiliary lemma cannot be selected as an RTL target: {name}"
                ));
            }
            if !seen.insert(id) {
                return Err(format!("duplicate assertion target: {name}"));
            }
        }
        Ok(names)
    }
}
