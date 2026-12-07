//! Compose replayed RTL theorems on one infinite sampling word. A manifest
//! selects evidence, never a different design, environment, or AP dictionary.
use crate::{
    case::{Case, resolve_assert_target},
    frontend::{LoweredDesign, Lowering, ParsedRtl},
    logic::{
        cancellation::CancellationEvent,
        ltl::{Binary, Ltl},
        reduction,
        source::SourceContract,
        spot::TemporalChecker,
    },
    solver::{Portfolio, Status},
    symbolic::{formula::BoolTerm, transition::TransitionSystem},
    verification::{liveness::Report, task::Task},
    vir::Design,
    workspace::read_candidate,
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    path::{Path, PathBuf},
    sync::Arc,
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    #[serde(default)]
    lemmas_file: Option<PathBuf>,
    lemmas: Vec<LeafSnapshot<Option<PathBuf>>>,
    goal: Option<GoalSnapshot<Option<PathBuf>>>,
}

// The same manifest shape at three boundaries: optional paths, snapshotted
// optional bytes (search), and mandatory owned bytes (trusted replay).
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LeafSnapshot<T = String> {
    pub target: String,
    #[serde(default)]
    pub using: Vec<String>,
    pub reduction: T,
    pub proof: T,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GoalSnapshot<T = String> {
    #[serde(default)]
    pub using: Vec<String>,
    pub reduction: T,
    pub proof: T,
}

pub struct BundleSnapshot<T = String> {
    pub lemmas_source: Option<(String, String)>,
    pub lemmas: Vec<LeafSnapshot<T>>,
    pub goal: Option<GoalSnapshot<T>>,
}

impl<T> BundleSnapshot<T> {
    fn map_files<U>(
        self,
        mut f: impl FnMut(T) -> Result<U, String>,
    ) -> Result<BundleSnapshot<U>, String> {
        Ok(BundleSnapshot {
            lemmas_source: self.lemmas_source,
            lemmas: self
                .lemmas
                .into_iter()
                .map(|l| {
                    Ok(LeafSnapshot {
                        target: l.target,
                        using: l.using,
                        reduction: f(l.reduction)?,
                        proof: f(l.proof)?,
                    })
                })
                .collect::<Result<_, String>>()?,
            goal: self
                .goal
                .map(|g| -> Result<_, String> {
                    Ok(GoalSnapshot {
                        using: g.using,
                        reduction: f(g.reduction)?,
                        proof: f(g.proof)?,
                    })
                })
                .transpose()?,
        })
    }
}

type PartialBundle = BundleSnapshot<Option<Arc<str>>>;

fn names<T>(
    goal: &str,
    leaves: &[LeafSnapshot<T>],
    goal_proof: Option<&GoalSnapshot<T>>,
) -> Result<Vec<String>, String> {
    if leaves.is_empty() {
        return Err("composition requires at least one independently proved lemma".into());
    }
    let mut earlier = HashSet::new();
    let dependencies = |target: &str, using: &[String], earlier: &HashSet<&str>| {
        let mut seen = HashSet::new();
        for dep in using {
            if !seen.insert(dep) {
                return Err(format!(
                    "{target}: duplicate temporal lemma dependency: {dep}"
                ));
            }
            if !earlier.contains(dep.as_str()) {
                return Err(format!(
                    "{target}: temporal dependency must be an earlier proved lemma: {dep}"
                ));
            }
        }
        Ok(())
    };
    for leaf in leaves {
        dependencies(&leaf.target, &leaf.using, &earlier)?;
        if leaf.target == goal || !earlier.insert(&leaf.target) {
            return Err(format!("self or duplicate temporal lemma: {}", leaf.target));
        }
    }
    if let Some(g) = goal_proof {
        dependencies(goal, &g.using, &earlier)?;
    }
    Ok(std::iter::once(goal.to_owned())
        .chain(leaves.iter().map(|l| l.target.clone()))
        .collect())
}

fn load(goal: &str, text: &str, dir: &Path, confined: bool) -> Result<PartialBundle, String> {
    let manifest: Manifest =
        serde_json::from_str(text).map_err(|e| format!("invalid composition: {e}"))?;
    names(goal, &manifest.lemmas, manifest.goal.as_ref())?;
    let mut files = HashMap::<PathBuf, Arc<str>>::new();
    let mut read = |path: PathBuf| -> Result<Arc<str>, String> {
        // Treat ./x and x as a single input, without ever collapsing `..`.
        let path: PathBuf = path
            .components()
            .filter(|c| *c != std::path::Component::CurDir)
            .collect();
        if let Some(text) = files.get(&path) {
            return Ok(text.clone());
        }
        let bytes = if confined {
            crate::workspace::read_confined(dir, &path)
        } else {
            read_candidate(&dir.join(&path))
        }
        .map_err(|e| format!("{}: {e}", path.display()))?;
        let bytes = Arc::<str>::from(bytes);
        files.insert(path, bytes.clone());
        Ok(bytes)
    };
    let lemmas_source = manifest
        .lemmas_file
        .map(|p| {
            let label = dir.join(&p).display().to_string();
            read(p).map(|s| (s.to_string(), label))
        })
        .transpose()?;
    BundleSnapshot {
        lemmas_source,
        lemmas: manifest.lemmas,
        goal: manifest.goal,
    }
    .map_files(|path| path.map(&mut read).transpose())
}

fn complete(partial: PartialBundle) -> Result<BundleSnapshot, String> {
    partial.map_files(|s| {
        s.map(|s| s.to_string())
            .ok_or_else(|| "complete composition needs a reduction and proof for each entry".into())
    })
}

impl BundleSnapshot {
    pub(crate) fn archive(&self, dir: &Path) -> std::io::Result<()> {
        std::fs::create_dir(dir)?;
        let write = |stem: &str, using: &[String], reduction: &str, proof: &str| {
            let red = format!("{stem}.json");
            let sva = format!("{stem}.sva");
            std::fs::write(dir.join(&red), reduction)?;
            std::fs::write(dir.join(&sva), proof)?;
            Ok::<_, std::io::Error>(json!({"using":using,"reduction":red,"proof":sva}))
        };
        let mut leaves = Vec::new();
        for (i, l) in self.lemmas.iter().enumerate() {
            let mut entry = write(&format!("leaf-{i}"), &l.using, &l.reduction, &l.proof)?;
            entry["target"] = json!(l.target);
            leaves.push(entry);
        }
        let mut manifest = json!({"lemmas":leaves});
        if let Some((text, _)) = &self.lemmas_source {
            std::fs::write(dir.join("lemmas.sva"), text)?;
            manifest["lemmas_file"] = "lemmas.sva".into();
        }
        if let Some(g) = &self.goal {
            manifest["goal"] = write("goal", &g.using, &g.reduction, &g.proof)?;
        }
        std::fs::write(dir.join("bundle.json"), manifest.to_string())
    }
}

#[derive(Default)]
pub struct CompositionCache(HashSet<[u8; 32]>);

fn source(design: &Design, name: &str, premises: &[String]) -> Result<SourceContract, String> {
    let target = resolve_assert_target(design, name)?;
    let premise_ids = premises
        .iter()
        .map(|p| resolve_assert_target(design, p))
        .collect::<Result<Vec<_>, _>>()?;
    SourceContract::read_with_premises(design, target, &premise_ids)
}

/// Local names (including `ap0` and `cancel0_since`) do not identify events
/// across contracts. Only identical Boolean RTL terms in the *same frame*
/// denote the same letter. Equal accumulators also need the same reset/sample
/// recurrence: all start false and clear on the common target clock.
#[derive(Hash, PartialEq, Eq)]
enum Observation {
    Current(BoolTerm),
    SinceSample(BoolTerm),
}

fn word(
    design: &Design,
    source: &SourceContract,
    system: &mut TransitionSystem,
    alphabet: &mut HashMap<Observation, Ltl>,
) -> Result<BTreeMap<String, Ltl>, String> {
    let mut intern = |value| {
        let n = alphabet.len();
        alphabet
            .entry(value)
            .or_insert_with(|| Ltl::Atom(format!("obs{n}")))
            .clone()
    };
    let local_types: BTreeMap<_, _> = source
        .rigid_locals
        .iter()
        .map(|&id| (id, design.variable(id).ty.clone()))
        .collect();
    let mut names: BTreeMap<_, _> = source
        .sampled_atoms(
            &mut system.formula,
            &system.pre_expressions,
            &system.assertion_starts,
            &system.rigid_locals,
            &local_types,
        )?
        .into_iter()
        .map(|(name, v)| (name, intern(Observation::Current(v))))
        .collect();
    for c in &source.cancellations {
        let event = CancellationEvent::at_step(system, c.condition);
        let disabled = intern(Observation::Current(event.disabled));
        names.insert(c.disabled.clone(), disabled.clone());
        if let Some(name) = &c.interrupted {
            // The sampler's interval includes the current disable level. An
            // unconstrained pair would admit a reset that disabled a new
            // attempt yet failed to cancel an older one at the same sample.
            names.insert(
                name.clone(),
                Ltl::binary(
                    Binary::Or,
                    disabled,
                    intern(Observation::SinceSample(event.occurred)),
                ),
            );
        }
    }
    Ok(names)
}

pub fn replay(
    case: &Case,
    goal: &str,
    path: &Path,
    checker: &dyn TemporalChecker,
    solver: &Portfolio,
) -> Result<Value, String> {
    let dir = path.parent().ok_or("missing manifest directory")?;
    let snapshot = complete(load(goal, &read_candidate(path)?, dir, false)?)?;
    replay_snapshot(case, goal, &snapshot, checker, solver)
}

/// No search state crosses this boundary. In particular even a caller-supplied
/// cached portfolio cannot answer any of the RTL obligations during replay.
pub fn replay_snapshot(
    case: &Case,
    goal: &str,
    bundle: &BundleSnapshot,
    checker: &dyn TemporalChecker,
    solver: &Portfolio,
) -> Result<Value, String> {
    replay_snapshot_with_solver(case, goal, bundle, checker, &solver.uncached())
}

// Freshly lower the owned snapshot; the only reusable evidence is in `solver`.
fn replay_snapshot_with_solver(
    case: &Case,
    goal: &str,
    bundle: &BundleSnapshot,
    checker: &dyn TemporalChecker,
    solver: &Portfolio,
) -> Result<Value, String> {
    let plan = Plan::new(case, goal, bundle)?;
    let mut report = json!({"component":"temporal_composition","target":goal,"property_proved":false,"property_refuted":false,"lemmas":[]});
    for entry in bundle.entries(goal, |s| Some(s.as_str())) {
        let src = source(&plan.rtl.design, entry.target, entry.using)?;
        let rtl = plan
            .check(&entry, &src, checker, solver, None)
            .map_err(|(_, e)| format!("{}: {e}", entry.target))?;
        let ok = rtl.property_proved && !rtl.property_refuted;
        let evidence = json!({"target":entry.target,"using":entry.using,"rtl":rtl});
        if entry.target == goal {
            report["goal"] = evidence;
            report["property_proved"] = ok.into();
            return Ok(report);
        }
        report["lemmas"].as_array_mut().unwrap().push(evidence);
        if !ok {
            return Ok(report);
        }
    }
    plan.consequence(checker, &mut report)?;
    Ok(report)
}

struct Entry<'a> {
    target: &'a str,
    using: &'a [String],
    reduction: Option<&'a str>,
    proof: Option<&'a str>,
}

impl<T> BundleSnapshot<T> {
    fn entries<'a>(
        &'a self,
        goal: &'a str,
        bytes: impl Fn(&T) -> Option<&str> + Copy + 'a,
    ) -> impl Iterator<Item = Entry<'a>> {
        self.lemmas
            .iter()
            .map(move |l| Entry {
                target: &l.target,
                using: &l.using,
                reduction: bytes(&l.reduction),
                proof: bytes(&l.proof),
            })
            .chain(self.goal.iter().map(move |g| Entry {
                target: goal,
                using: &g.using,
                reduction: bytes(&g.reduction),
                proof: bytes(&g.proof),
            }))
    }
}

struct Plan<'a> {
    case: &'a Case,
    names: Vec<String>,
    lemmas_source: &'a Option<(String, String)>,
    rtl: LoweredDesign,
    fixed: Design,
    parsed: Arc<ParsedRtl>,
    // Plain goal followed by unconditional leaf statements, all on the same clock.
    sources: Vec<SourceContract>,
}

impl<'a> Plan<'a> {
    fn new<T>(case: &'a Case, goal: &str, bundle: &'a BundleSnapshot<T>) -> Result<Self, String> {
        let names = names(goal, &bundle.lemmas, bundle.goal.as_ref())?;
        let mut lowering = Lowering::for_targets(&names);
        if let Some((text, path)) = &bundle.lemmas_source {
            lowering = lowering.with_lemmas(text, path);
        }
        let parsed = Arc::new(ParsedRtl::new(&case.request).map_err(|e| e.to_string())?);
        let (rtl, fixed) = lowering
            .design_with_rtl_snapshot(&parsed)
            .map_err(|e| e.to_string())?;
        let design = &rtl.design;
        let sources = names
            .iter()
            .map(|n| source(design, n, &[]))
            .collect::<Result<Vec<_>, _>>()?;
        let clock = crate::environment::clock(design, sources[0].timing)?;
        let mut distinct = HashSet::new();
        for (name, src) in names.iter().zip(&sources) {
            if !distinct.insert(src.target) {
                return Err(format!("self or duplicate temporal lemma: {name}"));
            }
            if crate::environment::clock(design, src.timing)? != clock {
                return Err(format!("{name} uses a different sampling clock"));
            }
        }
        Ok(Self {
            case,
            names,
            lemmas_source: &bundle.lemmas_source,
            rtl,
            fixed,
            parsed,
            sources,
        })
    }

    fn check(
        &self,
        entry: &Entry,
        src: &SourceContract,
        checker: &dyn TemporalChecker,
        solver: &Portfolio,
        smt_dir: Option<&Path>,
    ) -> Result<Report, (bool, String)> {
        let proposal = serde_json::from_str(
            entry
                .reduction
                .ok_or_else(|| (true, "missing reduction".into()))?,
        )
        .map_err(|e| (true, format!("invalid reduction: {e}")))?;
        let checked = reduction::check(&src.contract, &proposal, checker)
            .map_err(|e| (false, format!("reduction: {e}")))?;
        let task = Task::composition_leaf(
            self.case,
            &self.parsed,
            &self.names,
            self.lemmas_source.clone(),
            entry.target,
            &self.fixed,
        )
        .map_err(|e| (false, e))?;
        task.check_liveness_candidate(
            entry.proof.ok_or_else(|| (true, "missing proof".into()))?,
            &checked,
            entry.using,
            solver,
            smt_dir,
            smt_dir.is_some(),
        )
        .map_err(|e| {
            let is_frontend = matches!(e, crate::verification::task::LivenessError::Frontend(_));
            (is_frontend, e.into_string())
        })
    }

    fn snapshot_file(&self) -> Option<(u32, &str)> {
        let (text, _) = self.lemmas_source.as_ref()?;
        let span = self
            .rtl
            .design
            .properties()
            .iter()
            .find(|p| p.auxiliary)?
            .source?;
        Some((span.file, text))
    }

    fn leaf_digest(
        &self,
        entry: &Entry,
        src: &SourceContract,
        bindings: &Value,
    ) -> Result<[u8; 32], String> {
        // Include the declaration and its scope in addition to lowered semantics,
        // but never file offsets, arena IDs or unrelated declarations.
        let design = &self.rtl.design;
        let mut declarations = Vec::new();
        for name in std::iter::once(entry.target).chain(entry.using.iter().map(String::as_str)) {
            let p = design.property(resolve_assert_target(design, name)?);
            if p.auxiliary {
                let (text, _) = self
                    .lemmas_source
                    .as_ref()
                    .ok_or("missing auxiliary lemma source")?;
                let span = p.source.ok_or("missing lemma declaration span")?;
                let body = text
                    .get(span.start as usize..span.end as usize)
                    .ok_or("invalid lemma declaration span")?;
                declarations.push((crate::symbolic::qualified_name(design, p.scope, name), body));
            }
        }
        let clocks: Vec<_> = src
            .contract
            .clock_assumptions
            .iter()
            .map(|c| (&c.clock, c.assumptions.to_string()))
            .collect();
        let tuple = (
            entry.target,
            entry.using,
            src.contract.target.to_string(),
            src.contract.assumptions.to_string(),
            clocks,
            bindings,
            declarations,
            entry.reduction,
            entry.proof,
        );
        Ok(crate::solver::digest(
            &serde_json::to_vec(&tuple).map_err(|e| e.to_string())?,
        ))
    }

    fn consequence(&self, checker: &dyn TemporalChecker, report: &mut Value) -> Result<(), String> {
        let sources = &self.sources;
        let design = &self.rtl.design;
        if sources[1..].iter().any(|s| !s.rigid_locals.is_empty()) {
            return Err(
                "temporal lemma premises with property local variables are unsupported".into(),
            );
        }
        let requested: BTreeSet<_> = sources
            .iter()
            .flat_map(|s| {
                s.atoms
                    .values()
                    .copied()
                    .chain(s.local_guards.values().map(|&(_, rhs)| rhs))
                    .chain(s.cancellations.iter().map(|c| c.condition))
            })
            .collect();
        let mut system = TransitionSystem::with_cancellations(
            design,
            &requested.into_iter().collect::<Vec<_>>(),
            self.case.transition_options(),
            sources.iter().flat_map(|s| {
                s.cancellations
                    .iter()
                    .filter(|c| c.interrupted.is_some())
                    .map(|c| c.condition)
            }),
            std::iter::empty(),
            &sources[0].rigid_locals,
            &self.case.clocks,
        )
        .map_err(|e| e.to_string())?;
        let mut alphabet = HashMap::new();
        let words = sources
            .iter()
            .map(|s| word(design, s, &mut system, &mut alphabet))
            .collect::<Result<Vec<_>, _>>()?;
        let target = sources[0].contract.target.substitute(&words[0]);
        let bad = sources
            .iter()
            .zip(&words)
            .skip(1)
            .fold(target.negated(), |bad, (s, names)| {
                Ltl::binary(Binary::And, bad, s.contract.target.substitute(names))
            });
        report["counterword_query"] = json!(bad.to_string());
        // Try the pure logical consequence first. Many environments are large but
        // irrelevant. Only a counterword needs a second check under the fixed E.
        let mut result = checker.check_sat(&bad)?;
        report["unconditional_query"] = json!(format!("{result:?}"));
        if result == Status::Sat && !sources[0].contract.clock_assumptions.is_empty() {
            return Err("single-word consequence cannot apply cross-clock temporal premises; supply a goal reduction and RTL proof".into());
        }
        if result == Status::Sat && sources[0].contract.assumptions != Ltl::Constant(true) {
            let env = sources[0].contract.assumptions.substitute(&words[0]);
            result = checker.check_sat(&Ltl::binary(Binary::And, env, bad))?;
        }
        report["consequence"] = json!(format!("{result:?}"));
        report["property_proved"] = (result == Status::Unsat).into();
        Ok(())
    }
}

pub struct InteractiveContext<'a> {
    pub workspace: &'a Path,
    pub smt_dir: &'a Path,
    pub clock_observations: &'a Value,
    /// Host-owned, scoped to this proof session (including its acceptance replay).
    pub cached_solver: &'a Portfolio,
}

/// Returns a complete owned snapshot only after replay, never from a search hit.
pub fn check_interactive(
    case: &Case,
    goal: &str,
    text: &str,
    checker: &dyn TemporalChecker,
    ctx: &InteractiveContext,
    mut cache: Option<&mut CompositionCache>,
) -> Result<(Value, Option<BundleSnapshot>), String> {
    let partial = load(goal, text, ctx.workspace, true)?;
    let mut cached = Vec::new();
    // A final complete submission goes directly to trusted replay. A partial
    // final submission can still describe its first hole, after checking the
    // prefix from scratch at the leaf level, with only session-private SMT reuse.
    let partial_entries = || partial.entries(goal, |s| s.as_deref());
    if cache.is_some() || partial_entries().any(|e| e.reduction.is_none() || e.proof.is_none()) {
        let artifacts = cache.is_some().then_some(ctx.smt_dir);
        let plan = Plan::new(case, goal, &partial)?;
        let design = &plan.rtl.design;
        let mut checked_any = false;
        let mut feedback =
            json!({"accepted":false,"property_proved":false,"property_refuted":false});
        for entry in partial_entries() {
            let target = entry.target;
            let src = match source(design, target, entry.using) {
                Ok(src) => src,
                Err(error) => {
                    return Ok((failure(json!({"error":error}), target, goal, cached), None));
                }
            };
            let bindings = || {
                src.bindings_with_snapshot(
                    design,
                    &plan.rtl.source_files,
                    ctx.clock_observations,
                    plan.snapshot_file(),
                )
            };
            if entry.reduction.is_none() || entry.proof.is_none() {
                feedback["describe"] = json!({"target":target,"using":entry.using,"context":src.describe_for_agent(design),"bindings":bindings()});
                if !checked_any {
                    feedback["describe_only"] = true.into();
                }
                feedback["cached_lemmas"] = cached.into();
                return Ok((feedback, None));
            }
            let key = (target != goal && cache.is_some())
                .then(|| plan.leaf_digest(&entry, &src, &bindings()))
                .transpose()?;
            let hit = key.is_some_and(|k| cache.as_ref().is_some_and(|c| c.0.contains(&k)));
            if !hit {
                checked_any = true;
                match plan.check(&entry, &src, checker, ctx.cached_solver, artifacts) {
                    Ok(r) if r.property_proved && !r.property_refuted => (),
                    result => {
                        let feedback = match result {
                            Ok(r) => crate::logic::agent::graph_feedback(json!(r)),
                            Err((true, e)) => {
                                json!({"frontend_error":true,"error":format!("{target}: {e}")})
                            }
                            Err((false, e)) => json!({"error":format!("{target}: {e}")}),
                        };
                        return Ok((failure(feedback, target, goal, cached), None));
                    }
                }
                if let (Some(key), Some(cache)) = (key, cache.as_mut()) {
                    cache.0.insert(key);
                }
            }
            if target != goal {
                cached
                    .push(json!({"target":target,"using":entry.using,"proved":true,"cached":hit}));
            }
        }
        if partial.goal.is_none() {
            if let Err(e) = plan.consequence(checker, &mut feedback) {
                feedback["error"] = e.into();
                feedback["consequence"] = "inconclusive".into();
            }
            if feedback["property_proved"] != true {
                feedback["cached_lemmas"] = cached.into();
                feedback["next_check"] = "All listed lemmas are proved and cached. Add another temporal lemma or a goal entry with using; omit its reduction and proof first to inspect AP bindings.".into();
                return Ok((feedback, None));
            }
        }
    }
    let snapshot = complete(partial)?;
    let mut replay =
        replay_snapshot_with_solver(case, goal, &snapshot, checker, ctx.cached_solver)?;
    let proved = replay["property_proved"] == true;
    if !proved {
        let last = replay
            .get("goal")
            .or_else(|| replay["lemmas"].as_array()?.last());
        if let Some(last) = last
            && last["rtl"]["property_proved"] != true
        {
            let feedback = crate::logic::agent::graph_feedback(last["rtl"].clone());
            return Ok((
                failure(feedback, last["target"].as_str().unwrap(), goal, cached),
                None,
            ));
        }
    }
    replay["cached_lemmas"] = cached.into();
    replay["accepted"] = proved.into();
    Ok((replay, proved.then_some(snapshot)))
}

fn failure(mut feedback: Value, target: &str, goal: &str, cached: Vec<Value>) -> Value {
    feedback["accepted"] = false.into();
    feedback["property_proved"] = false.into();
    // A counterexample to a cut is not a counterexample to the original goal.
    feedback["property_refuted"] = false.into();
    if target == goal {
        feedback["failed_goal"] = true.into();
    } else {
        feedback["failed_leaf"] = target.into();
    }
    if feedback["next_check"].is_null() {
        feedback["next_check"] =
            json!({"interpretation":format!("Repair the reduction or proof for {target}.")});
    }
    if let Some(obj) = feedback["next_check"].as_object_mut() {
        obj.insert("target".into(), target.into());
    }
    feedback["cached_lemmas"] = cached.into();
    feedback
}
