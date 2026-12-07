//! Project a closed function's private storage only if its result cannot
//! observe any entry value. Use the normal four-state evaluator, including its
//! bounded loop expansion, branch merges and packed lane updates.
use super::*;
use crate::symbolic::{formula::reachable, state::StorageId};
use std::collections::HashSet;

pub(super) struct ScratchProbe {
    pub(super) candidates: BTreeSet<VariableId>,
    entry_terms: HashSet<Term>,
    entries: usize,
}

impl ScratchProbe {
    pub(super) fn entry_value(&mut self, f: &mut Formula, ty: &VirType) -> Result<Logic> {
        let (_, _, four) = storage_shape(ty)?;
        // Fresh even on re-entry to a nested block: never assume two prior
        // contents are equal. Track both rails, but not a constant two-state mask.
        let v = storage_input(f, &format!("entry_{}", self.entries), ty, four)?;
        self.entries += 1;
        self.entry_terms.insert(v.payload());
        if four {
            self.entry_terms.insert(v.special());
        }
        Ok(v)
    }
}

impl Builder<'_> {
    pub(super) fn call_local(&self, id: VariableId) -> bool {
        self.design.call_scratch.contains(&id)
            || self
                .scratch_probe
                .as_ref()
                .is_some_and(|p| p.candidates.contains(&id))
    }
}

/// Analyze the remaining statics together: an old value can escape via a
/// different persistent local, even if it does not affect this call's return.
/// Never reclassify a static declaration initializer as a per-call action.
pub(crate) fn infer_call_scratch(d: &Design) -> Vec<VariableId> {
    let mut by_owner = BTreeMap::<_, BTreeSet<_>>::new();
    for v in d.variables() {
        if v.lifetime == VariableLifetime::Static
            && !d.call_scratch.contains(&v.id)
            && let Some(owner) = d.enclosing_function(v.scope)
        {
            by_owner.entry(owner).or_default().insert(v.id);
        }
    }
    let mut scratch = Vec::new();
    for f in d.functions() {
        if let Some(vars) = by_owner.remove(&f.scope)
            && vars.iter().all(|&v| d.variable(v).initializer.is_none())
            && let Ok(Some(private)) = independent_call_frame(d, f, vars)
        {
            scratch.extend(private);
        }
    }
    scratch
}

/// Sufficient, not necessary. If any entry rail survives in the result DAG,
/// or execution cannot be modeled, the caller keeps the real static slots.
fn independent_call_frame(
    d: &Design,
    f: &Function,
    candidates: BTreeSet<VariableId>,
) -> Result<Option<BTreeSet<VariableId>>> {
    let body = f.body.ok_or_else(|| unsupported("missing function body"))?;
    let mut b = Builder::empty(d, TransitionOptions::default());
    let effects = b.stmt_effects_in(body, &mut BTreeSet::from([f.id]))?;
    let owned = |root: &StorageId| match root {
        StorageId::Variable(v) => d.enclosing_function(d.variable(*v).scope) == Some(f.scope),
        StorageId::Signal(_) => false,
    };
    if effects.rtl_call || !effects.reads.union(&effects.writes).all(owned) {
        return Ok(None);
    }
    let mut state = SymState::default();
    for arg in &f.arguments {
        if arg.direction != ArgumentDirection::Input {
            return Ok(None);
        }

        let value = storage_input(
            &mut b.formula,
            &format!("arg_{}", arg.variable.0),
            &d.variable(arg.variable).ty,
            true,
        )?;
        state.locals.insert(arg.variable, value);
    }
    b.scratch_probe = Some(ScratchProbe {
        candidates,
        entry_terms: HashSet::new(),
        entries: 0,
    });
    let result = b.function_return(
        body,
        &mut state,
        ExecutionContext::Combinational,
        false,
        f.return_variable,
    )?;
    let probe = b.scratch_probe.unwrap();
    let depends_on_entry = reachable(&[result.payload(), result.special()])
        .iter()
        .any(|t| probe.entry_terms.contains(*t));
    Ok((!depends_on_entry).then_some(probe.candidates))
}
