//! A total always_comb case decoder can publish one whole word in the NBA
//! region. Active readers see its previous settled value, not the new decode.
use super::*;

impl Builder<'_> {
    pub(super) fn register_nba_decoder(
        &mut self,
        process: &Process,
        output: SignalId,
    ) -> Result<()> {
        let mut body = process.body;
        while let Statement::Block {
            kind: StatementBlockKind::Sequential,
            statements,
            ..
        } = self.design.statement(body)
        {
            let [single] = statements.as_slice() else {
                return Ok(());
            };
            body = *single;
        }
        let Statement::Case {
            items,
            default: Some(default),
            ..
        } = self.design.statement(body)
        else {
            return Ok(());
        };
        for leaf in items.iter().map(|i| &i.body).chain([default]) {
            let Statement::Expression(id) = self.design.statement(*leaf) else {
                return Ok(());
            };
            let ExprKind::Assignment(a) = &self.design.expression(*id).kind else {
                return Ok(());
            };
            if a.target != LValue::Signal(output)
                || a.compound
                || a.timing.is_some()
                || a.kind != AssignmentKind::Nonblocking
            {
                return Ok(());
            }
        }
        let effects = self.statement_effects(body)?;
        if !effects.rtl_call
            && effects.targets.len() == items.len() + 1
            && !effects
                .reads
                .contains(&crate::symbolic::state::StorageId::Signal(output))
        {
            self.nba_decoders.insert(output);
        }
        Ok(())
    }

    pub(super) fn validate_nba_decoders(&self) -> Result<()> {
        for &output in &self.nba_decoders {
            let mut cone = BTreeSet::new();
            self.driver_cone(output, &mut cone)?;
            if cone.iter().any(|id| self.nba_decoders.contains(id))
                || self.before.contains_key(&output)
                || self.implicit_reads.contains(&output)
                || self
                    .driver_dependencies
                    .values()
                    .any(|deps| deps.contains(&output))
            {
                return Err(unsupported(
                    "NBA decoder feedback, chaining, or stateful delta-cycle consumer",
                ));
            }
        }
        Ok(())
    }

    pub(super) fn previous_nba_decodes(&mut self) -> Result<BTreeMap<SignalId, Logic>> {
        if self.nba_decoders.is_empty() {
            return Ok(BTreeMap::new());
        }
        self.with_previous_inputs(|b| {
            b.nba_decoders
                .clone()
                .into_iter()
                .map(|id| {
                    Ok((
                        id,
                        b.signal(id, &SymState::default(), ExecutionContext::Combinational)?,
                    ))
                })
                .collect()
        })
    }
}
