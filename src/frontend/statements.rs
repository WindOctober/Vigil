use super::*;

impl Lowerer {
    pub(super) fn statement(&mut self, raw: u32, scope: ScopeId) -> Result<StatementId> {
        self.statement_in_context(raw, scope, ExprContext::Procedural)
    }
    fn statement_in_context(
        &mut self,
        raw: u32,
        scope: ScopeId,
        context: ExprContext,
    ) -> Result<StatementId> {
        let n = self.session.pin_mut().statement(raw)?;
        let statement = match n.kind.as_str() {
            "Empty" => Statement::Empty,
            "List" => Statement::Block {
                kind: StatementBlockKind::Sequential,
                scope: None,
                statements: n
                    .items
                    .into_iter()
                    .map(|id| self.statement_in_context(id, scope, context))
                    .collect::<Result<_>>()?,
            },
            "Block" => {
                let block_scope = if n.symbol == 0 {
                    None
                } else {
                    Some(
                        *self
                            .scopes
                            .get(&n.symbol)
                            .ok_or_else(|| FrontendError("unbound statement scope".into()))?,
                    )
                };
                let kind = match n.op.as_str() {
                    "Sequential" => StatementBlockKind::Sequential,
                    "JoinAll" => StatementBlockKind::JoinAll,
                    "JoinAny" => StatementBlockKind::JoinAny,
                    "JoinNone" => StatementBlockKind::JoinNone,
                    other => return Err(self.unsupported("statement block", other, &n.source)),
                };
                Statement::Block {
                    kind,
                    scope: block_scope,
                    statements: vec![self.statement_in_context(
                        n.body,
                        block_scope.unwrap_or(scope),
                        context,
                    )?],
                }
            }
            "VariableDeclaration" => {
                let Binding::Variable(variable) = self.binding(n.symbol)? else {
                    return Err(self.unsupported("local declaration", "module signal", &n.source));
                };
                let info = self.session.pin_mut().symbol(n.symbol)?;
                if info.initializer != 0 {
                    let initializer = self.expression(info.initializer, scope, context)?;
                    self.design.bind_variable_initializer(variable, initializer);
                }
                Statement::VariableDecl(variable)
            }
            "ExpressionStatement" => {
                Statement::Expression(self.expression(n.expr, scope, context)?)
            }
            "Return" => Statement::Return(self.optional_expr(n.expr, scope, context)?),
            "Conditional" => Statement::If {
                check: check(&n.check)?,
                condition: self.expression(n.expr, scope, context)?,
                then_branch: self.statement_in_context(n.body, scope, context)?,
                else_branch: self.optional_statement(n.other, scope, context)?,
            },
            "Case" => {
                let condition = match n.op.as_str() {
                    "Normal" => CaseCondition::Normal,
                    "WildcardXOrZ" => CaseCondition::WildcardXOrZ,
                    "WildcardJustZ" => CaseCondition::WildcardJustZ,
                    other => return Err(self.unsupported("case", other, &n.source)),
                };
                let mut items = Vec::new();
                for item in n.cases {
                    items.push(CaseItem {
                        matches: item
                            .matches
                            .into_iter()
                            .map(|id| self.expression(id, scope, context))
                            .collect::<Result<_>>()?,
                        body: self.statement_in_context(item.body, scope, context)?,
                    });
                }
                Statement::Case {
                    condition,
                    check: check(&n.check)?,
                    subject: self.expression(n.expr, scope, context)?,
                    items,
                    default: self.optional_statement(n.other, scope, context)?,
                }
            }
            "Timed" => Statement::Timed {
                timing: self.timing(n.timing, scope)?,
                statement: self.statement_in_context(n.body, scope, context)?,
            },
            "ImmediateAssertion" => {
                let kind = match n.op.as_str() {
                    "Assert" => ImmediateAssertionKind::Assert,
                    "Assume" => ImmediateAssertionKind::Assume,
                    "CoverProperty" => ImmediateAssertionKind::Cover,
                    other => return Err(self.unsupported("immediate assertion", other, &n.source)),
                };
                let timing = if n.final_deferred {
                    ImmediateAssertionTiming::Final
                } else if n.deferred {
                    ImmediateAssertionTiming::Deferred
                } else {
                    ImmediateAssertionTiming::Simple
                };
                Statement::ImmediateAssertion {
                    kind,
                    timing,
                    condition: self.expression(n.expr, scope, context)?,
                    actions: self.actions(n.body, n.other, scope, context)?,
                }
            }
            "ConcurrentAssertion" if n.op == "Expect" => {
                let expression =
                    self.temporal(n.temporal, scope, None, TemporalCategory::Property)?;
                let action_context = self.assertion_action_context(n.leading_clock, scope)?;
                Statement::Expect {
                    expression,
                    actions: self.actions(n.body, n.other, scope, action_context)?,
                }
            }
            // Automatic captures and procedure-context clock inference need a separate adapter.
            "ConcurrentAssertion" => {
                return Err(self.unsupported("procedural concurrent assertion", &n.op, &n.source));
            }
            kind => return Err(self.unsupported("statement", kind, &n.source)),
        };
        Ok(self.design.add_statement(statement))
    }
    fn optional_statement(
        &mut self,
        raw: u32,
        scope: ScopeId,
        context: ExprContext,
    ) -> Result<Option<StatementId>> {
        if raw == 0 {
            Ok(None)
        } else {
            self.statement_in_context(raw, scope, context).map(Some)
        }
    }
    fn actions(
        &mut self,
        pass: u32,
        fail: u32,
        scope: ScopeId,
        context: ExprContext,
    ) -> Result<AssertionActionBlock> {
        Ok(AssertionActionBlock {
            pass: self.optional_statement(pass, scope, context)?,
            fail: self.optional_statement(fail, scope, context)?,
        })
    }
    pub(super) fn static_property(&mut self, raw: u32, scope: ScopeId, name: String) -> Result<()> {
        self.static_property_in_scope(raw, scope, scope, name)
    }
    fn static_property_in_scope(
        &mut self,
        raw: u32,
        owner: ScopeId,
        scope: ScopeId,
        mut name: String,
    ) -> Result<()> {
        let n = self.session.pin_mut().statement(raw)?;
        if n.kind == "Block" {
            let inner = if n.symbol == 0 {
                scope
            } else {
                let info = self.session.pin_mut().symbol(n.symbol)?;
                if !info.name.is_empty() {
                    name = info.name;
                }
                *self
                    .scopes
                    .get(&n.symbol)
                    .ok_or_else(|| FrontendError("unbound assertion scope".into()))?
            };
            return self.static_property_in_scope(n.body, owner, inner, name);
        }
        if n.kind == "List" && n.items.len() == 1 {
            return self.static_property_in_scope(n.items[0], owner, scope, name);
        }
        if n.kind != "ConcurrentAssertion" || n.op == "Expect" {
            return Err(self.unsupported("static assertion", &n.kind, &n.source));
        }
        let kind = match n.op.as_str() {
            "Assert" => PropertyKind::Assert,
            "Assume" => PropertyKind::Assume,
            "CoverProperty" => PropertyKind::CoverProperty,
            "CoverSequence" => PropertyKind::CoverSequence,
            "Restrict" => PropertyKind::Restrict,
            other => return Err(self.unsupported("assertion directive", other, &n.source)),
        };
        let category = if kind == PropertyKind::CoverSequence {
            TemporalCategory::Sequence
        } else {
            TemporalCategory::Property
        };
        let expression = self.temporal(n.temporal, scope, None, category)?;
        let action_context = self.assertion_action_context(n.leading_clock, scope)?;
        let actions = self.actions(n.body, n.other, scope, action_context)?;
        let source = self.source(&n.source);
        self.design.add_property(Property {
            id: PropertyId(0),
            name,
            scope: owner,
            kind,
            expression,
            actions,
            source,
        });
        Ok(())
    }
    pub(super) fn timing(&mut self, raw: u32, scope: ScopeId) -> Result<TimingId> {
        let n = self.session.pin_mut().timing(raw)?;
        let kind = match n.kind.as_str() {
            "ImplicitEvent" => TimingControlKind::ImplicitEvent,
            "SignalEvent" => TimingControlKind::SignalEvent {
                edge: match n.edge.as_str() {
                    "None" => EdgeKind::None,
                    "PosEdge" => EdgeKind::PosEdge,
                    "NegEdge" => EdgeKind::NegEdge,
                    "BothEdges" => EdgeKind::BothEdges,
                    other => return Err(self.unsupported("edge", other, &n.source)),
                },
                expression: self.expression(n.a, scope, ExprContext::ExplicitClockOnly)?,
                iff: self.optional_expr(n.b, scope, ExprContext::ExplicitClockOnly)?,
            },
            "EventList" => TimingControlKind::EventList(
                n.items
                    .into_iter()
                    .map(|id| self.timing(id, scope))
                    .collect::<Result<_>>()?,
            ),
            kind => return Err(self.unsupported("timing", kind, &n.source)),
        };
        let source = self.source(&n.source);
        Ok(self.design.add_timing(TimingControl { kind, source }))
    }

    fn assertion_action_context(&mut self, raw: u32, scope: ScopeId) -> Result<ExprContext> {
        if raw == 0 {
            return Err(FrontendError(
                "Slang analysis did not provide a unique assertion leading clock".into(),
            ));
        }
        Ok(ExprContext::AssertionAction(self.timing(raw, scope)?))
    }
}

fn check(value: &str) -> Result<UniquePriorityCheck> {
    Ok(match value {
        "None" => UniquePriorityCheck::None,
        "Unique" => UniquePriorityCheck::Unique,
        "Unique0" => UniquePriorityCheck::Unique0,
        "Priority" => UniquePriorityCheck::Priority,
        _ => {
            return Err(FrontendError(format!(
                "unsupported conditional check {value}"
            )));
        }
    })
}
