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
        if !self.loop_indices.is_empty()
            && (matches!(n.kind.as_str(), "Timed" | "Return")
                || (n.kind == "Block" && n.op != "Sequential"))
        {
            return Err(self.unsupported("for body control flow", &n.kind, &n.source));
        }
        let statement = match n.kind.as_str() {
            "Empty" => Statement::Empty,
            "ForLoop" => Statement::For {
                initializers: n
                    .items
                    .into_iter()
                    .map(|e| self.expression(e, scope, context))
                    .collect::<Result<_>>()?,
                condition: self.optional_expr(n.expr, scope, context)?,
                steps: n
                    .steps
                    .into_iter()
                    .map(|e| self.expression(e, scope, context))
                    .collect::<Result<_>>()?,
                body: {
                    let outer = std::mem::replace(&mut self.in_foreach_body, false);
                    let body = self.statement_in_context(n.body, scope, context)?;
                    self.in_foreach_body = outer;
                    body
                },
            },
            "ForeachLoop" => {
                let count = n.loop_values.len();
                let outer = self.loop_multiplier;
                self.loop_multiplier = outer
                    .checked_mul(count.max(1))
                    .filter(|&n| n <= 4096)
                    .ok_or_else(|| self.unsupported("for", "nested expansion limit", &n.source))?;
                // Specialize the index at the use site, including packed lvalues:
                // q[i] is one concrete bit, not a dynamic write to every bit.
                let var = self.session.pin_mut().symbol(n.symbol)?;
                let ty = self.ty(var.ty)?;
                let source = self.source(&var.source);
                let mut statements = Vec::with_capacity(count);
                // Foreach is expanded into a block; never bind its exits to an outer for.
                let enclosing = std::mem::replace(&mut self.in_foreach_body, true);
                for value in n.loop_values {
                    let index = self.constant(value, ty.clone(), source)?;
                    self.loop_indices.insert(n.symbol, index);
                    statements.push(self.statement_in_context(n.body, scope, context)?);
                }
                self.in_foreach_body = enclosing;
                self.loop_indices.remove(&n.symbol);
                self.loop_multiplier = outer;
                Statement::Block {
                    kind: StatementBlockKind::Sequential,
                    scope: None,
                    statements,
                }
            }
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
                if info.initializer != 0
                    && self.design.variable(variable).lifetime == VariableLifetime::Automatic
                {
                    let initializer = self.expression(info.initializer, scope, context)?;
                    // The declaration is shared across iterations; its initializer
                    // may not be (e.g. `automatic int j = i`). Evaluate it here.
                    if !self.loop_indices.is_empty() {
                        let v = self.design.variable(variable);
                        if v.is_const {
                            return Err(self.unsupported(
                                "for body",
                                "const local initializer",
                                &n.source,
                            ));
                        }
                        let assignment = self.design.add_expr(Expr {
                            kind: ExprKind::Assignment(AssignmentExpr {
                                target: LValue::Variable(variable),
                                value: initializer,
                                kind: AssignmentKind::Blocking,
                                compound: false,
                                timing: None,
                            }),
                            ty: v.ty.clone(),
                            source: v.source,
                        });
                        let decl = self.design.add_statement(Statement::VariableDecl(variable));
                        let init = self.design.add_statement(Statement::Expression(assignment));
                        return Ok(self.design.add_statement(Statement::Block {
                            kind: StatementBlockKind::Sequential,
                            scope: None,
                            statements: vec![decl, init],
                        }));
                    }
                    self.design.bind_variable_initializer(variable, initializer);
                }
                Statement::VariableDecl(variable)
            }
            "ExpressionStatement" => {
                let expr = self.session.pin_mut().expression(n.expr)?;
                // Pausing the simulator has no effect on an RTL transition.
                // Only erase the nullary task, never an argument's evaluation.
                if expr.kind == "Call" && expr.flag && expr.op == "$stop" && expr.args.is_empty() {
                    Statement::Empty
                } else {
                    Statement::Expression(self.lower_expression(expr, scope, context)?)
                }
            }
            "Break" | "Continue" if self.in_foreach_body => {
                return Err(self.unsupported("foreach body control flow", &n.kind, &n.source));
            }
            "Break" => Statement::Break,
            "Continue" => Statement::Continue,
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
                    "Inside" => CaseCondition::Inside,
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
                            .map(|id| {
                                if condition == CaseCondition::Inside {
                                    self.inside_item(id, scope, context)
                                } else {
                                    self.expression(id, scope, context).map(InsideItem::Value)
                                }
                            })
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
                let (expression, actions) =
                    self.clocked_assertion(&n, scope, TemporalCategory::Property)?;
                Statement::Expect {
                    expression,
                    actions,
                }
            }
            "ConcurrentAssertion" if n.omit_observer => Statement::Empty,
            "ConcurrentAssertion" => {
                if !n.readonly_observer {
                    return Err(self.unsupported(
                        "procedural concurrent assertion",
                        "observer with potential side effects",
                        &n.source,
                    ));
                }
                let (owner, edge) = self.procedure_edge.ok_or_else(|| {
                    self.unsupported(
                        "procedural concurrent assertion",
                        "requires an edge-triggered process",
                        &n.source,
                    )
                })?;
                if n.requires_capture || !self.loop_indices.is_empty() {
                    return Err(self.unsupported(
                        "procedural concurrent assertion",
                        "per-attempt value capture",
                        &n.source,
                    ));
                }
                let id = self.register_directive(
                    &n,
                    scope,
                    owner,
                    n.assertion_label.clone(),
                    Some(edge),
                )?;
                Statement::ConcurrentAssertion(id)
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
    pub(super) fn actions(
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
        self.register_directive(&n, scope, owner, name, None)?;
        Ok(())
    }

    fn register_directive(
        &mut self,
        n: &bridge::AstStatement,
        scope: ScopeId,
        owner: ScopeId,
        name: String,
        procedure_edge: Option<TimingId>,
    ) -> Result<PropertyId> {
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
        let (expression, actions) = self.clocked_assertion(n, scope, category)?;
        if let Some(edge) = procedure_edge {
            let TemporalExprKind::Clocking { timing, .. } = self.design.temporal(expression).kind
            else {
                unreachable!()
            };
            let clock = |id| crate::environment::clock(&self.design, id).map_err(FrontendError);
            if clock(edge)? != clock(timing)? {
                return Err(self.unsupported(
                    "procedural concurrent assertion",
                    "cross-clock pending attempts",
                    &n.source,
                ));
            }
            if !actions.is_diagnostic_only(&self.design) {
                return Err(self.unsupported(
                    "procedural concurrent assertion",
                    "action with side effects",
                    &n.source,
                ));
            }
        }
        let source = self.source(&n.source);
        Ok(self.design.add_property(Property {
            id: PropertyId(0),
            name,
            scope: owner,
            kind,
            procedural: procedure_edge.is_some(),
            auxiliary: false,
            expression,
            actions,
            source,
        }))
    }
    pub(super) fn timing(&mut self, raw: u32, scope: ScopeId) -> Result<TimingId> {
        let n = self.session.pin_mut().timing(raw)?;
        let kind = match n.kind.as_str() {
            "ImplicitEvent" => {
                let signals = if n.sensitivity_known {
                    let mut signals = Vec::new();
                    for raw in n.items {
                        match self.value_binding(raw, scope)? {
                            Binding::Signal(id) => signals.push(id),
                            Binding::Constant(_) => {}
                            _ => {
                                return Err(self.unsupported(
                                    "implicit sensitivity",
                                    "non-signal",
                                    &n.source,
                                ));
                            }
                        }
                    }
                    signals.sort_unstable();
                    signals.dedup();
                    Some(signals)
                } else {
                    None
                };
                TimingControlKind::ImplicitEvent { signals }
            }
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
