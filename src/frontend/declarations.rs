use super::*;

impl Lowerer {
    fn bind_scope(&mut self, raw: u32, scope: ScopeId, defaults: bridge::AstAssertionDefaults) {
        self.scopes.insert(raw, scope);
        if defaults.clock != 0 || defaults.disable != 0 {
            self.assertion_defaults.insert(scope, defaults);
        }
    }

    pub(super) fn declare(&mut self, raw: u32, scope: ScopeId, local: bool) -> Result<()> {
        if !self.declared.insert(raw) {
            return Ok(());
        }
        let s = self.session.pin_mut().symbol(raw)?;
        let source = self.source(&s.source);
        if s.inactive {
            return Ok(());
        }
        // The instance metadata pass only needs these members; avoid a second
        // FFI materialization of every process, child instance and net.
        if matches!(s.kind.as_str(), "Parameter" | "TypeParameter") {
            self.parameter_members.insert(raw);
        }
        match s.kind.as_str() {
            "Package" => {
                let package = self
                    .design
                    .add_package(&s.name, lifetime(s.automatic), source);
                let body_scope = self.design.package(package).scope;
                self.bind_scope(raw, body_scope, s.assertion_defaults);
                self.bindings.insert(raw, Binding::Package(package));
                for &member in &s.members {
                    self.declare(member, body_scope, false)?;
                }
            }
            "Instance" => {
                let definition = self.session.pin_mut().symbol(s.definition)?;
                let module = self.design.add_module(definition.name);
                let instance = self.design.add_instance(module, scope, &s.name);
                let body_scope = self.design.instance(instance).scope;
                self.scopes.insert(s.body, body_scope);
                self.bind_scope(raw, body_scope, s.assertion_defaults);
                self.bindings.insert(raw, Binding::Instance(instance));
                for &member in &s.members {
                    self.declare(member, body_scope, false)?;
                }
            }
            "GenerateBlock" | "StatementBlock" => {
                let kind = if s.kind == "GenerateBlock" {
                    ScopeKind::Generate
                } else {
                    ScopeKind::Block
                };
                let body_scope = self.design.add_scope(scope, kind, &s.name);
                self.bind_scope(raw, body_scope, s.assertion_defaults);
                for &member in &s.members {
                    self.declare(member, body_scope, local || kind == ScopeKind::Block)?;
                }
            }
            "GenerateBlockArray" => {
                for &member in &s.members {
                    self.declare(member, scope, local)?;
                }
            }
            "InstanceArray" => {
                let array_scope = if s.name.is_empty() {
                    scope
                } else {
                    self.design.add_scope(scope, ScopeKind::Generate, &s.name)
                };
                for &member in &s.members {
                    self.declare(member, array_scope, local)?;
                }
            }
            "Subroutine" => {
                let ty = self.ty(s.ty)?;
                let lifetime = lifetime(s.automatic);
                let function = self.design.add_function(scope, &s.name, ty, lifetime);
                let f = self.design.function(function);
                let body_scope = f.scope;
                if let Some(result) = f.return_variable {
                    self.bindings
                        .insert(s.return_variable, Binding::Variable(result));
                    self.declared.insert(s.return_variable);
                }
                self.bind_scope(raw, body_scope, s.assertion_defaults);
                self.bindings.insert(raw, Binding::Function(function));
                for &member in &s.members {
                    self.declare(member, body_scope, true)?;
                }
            }
            "Parameter" | "EnumValue" => {
                let ty = self.ty(s.ty)?;
                let value = self.constant(s.constant, ty, source)?;
                self.bindings.insert(raw, Binding::Constant(value));
            }
            "Variable" | "FormalArgument" if local => {
                let ty = self.ty(s.ty)?;
                let variable = self.design.add_variable(Variable {
                    id: VariableId(0),
                    name: s.name.clone(),
                    scope,
                    ty,
                    lifetime: lifetime(s.automatic),
                    is_const: s.is_const,
                    initializer: None,
                    source,
                });
                self.bindings.insert(raw, Binding::Variable(variable));
                if !s.automatic && self.design.enclosing_function(scope).is_none() {
                    // A named block's local is observable between activations,
                    // including through a hierarchical reference in another process.
                    self.add_static_slot(variable);
                }
            }
            "Variable" | "Net" => {
                let ty = self.ty(s.ty)?;
                if s.automatic {
                    return Err(self.unsupported(
                        "global storage lifetime",
                        "automatic",
                        &s.source,
                    ));
                }
                let storage = if s.kind == "Net" {
                    SignalStorage::Net(net_kind(&s.net_kind)?)
                } else {
                    SignalStorage::Variable {
                        initializer: None,
                        is_const: s.is_const,
                    }
                };
                let signal = self.design.add_signal(Signal {
                    id: SignalId(0),
                    name: s.name.clone(),
                    scope,
                    ty,
                    kind: SignalKind::Auxiliary,
                    storage,
                    source,
                });
                self.bindings.insert(raw, Binding::Signal(signal));
            }
            "ProceduralBlock" => {
                for &block in &s.members {
                    self.declare(block, scope, true)?;
                }
            }
            // These declare templates, not running assertions. Slang
            // supplies its bound body at each use, including the actual arguments.
            "Sequence" | "Property" => return Ok(()),
            // Foreach substitutes the bound index at each use; it is not RTL storage.
            "Iterator" if local => return Ok(()),
            "Port" | "ContinuousAssign" | "TypeAlias" | "TypeParameter" | "ExplicitImport"
            | "WildcardImport" | "Genvar" | "EmptyMember" | "ClockingBlock" => {}
            kind => return Err(self.unsupported("symbol", kind, &s.source)),
        }
        self.declarations.push((raw, s, scope));
        Ok(())
    }

    pub(super) fn fill(&mut self) -> Result<()> {
        let declarations = std::mem::take(&mut self.declarations);
        for (raw, s, scope) in declarations {
            let source = self.source(&s.source);
            match s.kind.as_str() {
                "Package" => {
                    let Binding::Package(package) = self.binding(raw)? else {
                        unreachable!()
                    };
                    let mut parameters = Vec::new();
                    let mut aliases = Vec::new();
                    for member in s.members {
                        let info = self.session.pin_mut().symbol(member)?;
                        let source = self.source(&info.source);
                        match info.kind.as_str() {
                            "Parameter" | "TypeParameter" => {
                                let value = if info.kind == "Parameter" {
                                    let Binding::Constant(value) = self.binding(member)? else {
                                        unreachable!()
                                    };
                                    ParameterValue::Value(value)
                                } else {
                                    ParameterValue::Type(self.ty(info.ty)?)
                                };
                                parameters.push(Parameter {
                                    name: info.name,
                                    value,
                                    is_local: info.is_local,
                                    source,
                                });
                            }
                            "TypeAlias" => aliases.push(TypeAlias {
                                ty: self.ty(info.ty).map_err(|e| {
                                    FrontendError(format!(
                                        "{e} in typedef {}::{}",
                                        s.name, info.name
                                    ))
                                })?,
                                name: info.name,
                                source,
                            }),
                            _ => {}
                        }
                    }
                    self.design
                        .set_package_declarations(package, parameters, aliases);
                }
                "Variable" if s.initializer != 0 => {
                    match self.binding(raw)? {
                        Binding::Signal(id) => {
                            let init =
                                self.expression(s.initializer, scope, ExprContext::Procedural)?;
                            self.design.set_signal_initializer(id, init);
                        }
                        Binding::Variable(id) if !s.automatic => {
                            // Static initialization does not depend on reaching a
                            // declaration statement (or even calling the function).
                            let init =
                                self.expression(s.initializer, scope, ExprContext::Procedural)?;
                            self.design.bind_variable_initializer(id, init);
                            if let Some(&signal) = self.design.static_slots.get(&id) {
                                self.design.set_signal_initializer(signal, init);
                            }
                        }
                        _ => {}
                    }
                }
                "Net" if s.initializer != 0 => {
                    let Binding::Signal(signal) = self.binding(raw)? else {
                        unreachable!()
                    };
                    let value = self.expression(s.initializer, scope, ExprContext::Procedural)?;
                    let expr = self.design.add_expr(Expr {
                        kind: ExprKind::Assignment(AssignmentExpr {
                            target: LValue::Signal(signal),
                            value,
                            kind: AssignmentKind::Blocking,
                            compound: false,
                            timing: None,
                        }),
                        ty: self.design.signal(signal).ty.clone(),
                        source,
                    });
                    self.driver(scope, expr, s.timing, source)?;
                }
                "Net" if s.timing != 0 => {
                    return Err(self.unsupported(
                        "net",
                        "delayed net without initializer",
                        &s.source,
                    ));
                }
                "ContinuousAssign" => {
                    let expr = self.expression(s.initializer, scope, ExprContext::Procedural)?;
                    self.driver(scope, expr, s.timing, source)?;
                }
                "Subroutine" => {
                    let Binding::Function(function) = self.binding(raw)? else {
                        unreachable!()
                    };
                    let body_scope = self.design.function(function).scope;
                    let mut args = Vec::new();
                    for arg in s.arguments {
                        let info = self.session.pin_mut().symbol(arg)?;
                        let Binding::Variable(variable) = self.binding(arg)? else {
                            unreachable!()
                        };
                        if info.direction != "In" {
                            return Err(self.unsupported(
                                "function formal",
                                &info.direction,
                                &info.source,
                            ));
                        }
                        let default = self.optional_expr(
                            info.initializer,
                            body_scope,
                            ExprContext::Procedural,
                        )?;
                        args.push(FormalArgument {
                            variable,
                            direction: ArgumentDirection::Input,
                            default,
                        });
                    }
                    self.design.set_function_arguments(function, args);
                    let body = self.statement(s.body, body_scope)?;
                    self.design.set_function_body(function, body);
                }
                "ProceduralBlock" => {
                    if s.assertion {
                        self.static_property(s.body, scope, s.name)?;
                    } else {
                        let kind = match s.direction.as_str() {
                            "Initial" => ProcessKind::Initial,
                            "Final" => ProcessKind::Final,
                            "Always" => ProcessKind::Always,
                            "AlwaysComb" => ProcessKind::AlwaysComb,
                            "AlwaysLatch" => ProcessKind::AlwaysLatch,
                            "AlwaysFF" => ProcessKind::AlwaysFF,
                            other => return Err(self.unsupported("process", other, &s.source)),
                        };
                        let outer = self.session.pin_mut().statement(s.body)?;
                        let body = if matches!(kind, ProcessKind::Always | ProcessKind::AlwaysFF)
                            && outer.kind == "Timed"
                        {
                            let timing = self.timing(outer.timing, scope)?;
                            self.procedure_edge = Some((scope, timing));
                            let statement = self.statement(outer.body, scope)?;
                            self.procedure_edge = None;
                            self.design
                                .add_statement(Statement::Timed { timing, statement })
                        } else {
                            self.statement(s.body, scope)?
                        };
                        self.design.add_process(Process {
                            id: ProcessId(0),
                            scope,
                            kind,
                            body,
                            source,
                        });
                    }
                }
                "Instance" => {
                    let Binding::Instance(instance) = self.binding(raw)? else {
                        unreachable!()
                    };
                    let mut parameters = Vec::new();
                    for member in s.members {
                        if !self.parameter_members.contains(&member) {
                            continue;
                        }
                        let info = self.session.pin_mut().symbol(member)?;
                        let value = if info.kind == "Parameter" {
                            let Binding::Constant(value) = self.binding(member)? else {
                                unreachable!()
                            };
                            ParameterValue::Value(value)
                        } else {
                            ParameterValue::Type(self.ty(info.ty)?)
                        };
                        parameters.push(Parameter {
                            name: info.name,
                            value,
                            is_local: info.is_local,
                            source: self.source(&info.source),
                        });
                    }
                    self.design.set_instance_parameters(instance, parameters);
                    let mut ports = Vec::new();
                    for port in s.ports {
                        let info = self.session.pin_mut().symbol(port.symbol)?;
                        let Binding::Signal(internal) = self.binding(info.body)? else {
                            return Err(self.unsupported(
                                "port",
                                "non-signal internal",
                                &info.source,
                            ));
                        };
                        let direction = match info.direction.as_str() {
                            "In" => PortDirection::Input,
                            "Out" => PortDirection::Output,
                            "InOut" => PortDirection::InOut,
                            other => {
                                return Err(self.unsupported(
                                    "port direction",
                                    other,
                                    &info.source,
                                ));
                            }
                        };
                        let source = self.source(&info.source);
                        let connection = if port.value == 0 {
                            None
                        } else {
                            let (target, value, connection, driver_scope) = match direction {
                                PortDirection::Input => {
                                    let value = self.expression(
                                        port.value,
                                        scope,
                                        ExprContext::Procedural,
                                    )?;
                                    (
                                        LValue::Signal(internal),
                                        value,
                                        PortConnection::Input(value),
                                        self.design.instance(instance).scope,
                                    )
                                }
                                PortDirection::Output => {
                                    let target =
                                        self.lvalue(port.target, scope, ExprContext::Procedural)?;
                                    let value = self.expression(
                                        port.value,
                                        scope,
                                        ExprContext::PortOutput(internal),
                                    )?;
                                    (target.clone(), value, PortConnection::Output(target), scope)
                                }
                                _ => {
                                    return Err(self.unsupported(
                                        "port connection",
                                        "bidirectional",
                                        &info.source,
                                    ));
                                }
                            };
                            let ty = self.design.expression(value).ty.clone();
                            let assignment = self.design.add_expr(Expr {
                                kind: ExprKind::Assignment(AssignmentExpr {
                                    target,
                                    value,
                                    kind: AssignmentKind::Blocking,
                                    compound: false,
                                    timing: None,
                                }),
                                ty,
                                source,
                            });
                            self.driver(driver_scope, assignment, 0, source)?;
                            Some(connection)
                        };
                        ports.push(ModulePort {
                            name: info.name,
                            direction,
                            internal,
                            connection,
                            source,
                        });
                    }
                    self.design.set_instance_ports(instance, ports);
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn driver(
        &mut self,
        scope: ScopeId,
        assignment: ExprId,
        timing: u32,
        source: Option<SourceSpan>,
    ) -> Result<()> {
        let delay = if timing == 0 {
            None
        } else {
            Some(self.timing(timing, scope)?)
        };
        self.design.add_continuous_assign(ContinuousAssign {
            id: ContinuousAssignId(0),
            scope,
            assignment,
            delay,
            strength: None,
            source,
        });
        Ok(())
    }
}

fn lifetime(automatic: bool) -> VariableLifetime {
    if automatic {
        VariableLifetime::Automatic
    } else {
        VariableLifetime::Static
    }
}
fn net_kind(kind: &str) -> Result<NetKind> {
    Ok(match kind {
        "wire" => NetKind::Wire,
        "tri" => NetKind::Tri,
        "uwire" => NetKind::UWire,
        "wand" => NetKind::WAnd,
        "wor" => NetKind::WOr,
        "triand" => NetKind::TriAnd,
        "trior" => NetKind::TriOr,
        "tri0" => NetKind::Tri0,
        "tri1" => NetKind::Tri1,
        "supply0" => NetKind::Supply0,
        "supply1" => NetKind::Supply1,
        _ => return Err(FrontendError(format!("unsupported net type {kind}"))),
    })
}
