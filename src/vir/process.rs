use super::{ProcessId, ScopeId, SignalId, SourceSpan, Statement, StatementId};

/// Mirrors Slang's `ProceduralBlockKind`; timing belongs to the process body.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProcessKind {
    Initial,
    Final,
    Always,
    AlwaysComb,
    AlwaysLatch,
    AlwaysFF,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Process {
    pub id: ProcessId,
    pub scope: ScopeId,
    pub kind: ProcessKind,
    pub body: StatementId,
    pub source: Option<SourceSpan>,
}

impl Process {
    /// Collect syntactically assigned module signals in the process's statement,
    /// expression, timing, and procedural assertion trees (including actions).
    /// Includes assignments in call arguments but
    /// excludes callee bodies and output/ref copy effects, local variables, and
    /// continuous drivers, static properties, and module declaration initialization.
    /// Assertion actions are included syntactically, not assumed to execute immediately.
    /// This is not reachability or complete effect analysis.
    pub fn direct_writes(&self, design: &super::Design) -> Vec<SignalId> {
        let mut collector = DirectWrites::new(design);
        collector.statement(self.body);
        collector.signals.sort_unstable();
        collector.signals.dedup();
        collector.signals
    }
}

struct DirectWrites<'a> {
    design: &'a super::Design,
    signals: Vec<SignalId>,
    expressions: std::collections::HashSet<super::ExprId>,
    statements: std::collections::HashSet<StatementId>,
    timings: std::collections::HashSet<super::TimingId>,
    temporals: std::collections::HashSet<super::TemporalId>,
}

impl super::Design {
    /// All subexpressions, including selectors, call arguments and sampled clock
    /// expressions. Callee bodies are not operands (proof helpers cannot capture).
    pub(crate) fn expression_tree(
        &self,
        root: super::ExprId,
    ) -> std::collections::HashSet<super::ExprId> {
        let mut walk = DirectWrites::new(self);
        walk.expression(root);
        walk.expressions
    }
}

impl<'a> DirectWrites<'a> {
    fn new(design: &'a super::Design) -> Self {
        Self {
            design,
            signals: Vec::new(),
            expressions: std::collections::HashSet::new(),
            statements: std::collections::HashSet::new(),
            timings: std::collections::HashSet::new(),
            temporals: std::collections::HashSet::new(),
        }
    }

    fn statement(&mut self, id: StatementId) {
        if !self.statements.insert(id) {
            return;
        }
        match self.design.statement(id) {
            Statement::For {
                initializers,
                condition,
                steps,
                body,
            } => {
                for id in initializers.iter().chain(condition).chain(steps) {
                    self.expression(*id);
                }
                self.statement(*body);
            }
            Statement::Block { statements, .. } => {
                for id in statements {
                    self.statement(*id);
                }
            }
            Statement::Expression(expr) => self.expression(*expr),
            Statement::ImmediateAssertion {
                condition, actions, ..
            } => {
                self.expression(*condition);
                self.actions(*actions);
            }
            Statement::ConcurrentAssertion(id) => {
                let property = self.design.property(*id);
                self.temporal(property.expression);
                self.actions(property.actions);
            }
            Statement::Expect {
                expression,
                actions,
            } => {
                self.temporal(*expression);
                self.actions(*actions);
            }
            Statement::Return(value) => {
                if let Some(value) = value {
                    self.expression(*value);
                }
            }
            Statement::VariableDecl(variable) => {
                if let Some(init) = self.design.variable(*variable).initializer {
                    self.expression(init);
                }
            }
            Statement::Timed { timing, statement } => {
                self.timing(*timing);
                self.statement(*statement);
            }
            Statement::Wait {
                condition,
                statement,
            } => {
                self.expression(*condition);
                self.statement(*statement);
            }
            Statement::If {
                condition,
                then_branch,
                else_branch,
                ..
            } => {
                self.expression(*condition);
                self.statement(*then_branch);
                if let Some(branch) = else_branch {
                    self.statement(*branch);
                }
            }
            Statement::Case {
                subject,
                items,
                default,
                ..
            } => {
                self.expression(*subject);
                for item in items {
                    for value in item.matches.iter().flat_map(|item| item.operands()) {
                        self.expression(value);
                    }
                    self.statement(item.body);
                }
                if let Some(branch) = default {
                    self.statement(*branch);
                }
            }
            Statement::WaitOrder { events, pass, fail } => {
                for event in events {
                    self.expression(*event);
                }
                for branch in pass.iter().chain(fail) {
                    self.statement(*branch);
                }
            }
            Statement::EventTrigger { target, timing, .. } => {
                self.expression(*target);
                if let Some(timing) = timing {
                    self.timing(*timing);
                }
            }
            Statement::Empty
            | Statement::Break
            | Statement::Continue
            | Statement::WaitFork
            | Statement::DisableFork => {}
        }
    }

    fn actions(&mut self, actions: super::AssertionActionBlock) {
        for branch in actions.pass.iter().chain(&actions.fail) {
            self.statement(*branch);
        }
    }

    fn temporal(&mut self, id: super::TemporalId) {
        use super::TemporalExprKind;
        if !self.temporals.insert(id) {
            return;
        }
        match &self.design.temporal(id).kind {
            TemporalExprKind::Invalid => {}
            TemporalExprKind::Simple { expression, .. } => self.expression(*expression),
            TemporalExprKind::SequenceConcat(elements) => {
                for element in elements {
                    self.temporal(element.sequence);
                }
            }
            TemporalExprKind::SequenceWithMatch {
                sequence,
                match_items,
                ..
            }
            | TemporalExprKind::FirstMatch {
                sequence,
                match_items,
            } => {
                self.temporal(*sequence);
                for item in match_items {
                    self.expression(*item);
                }
            }
            TemporalExprKind::Unary { operand, .. } => self.temporal(*operand),
            TemporalExprKind::Binary { left, right, .. } => {
                self.temporal(*left);
                self.temporal(*right);
            }
            TemporalExprKind::Clocking { timing, expression } => {
                self.timing(*timing);
                self.temporal(*expression);
            }
            TemporalExprKind::StrongWeak { sequence, .. } => self.temporal(*sequence),
            TemporalExprKind::LocalScope { body, .. } => self.temporal(*body),
            TemporalExprKind::Abort {
                condition,
                expression,
                ..
            }
            | TemporalExprKind::DisableIff {
                condition,
                expression,
            } => {
                self.expression(*condition);
                self.temporal(*expression);
            }
            TemporalExprKind::Conditional {
                condition,
                then_expr,
                else_expr,
            } => {
                self.expression(*condition);
                self.temporal(*then_expr);
                if let Some(other) = else_expr {
                    self.temporal(*other);
                }
            }
            TemporalExprKind::Case {
                subject,
                items,
                default,
            } => {
                self.expression(*subject);
                for item in items {
                    for value in &item.matches {
                        self.expression(*value);
                    }
                    self.temporal(item.body);
                }
                if let Some(other) = default {
                    self.temporal(*other);
                }
            }
        }
    }

    /// Visit selector expressions without treating the selected storage as written.
    fn lvalue_selectors(&mut self, target: &super::LValue) {
        use super::LValue;
        match target {
            LValue::Signal(_) | LValue::Variable(_) => {}
            LValue::Member { value, .. } => self.lvalue_selectors(value),
            LValue::ElementSelect { value, index } => {
                self.lvalue_selectors(value);
                self.expression(*index);
            }
            LValue::RangeSelect { value, selection } => {
                self.lvalue_selectors(value);
                self.expression(selection.left);
                self.expression(selection.right);
            }
            LValue::Concat(values) => {
                for value in values {
                    self.lvalue_selectors(value);
                }
            }
            LValue::StreamingConcat(stream) => {
                for element in &stream.streams {
                    self.lvalue_selectors(&element.operand);
                    self.stream_range(element.with.as_ref());
                }
            }
        }
    }

    fn stream_range(&mut self, range: Option<&super::StreamRange>) {
        match range {
            Some(super::StreamRange::Index(index)) => self.expression(*index),
            Some(super::StreamRange::Range(selection)) => {
                self.expression(selection.left);
                self.expression(selection.right);
            }
            None => {}
        }
    }

    fn expression(&mut self, id: super::ExprId) {
        use super::{CallArgument, ExprKind, SampledValueExpr, SamplingClock};
        if !self.expressions.insert(id) {
            return;
        }
        match &self.design.expression(id).kind {
            ExprKind::Update { target, .. } => {
                target.collect_signals(&mut self.signals);
                self.lvalue_selectors(target);
            }
            ExprKind::Assignment(assignment) => {
                assignment.target.collect_signals(&mut self.signals);
                self.lvalue_selectors(&assignment.target);
                self.expression(assignment.value);
                if let Some(timing) = assignment.timing {
                    self.timing(timing);
                }
            }
            ExprKind::Call { arguments, .. } => {
                for arg in arguments {
                    match arg {
                        CallArgument::Input(value) => self.expression(*value),
                        CallArgument::Output(Some(target))
                        | CallArgument::InOut(target)
                        | CallArgument::Ref(target)
                        | CallArgument::ConstRef(target) => self.lvalue_selectors(target),
                        CallArgument::Output(None) => {}
                    }
                }
            }
            ExprKind::Unary { operand, .. } | ExprKind::Member { value: operand, .. } => {
                self.expression(*operand)
            }
            ExprKind::Binary { left, right, .. } => {
                self.expression(*left);
                self.expression(*right);
            }
            ExprKind::Ternary {
                condition,
                when_true,
                when_false,
            } => {
                self.expression(*condition);
                self.expression(*when_true);
                self.expression(*when_false);
            }
            ExprKind::ElementSelect { value, index } => {
                self.expression(*value);
                self.expression(*index);
            }
            ExprKind::RangeSelect { value, selection } => {
                self.expression(*value);
                self.expression(selection.left);
                self.expression(selection.right);
            }
            ExprKind::Concat(values)
            | ExprKind::AssignmentPattern(values)
            | ExprKind::ArrayConstant(values) => {
                for value in values {
                    self.expression(*value);
                }
            }
            ExprKind::StreamingConcat(stream) => {
                for element in &stream.streams {
                    self.expression(element.operand);
                    self.stream_range(element.with.as_ref());
                }
            }
            ExprKind::Replication { count, value } => {
                self.expression(*count);
                self.expression(*value);
            }
            ExprKind::Inside { value, items } => {
                self.expression(*value);
                for id in items.iter().flat_map(|item| item.operands()) {
                    self.expression(id);
                }
            }
            ExprKind::Cast { value, .. } => self.expression(*value),
            ExprKind::IntegralCall { argument, .. } => self.expression(*argument),
            ExprKind::EnumStep {
                receiver, count, ..
            } => {
                self.expression(*receiver);
                if let Some(id) = count {
                    self.expression(*id);
                }
            }
            ExprKind::DiagnosticCall { arguments, .. } => {
                for argument in arguments {
                    self.expression(*argument);
                }
            }
            ExprKind::SampledValue(sampled) => match sampled {
                SampledValueExpr::Sampled { value } => self.expression(*value),
                SampledValueExpr::ValueChange { value, clock, .. } => {
                    self.expression(*value);
                    let SamplingClock::Resolved(clock) = clock;
                    self.timing(*clock);
                }
                SampledValueExpr::Past {
                    value,
                    ticks,
                    gate,
                    clock,
                } => {
                    self.expression(*value);
                    for value in ticks.iter().chain(gate) {
                        self.expression(*value);
                    }
                    let SamplingClock::Resolved(clock) = clock;
                    self.timing(*clock);
                }
            },
            ExprKind::Urandom
            | ExprKind::Time { .. }
            | ExprKind::LValueReference
            | ExprKind::Constant(_)
            | ExprKind::StringConstant(_)
            | ExprKind::Signal(_)
            | ExprKind::Variable(_) => {}
        }
    }

    fn timing(&mut self, id: super::TimingId) {
        use super::TimingControlKind;
        if !self.timings.insert(id) {
            return;
        }
        match &self.design.timing(id).kind {
            TimingControlKind::Invalid { child } => {
                if let Some(child) = child {
                    self.timing(*child);
                }
            }
            TimingControlKind::Delay(expr) | TimingControlKind::CycleDelay(expr) => {
                self.expression(*expr)
            }
            TimingControlKind::SignalEvent {
                expression, iff, ..
            } => {
                self.expression(*expression);
                if let Some(condition) = iff {
                    self.expression(*condition);
                }
            }
            TimingControlKind::EventList(events) => {
                for event in events {
                    self.timing(*event);
                }
            }
            TimingControlKind::RepeatedEvent { count, event } => {
                self.expression(*count);
                self.timing(*event);
            }
            TimingControlKind::Delay3 {
                rise,
                fall,
                turn_off,
            } => {
                self.expression(*rise);
                for value in fall.iter().chain(turn_off) {
                    self.expression(*value);
                }
            }
            TimingControlKind::BlockEventList(events) => {
                for event in events {
                    self.expression(event.target);
                }
            }
            TimingControlKind::ImplicitEvent { .. } | TimingControlKind::OneStepDelay => {}
        }
    }
}
