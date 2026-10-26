use super::{
    Expr, ExprId, Process, ProcessId, Property, PropertyId, Signal, SignalId, Statement,
    StatementId, TemporalExpr, TemporalId, TimingControl, TimingId,
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Design {
    pub name: String,
    pub signals: Vec<Signal>,
    pub timings: Vec<TimingControl>,
    pub expressions: Vec<Expr>,
    pub statements: Vec<Statement>,
    pub temporals: Vec<TemporalExpr>,
    pub processes: Vec<Process>,
    pub properties: Vec<Property>,
}

impl Design {
    pub fn new(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            signals: Vec::new(),
            timings: Vec::new(),
            expressions: Vec::new(),
            statements: Vec::new(),
            temporals: Vec::new(),
            processes: Vec::new(),
            properties: Vec::new(),
        }
    }

    pub fn add_signal(&mut self, mut signal: Signal) -> SignalId {
        signal.id = SignalId(self.signals.len() as u32);
        let id = signal.id;
        self.signals.push(signal);
        id
    }

    pub fn add_timing(&mut self, timing: TimingControl) -> TimingId {
        let id = TimingId(u32::try_from(self.timings.len()).expect("timing arena exceeds u32"));
        self.timings.push(timing);
        id
    }

    pub fn add_expr(&mut self, expression: Expr) -> ExprId {
        let id = ExprId(self.expressions.len() as u32);
        self.expressions.push(expression);
        id
    }

    pub fn add_statement(&mut self, statement: Statement) -> StatementId {
        let id = StatementId(self.statements.len() as u32);
        self.statements.push(statement);
        id
    }

    pub fn add_temporal(&mut self, expression: TemporalExpr) -> TemporalId {
        let id = TemporalId(self.temporals.len() as u32);
        self.temporals.push(expression);
        id
    }

    pub fn add_process(&mut self, mut process: Process) -> ProcessId {
        process.id = ProcessId(self.processes.len() as u32);
        let id = process.id;
        self.processes.push(process);
        id
    }

    pub fn add_property(&mut self, mut property: Property) -> PropertyId {
        property.id = PropertyId(self.properties.len() as u32);
        let id = property.id;
        self.properties.push(property);
        id
    }

    pub fn expression(&self, id: ExprId) -> &Expr {
        &self.expressions[id.0 as usize]
    }

    pub fn statement(&self, id: StatementId) -> &Statement {
        &self.statements[id.0 as usize]
    }

    pub fn temporal(&self, id: TemporalId) -> &TemporalExpr {
        &self.temporals[id.0 as usize]
    }

    pub fn timing(&self, id: TimingId) -> &TimingControl {
        &self.timings[id.0 as usize]
    }
}
