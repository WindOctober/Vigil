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
    /// Collect syntactic assignment targets, including branches and spawned blocks.
    /// This does not determine reachability or scheduling.
    pub fn writes(&self, design: &super::Design) -> Vec<SignalId> {
        fn visit(id: StatementId, design: &super::Design, writes: &mut Vec<SignalId>) {
            match design.statement(id) {
                Statement::Block { statements, .. } => {
                    for item in statements {
                        visit(*item, design, writes);
                    }
                }
                Statement::Timed { statement, .. } | Statement::Wait { statement, .. } => {
                    visit(*statement, design, writes);
                }
                Statement::Assign { target, .. } => target.collect_signals(writes),
                Statement::If {
                    then_branch,
                    else_branch,
                    ..
                } => {
                    visit(*then_branch, design, writes);
                    if let Some(branch) = else_branch {
                        visit(*branch, design, writes);
                    }
                }
                Statement::Case { items, default, .. } => {
                    for item in items {
                        visit(item.body, design, writes);
                    }
                    if let Some(branch) = default {
                        visit(*branch, design, writes);
                    }
                }
                Statement::WaitOrder { pass, fail, .. } => {
                    for branch in pass.iter().chain(fail) {
                        visit(*branch, design, writes);
                    }
                }
                Statement::Empty
                | Statement::WaitFork
                | Statement::DisableFork
                | Statement::EventTrigger { .. }
                | Statement::Assume(_)
                | Statement::Assert(_) => {}
            }
        }

        let mut writes = Vec::new();
        visit(self.body, design, &mut writes);
        writes.sort_unstable();
        writes.dedup();
        writes
    }
}
