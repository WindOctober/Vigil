macro_rules! id_type {
    ($name:ident) => {
        #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
        pub struct $name(pub u32);
    };
}

id_type!(SignalId);
id_type!(TimingId);
id_type!(ExprId);
id_type!(StatementId);
id_type!(TemporalId);
id_type!(PropertyId);
id_type!(ProcessId);
id_type!(ScopeId);
id_type!(ModuleId);
id_type!(PackageId);
id_type!(InstanceId);
id_type!(FunctionId);
id_type!(VariableId);
id_type!(ContinuousAssignId);
