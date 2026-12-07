#[cxx::bridge(namespace = "vigil::frontend")]
pub(crate) mod bridge {
    #[derive(Clone)]
    struct CompileRequest {
        /// Slang compatibility for hierarchical references in constant expressions.
        allow_hierarchical_const: bool,
        source_files: Vec<String>,
        include_dirs: Vec<String>,
        defines: Vec<String>,
        top_modules: Vec<String>,
        /// Top-level parameter assignments, forwarded to Slang's -G option.
        parameters: Vec<String>,
    }

    struct FrontendResult {
        ok: bool,
        slang_version: String,
        top_instance_count: u32,
        diagnostics: Vec<String>,
    }

    // Session-local handles are one-based; zero denotes an absent child.
    // They are not VIR IDs and never escape the lowering implementation.
    struct AstSource {
        file: String,
        start: u32,
        end: u32,
    }
    struct AstModelEntry {
        has_dependencies: bool,
        dependencies: String,
        implication: bool,
        region: String,
        on: String,
        name: String,
        from: String,
        to: String,
        transitions: String,
        role: String,
        initial: bool,
        precheck_seconds: u32,
        expr: u32,
        source: AstSource,
    }
    struct AstGhost {
        step: String,
        symbol: u32,
    }
    struct AstObservation {
        kind: String,
        target: String,
        symbol: u32,
    }
    struct AstModel {
        dependencies: String,
        smt_seconds: u32,
        inspect_smt: bool,
        ghosts: Vec<AstGhost>,
        observations: Vec<AstObservation>,
        functions: Vec<u32>,
        name: String,
        target: String,
        clause: String,
        prefix_trace: String,
        has_prefix_trace: bool,
        cycle_trace: String,
        prefix: String,
        cycle: String,
        recurrent: String,
        scope: u32,
        entries: Vec<AstModelEntry>,
    }
    struct AstType {
        kind: String,
        width: u32,
        is_signed: bool,
        four_state: bool,
        element: u32,
        left: i32,
        right: i32,
        fields: Vec<AstRecordField>,
    }
    struct AstRecordField {
        name: String,
        offset: u32,
        ty: u32,
    }
    struct AstConstant {
        kind: String,
        width: u32,
        value: Vec<u64>,
        x: Vec<u64>,
        z: Vec<u64>,
        bytes: Vec<u8>,
        elements: Vec<u32>,
    }
    struct AstSymbol {
        kind: String,
        name: String,
        source: AstSource,
        owner: u32,
        ty: u32,
        initializer: u32,
        constant: u32,
        body: u32,
        definition: u32,
        return_variable: u32,
        members: Vec<u32>,
        arguments: Vec<u32>,
        ports: Vec<AstPort>,
        direction: String,
        net_kind: String,
        automatic: bool,
        is_const: bool,
        is_local: bool,
        inactive: bool,
        assertion: bool,
        timing: u32,
        assertion_defaults: AstAssertionDefaults,
    }
    #[derive(Clone, Copy, Default)]
    struct AstAssertionDefaults {
        clock: u32,
        disable: u32,
    }
    struct AstPort {
        symbol: u32,
        value: u32,
        target: u32,
    }
    struct AstExpr {
        kind: String,
        op: String,
        source: AstSource,
        ty: u32,
        a: u32,
        b: u32,
        c: u32,
        symbol: u32,
        field_index: u32,
        timing: u32,
        args: Vec<u32>,
        constant: u32,
        flag: bool,
        time_unit: i8,
        slice_size: u64,
        streams: Vec<AstStream>,
    }
    struct AstStream {
        operand: u32,
        selection: String,
        left: u32,
        right: u32,
    }
    struct AstCaseItem {
        matches: Vec<u32>,
        body: u32,
    }
    struct AstStatement {
        leading_clock: u32,
        assertion_label: String,
        requires_capture: bool,
        omit_observer: bool,
        readonly_observer: bool,
        kind: String,
        op: String,
        check: String,
        source: AstSource,
        expr: u32,
        body: u32,
        other: u32,
        symbol: u32,
        timing: u32,
        temporal: u32,
        items: Vec<u32>,
        loop_values: Vec<u32>,
        steps: Vec<u32>,
        cases: Vec<AstCaseItem>,
        deferred: bool,
        final_deferred: bool,
    }
    struct AstTiming {
        kind: String,
        edge: String,
        sensitivity_known: bool,
        a: u32,
        b: u32,
        items: Vec<u32>,
        source: AstSource,
    }
    struct AstRange {
        present: bool,
        min: u32,
        max: u32,
        unbounded: bool,
    }
    struct AstSequenceElement {
        delay: AstRange,
        sequence: u32,
    }
    struct AstTemporal {
        kind: String,
        op: String,
        source: AstSource,
        a: u32,
        b: u32,
        expr: u32,
        timing: u32,
        range: AstRange,
        repetition: String,
        elements: Vec<AstSequenceElement>,
        local_vars: Vec<u32>,
        match_items: Vec<u32>,
    }
    struct AstTemporalLemma {
        name: String,
        scope: u32,
        temporal: u32,
        source: AstSource,
    }

    unsafe extern "C++" {
        include!("slang_facade.h");

        fn compile(request: &CompileRequest) -> Result<FrontendResult>;
        include!("slang_session.h");
        type ParsedRtl;
        fn parse_rtl(request: &CompileRequest) -> Result<UniquePtr<ParsedRtl>>;
        fn open_parsed_session(
            rtl: &ParsedRtl,
            source: &str,
            path: &str,
            startup: &str,
            lemmas_source: &str,
            lemmas_path: &str,
        ) -> Result<UniquePtr<SlangSession>>;
        type SlangSession;
        fn model(self: Pin<&mut SlangSession>) -> Result<AstModel>;
        fn startup(self: Pin<&mut SlangSession>) -> Result<AstModel>;
        fn temporal_lemmas(self: Pin<&mut SlangSession>) -> Result<Vec<AstTemporalLemma>>;
        fn status(self: &SlangSession) -> FrontendResult;
        fn roots(
            self: Pin<&mut SlangSession>,
            project: bool,
            targets: &[String],
        ) -> Result<Vec<u32>>;
        fn symbol(self: Pin<&mut SlangSession>, id: u32) -> Result<AstSymbol>;
        fn type_info(self: Pin<&mut SlangSession>, id: u32) -> Result<AstType>;
        fn constant(self: Pin<&mut SlangSession>, id: u32) -> Result<AstConstant>;
        fn expression(self: Pin<&mut SlangSession>, id: u32) -> Result<AstExpr>;
        fn statement(self: Pin<&mut SlangSession>, id: u32) -> Result<AstStatement>;
        fn timing(self: Pin<&mut SlangSession>, id: u32) -> Result<AstTiming>;
        fn temporal(self: Pin<&mut SlangSession>, id: u32) -> Result<AstTemporal>;
    }
}

pub use bridge::{CompileRequest, FrontendResult};

pub fn compile(request: &CompileRequest) -> Result<FrontendResult, cxx::Exception> {
    bridge::compile(request)
}

// ParsedRtl has no thread-affine data. Every access to its Driver (including
// teardown of the session's Compilation and temporary buffers) is under the
// native lease. SlangSession itself is deliberately neither Send nor Sync.
unsafe impl Send for bridge::ParsedRtl {}
unsafe impl Sync for bridge::ParsedRtl {}
