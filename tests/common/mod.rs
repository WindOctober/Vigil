#![allow(dead_code)]

use std::sync::atomic::{AtomicUsize, Ordering};
use vigil::ffi::CompileRequest;

/// Test-only construction of ordinary RTL compilation inputs.
pub struct Rtl {
    pub text: String,
    pub replacements: Vec<(String, String)>,
}
pub fn rtl(text: &str) -> Rtl {
    Rtl {
        text: text.into(),
        replacements: vec![],
    }
}
pub fn lfsr_environment() -> Rtl {
    rtl("")
}
pub fn lfsr_initial(design: &vigil::vir::Design) -> vigil::verification::InitialState {
    let case = vigil::case::Case::read(std::path::Path::new(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/benchmark/Liveness/cases/LIV-000422/case.json"
    )))
    .unwrap();
    case.initialization.resolve(design).unwrap()
}
pub fn progress_environment(members: &str, progress: bool) -> Rtl {
    let clock = if progress {
        "ClockProgress_M: assume property (@(posedge clk) s_nexttime 1'b1);"
    } else {
        ""
    };
    rtl(&format!("{clock}\n{members}"))
}
pub fn source_request(request: &CompileRequest, source: &Rtl) -> CompileRequest {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let mut request = request.clone();
    let top = request.top_modules.first().unwrap();
    let original = std::path::Path::new(&request.source_files[0]);
    let mut text = std::fs::read_to_string(original).unwrap();
    for (from, to) in &source.replacements {
        text = text.replace(from, to);
    }
    let start = text.find(&format!("module {top}")).unwrap();
    let end = start + text[start..].find("endmodule").unwrap();
    text.insert_str(end, &format!("\n{}\n", source.text));
    let directory = std::env::temp_dir().join(format!(
        "vigil-rtl-input-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir(&directory).unwrap();
    let path = directory.join("design.sv");
    std::fs::write(&path, text).unwrap();
    request
        .include_dirs
        .push(original.parent().unwrap().to_string_lossy().into_owned());
    request.source_files[0] = path.to_string_lossy().into_owned();
    request
}
pub fn lower(
    request: &CompileRequest,
    model: &str,
    path: &str,
    source: Option<&Rtl>,
) -> Result<vigil::frontend::LoweredModel, vigil::frontend::FrontendError> {
    let request = source
        .map(|source| source_request(request, source))
        .unwrap_or_else(|| request.clone());
    vigil::frontend::lower_with_model(&request, model, path)
}

/// Regression-only certificate synthesis; never provided to the online proof agent.
pub fn lfsr_model() -> &'static str {
    static MODEL: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    MODEL.get_or_init(|| {
        let mut text = r#"(* vig_scope = "prim_lfsr", vig_target = "ReturnToOne_A" *)
module LfsrAbstraction;
    (* vig_require *)
    property Configuration;
        LfsrDw == 8 && 64'(LfsrType) == 64'("GAL_XOR") &&
        DefaultSeedLocal == 8'h01 && CustomCoeffs == '0 &&
        LFSR_COEFFS[LfsrDw-LUT_OFF][LfsrDw-1:0] == 8'hb8;
    endproperty

    (* vig_node, vig_initial *)
    property Zero;
        lfsr_q === '0;
    endproperty

    (* vig_node, vig_initial *)
    property Seed;
        lfsr_q === DefaultSeedLocal;
    endproperty

    (* vig_node, vig_initial *)
    property Orbit;
        !$isunknown(lfsr_q) && lfsr_q != '0 && lfsr_q != DefaultSeedLocal;
    endproperty

    // Stuttering is retained: only an actual RTL clock event updates storage.
    (* vig_edge, vig_from = "Zero", vig_to = "Zero", vig_transitions = "T0" *)
    property WaitForRecovery;
        1'b1;
    endproperty

    (* vig_edge, vig_from = "Zero", vig_to = "Seed", vig_transitions = "T0" *)
    property RecoverLockup;
        1'b1;
    endproperty

    (* vig_edge, vig_from = "Seed", vig_to = "Seed", vig_transitions = "T0" *)
    property StaySeed;
        1'b1;
    endproperty

    (* vig_edge, vig_from = "Seed", vig_to = "Orbit", vig_transitions = "T0" *)
    property LeaveSeed;
        1'b1;
    endproperty

    (* vig_edge, vig_from = "Orbit", vig_to = "Seed", vig_transitions = "T0" *)
    property ReturnSeed;
        1'b1;
    endproperty

    (* vig_edge, vig_from = "Orbit", vig_to = "Orbit", vig_transitions = "T0" *)
    property AdvanceOrWait;
        1'b1;
    endproperty

"#.to_owned();
        text.push_str("    function automatic logic [7:0] orbit_rank(input logic [7:0] q);\n        case (q)\n");
        for start in 0..=255u8 {
            let mut q = start;
            let mut distance = 0u8;
            while q != 1 {
                q = if q == 0 { 1 } else { (q >> 1) ^ if q & 1 != 0 { 0xb8 } else { 0 } };
                distance = distance.checked_add(1).expect("finite regression recurrence");
            }
            text.push_str(&format!("            8'h{start:02x}: return 8'd{distance};\n"));
        }
        text.push_str("            default: return 'x;\n        endcase\n    endfunction\n");
        text.push_str(r#"    // Every target-clock event exits Zero; internal steps only stutter.
    (* vig_rank, vig_region = "Zero" *)
    property RecoverRank;
        1'b1;
    endproperty

    // r(q) = min { n >= 0 : F^n(q) = 1 }, for the fixed 8-bit configuration.
    // F(0) = 1; otherwise F(q) = (q >> 1) ^ ((q & 1) ? 8'hb8 : 0).
    // The function explicitly lists this finite distance, not an algebraic closed form.
    // Internal Orbit clock steps decrease r; waiting preserves it; exits are exempt.
    (* vig_rank, vig_region = "Orbit" *)
    property OrbitRank;
        orbit_rank(lfsr_q);
    endproperty
endmodule
"#);
        text
    })
}
