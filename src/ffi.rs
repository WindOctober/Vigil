#[cxx::bridge(namespace = "vigil::frontend")]
mod bridge {
    struct CompileRequest {
        source_files: Vec<String>,
        include_dirs: Vec<String>,
        defines: Vec<String>,
        top_modules: Vec<String>,
    }

    struct FrontendResult {
        ok: bool,
        slang_version: String,
        top_instance_count: u32,
        diagnostics: Vec<String>,
    }

    unsafe extern "C++" {
        include!("slang_facade.h");

        fn compile(request: &CompileRequest) -> Result<FrontendResult>;
    }
}

pub use bridge::{CompileRequest, FrontendResult};

pub fn compile(request: &CompileRequest) -> Result<FrontendResult, cxx::Exception> {
    bridge::compile(request)
}
