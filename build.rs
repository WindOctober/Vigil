use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn lines(directory: &Path, name: &str) -> Vec<String> {
    fs::read_to_string(directory.join(name))
        .unwrap_or_else(|error| panic!("cannot read Slang build metadata {name}: {error}"))
        .lines()
        .filter(|line| !line.is_empty())
        .map(str::to_owned)
        .collect()
}

fn main() {
    let manifest = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap());
    let slang_root = env::var_os("SLANG_ROOT")
        .map(PathBuf::from)
        .unwrap_or_else(|| manifest.join("tools/slang-master"))
        .canonicalize()
        .expect("set SLANG_ROOT to the pinned Slang master Release installation");
    let config = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("slang-config");
    let package = slang_root.join("lib/cmake/slang");
    let output = Command::new("cmake")
        .arg("-S")
        .arg(manifest.join("cpp/slang_config"))
        .arg("-B")
        .arg(&config)
        .args(["-G", "Unix Makefiles", "-DCMAKE_BUILD_TYPE=Release"])
        .arg(format!("-DVIGIL_SLANG_ROOT={}", slang_root.display()))
        // Override any cached package selection when SLANG_ROOT changes.
        .arg(format!("-Dslang_DIR={}", package.display()))
        .output()
        .expect("CMake 3.28+ is required to read the Slang package configuration");
    assert!(
        output.status.success(),
        "Slang Release ABI configuration failed:\n{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let mut bridge = cxx_build::bridge("src/ffi.rs");
    bridge.files([
        "cpp/slang_facade.cpp",
        "cpp/slang_session.cpp",
        "cpp/slang_model.cpp",
    ]);
    bridge.include("cpp").std("c++20");
    for include in lines(&config, "includes.txt") {
        bridge.include(include);
    }
    for definition in lines(&config, "definitions.txt") {
        let (name, value) = definition
            .split_once('=')
            .map_or((definition.as_str(), None), |(name, value)| {
                (name, Some(value))
            });
        assert_ne!(name, "SLANG_DEBUG", "Slang package selected a Debug ABI");
        bridge.define(name, value);
    }
    for option in lines(&config, "options.txt") {
        bridge.flag(option);
    }
    bridge
        .flag_if_supported("-Wall")
        .flag_if_supported("-Wextra")
        .flag_if_supported("-Wpedantic")
        .compile("vigil-slang-facade");

    for link in lines(&config, "links.txt") {
        let (kind, value) = link.split_once('|').expect("invalid Slang link metadata");
        if kind == "system" {
            println!("cargo:rustc-link-lib={value}");
            continue;
        }
        let library = Path::new(value);
        let directory = library.parent().unwrap();
        let filename = library.file_name().unwrap().to_str().unwrap();
        println!("cargo:rustc-link-search=native={}", directory.display());
        // Use the imported Release artifact, not a potentially ambiguous symlink.
        println!("cargo:rustc-link-lib={kind}:+verbatim={filename}");
        if kind == "dylib" {
            println!("cargo:rustc-link-arg=-Wl,-rpath,{}", directory.display());
        }
        println!("cargo:rerun-if-changed={value}");
    }
    println!("cargo:rerun-if-env-changed=SLANG_ROOT");
    println!("cargo:rerun-if-changed={}", package.display());
    println!(
        "cargo:rerun-if-changed={}",
        slang_root.join("include/slang").display()
    );
    println!("cargo:rerun-if-changed=src/ffi.rs");
    println!("cargo:rerun-if-changed=cpp");
    build_solvers(&manifest);
}

fn build_solvers(manifest: &Path) {
    let root = env::var_os("VIGIL_SOLVER_ROOT")
        .map(PathBuf::from)
        .unwrap_or_else(|| manifest.join(".envs/solvers"))
        .canonicalize()
        .expect("run bash scripts/install-solvers.sh or set VIGIL_SOLVER_ROOT");
    let bitwuzla = root.join("bitwuzla-0.9.1/install");
    let cvc5 = root.join("cvc5-1.4.2/cvc5-Linux-x86_64-shared");
    let z3 = root.join("z3-5.3.2/z3");
    for sdk in [&bitwuzla, &cvc5, &z3] {
        assert!(
            sdk.join("include").is_dir(),
            "missing native solver SDK {}; run bash scripts/install-solvers.sh",
            sdk.display()
        );
        println!("cargo:rerun-if-changed={}", sdk.join("include").display());
        println!("cargo:rerun-if-changed={}", sdk.join("lib").display());
    }
    cxx_build::bridge("src/solver/native.rs")
        .file("cpp/solver_facade.cpp")
        .include("cpp")
        .include(bitwuzla.join("include"))
        .include(cvc5.join("include"))
        .include(z3.join("include"))
        .std("c++20")
        .flag_if_supported("-Wall")
        .flag_if_supported("-Wextra")
        .compile("vigil-native-solvers");
    for sdk in [&bitwuzla, &cvc5, &z3] {
        let lib = sdk.join("lib");
        println!("cargo:rustc-link-search=native={}", lib.display());
        println!("cargo:rustc-link-arg=-Wl,-rpath,{}", lib.display());
    }
    for lib in ["bitwuzla", "cvc5", "z3"] {
        println!("cargo:rustc-link-lib=dylib={lib}");
    }
    // Linux DT_RPATH precedes LD_LIBRARY_PATH. SDK DSOs have their own RUNPATH,
    // so also make their bundled dependencies direct executable dependencies:
    // otherwise those indirect lookups could still select an incompatible SDK.
    println!("cargo:rustc-link-arg=-Wl,--disable-new-dtags");
    println!("cargo:rustc-link-arg=-Wl,--push-state,--no-as-needed");
    for (sdk, libraries) in [
        (&bitwuzla, &["bitwuzlabb", "bitwuzlabv", "bitwuzlals"][..]),
        (&cvc5, &["poly", "polyxx", "gmp", "mpfr"][..]),
    ] {
        for library in libraries {
            assert!(
                sdk.join(format!("lib/lib{library}.so")).is_file(),
                "missing solver runtime dependency {library}"
            );
            println!("cargo:rustc-link-arg=-l{library}");
        }
    }
    println!("cargo:rustc-link-arg=-Wl,--pop-state");
    println!("cargo:rerun-if-env-changed=VIGIL_SOLVER_ROOT");
    println!("cargo:rerun-if-changed=src/solver/native.rs");
}
