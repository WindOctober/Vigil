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
        .unwrap_or_else(|| manifest.join("tools/slang-v12.0"))
        .canonicalize()
        .expect("set SLANG_ROOT to an installed Slang v12.0 Release package");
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
}
