use std::env;
use std::path::{Path, PathBuf};

fn require(path: &Path, description: &str) {
    if !path.exists() {
        panic!(
            "missing {description} at {}; set SLANG_ROOT to a Slang v12 installation",
            path.display()
        );
    }
}

fn main() {
    let manifest = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap());
    let slang_root = env::var_os("SLANG_ROOT")
        .map(PathBuf::from)
        .unwrap_or_else(|| manifest.join("tools/slang-v12.0"));
    let include_dir = slang_root.join("include");
    let lib_dir = slang_root.join("lib");

    require(
        &include_dir.join("slang/driver/Driver.h"),
        "Slang C++ headers",
    );
    require(&lib_dir, "Slang library directory");

    let library = [
        ("slang-compiler", "dylib"),
        ("slang-compiler", "static"),
        ("svlang", "dylib"),
        ("svlang", "static"),
    ]
    .into_iter()
    .find(|(name, kind)| {
        let candidates = match *kind {
            "dylib" => [
                lib_dir.join(format!("lib{name}.so")),
                lib_dir.join(format!("lib{name}.dylib")),
                lib_dir.join(format!("{name}.dll")),
            ],
            "static" => [
                lib_dir.join(format!("lib{name}.a")),
                lib_dir.join(format!("{name}.lib")),
                lib_dir.join(format!("lib{name}.lib")),
            ],
            _ => unreachable!(),
        };
        candidates.iter().any(|path| path.is_file())
    })
    .unwrap_or_else(|| {
        panic!(
            "no Slang library found under {}; expected libslang-compiler or libsvlang",
            lib_dir.display()
        )
    });

    let mut bridge = cxx_build::bridge("src/ffi.rs");
    bridge
        .file("cpp/slang_facade.cpp")
        .include("cpp")
        .include(&include_dir)
        .flag_if_supported("-std=c++20")
        .flag_if_supported("-Wall")
        .flag_if_supported("-Wextra")
        .flag_if_supported("-Wpedantic")
        .compile("vigil-slang-facade");

    println!("cargo:rustc-link-search=native={}", lib_dir.display());
    println!("cargo:rustc-link-lib={}={}", library.1, library.0);
    println!("cargo:rustc-link-lib=pthread");
    println!("cargo:rustc-link-lib=dl");
    if library.1 == "dylib" {
        println!("cargo:rustc-link-arg=-Wl,-rpath,{}", lib_dir.display());
    }

    println!("cargo:rerun-if-env-changed=SLANG_ROOT");
    println!("cargo:rerun-if-changed=src/ffi.rs");
    println!("cargo:rerun-if-changed=cpp/slang_facade.h");
    println!("cargo:rerun-if-changed=cpp/slang_facade.cpp");
}
