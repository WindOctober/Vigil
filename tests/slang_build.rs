//! Exercise the real CMake selection gate using controlled package metadata.
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_ID: AtomicU64 = AtomicU64::new(0);

struct Package(PathBuf);

impl Package {
    fn new(release: bool) -> Self {
        let root = std::env::temp_dir().join(format!(
            "vigil-slang-package-{}-{}",
            std::process::id(),
            NEXT_ID.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&root).unwrap();
        let package = root.join("lib/cmake/slang");
        fs::create_dir_all(&package).unwrap();
        fs::create_dir(root.join("include")).unwrap();
        // Placeholder artifacts: these tests configure metadata, never link them.
        fs::write(root.join("lib/debug.a"), []).unwrap();
        fs::write(root.join("lib/release.a"), []).unwrap();
        fs::write(package.join("slangConfigVersion.cmake"),
            "set(PACKAGE_VERSION 12.0.0)\nset(PACKAGE_VERSION_COMPATIBLE TRUE)\nset(PACKAGE_VERSION_EXACT TRUE)\n").unwrap();
        let configs = if release { "DEBUG;RELEASE" } else { "DEBUG" };
        fs::write(
            package.join("slangConfig.cmake"),
            format!(
                r#"
get_filename_component(prefix "${{CMAKE_CURRENT_LIST_DIR}}/../../.." ABSOLUTE)
add_library(slang::slang STATIC IMPORTED)
set_target_properties(slang::slang PROPERTIES
    IMPORTED_CONFIGURATIONS "{configs}"
    IMPORTED_LOCATION_DEBUG "${{prefix}}/lib/debug.a"
    IMPORTED_LOCATION_RELEASE "${{prefix}}/lib/release.a"
    INTERFACE_COMPILE_DEFINITIONS "$<$<CONFIG:Debug>:SLANG_DEBUG>;SLANG_USE_THREADS"
    INTERFACE_INCLUDE_DIRECTORIES "${{prefix}}/include"
    INTERFACE_LINK_LIBRARIES "-lpthread")
"#
            ),
        )
        .unwrap();
        Self(root)
    }

    fn configure(&self, profile: &str) -> Output {
        Command::new("cmake")
            .arg("-S")
            .arg(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("cpp/slang_config"))
            .arg("-B")
            .arg(self.0.join("build"))
            .args(["-G", "Unix Makefiles"])
            .arg(format!("-DCMAKE_BUILD_TYPE={profile}"))
            .arg(format!("-DVIGIL_SLANG_ROOT={}", self.0.display()))
            .arg(format!(
                "-Dslang_DIR={}",
                self.0.join("lib/cmake/slang").display()
            ))
            .output()
            .unwrap()
    }
}

impl Drop for Package {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn debug_only_slang_is_rejected_instead_of_falling_back() {
    let package = Package::new(false);
    let result = package.configure("Release");
    assert!(!result.status.success());
    assert!(
        String::from_utf8_lossy(&result.stderr).contains("installed Release Slang library"),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}

#[test]
fn mixed_installations_select_release_artifacts_and_usage_requirements() {
    let package = Package::new(true);
    let result = package.configure("Release");
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let definitions = fs::read_to_string(package.0.join("build/definitions.txt")).unwrap();
    assert!(definitions.contains("SLANG_USE_THREADS"));
    assert!(!definitions.contains("SLANG_DEBUG"));
    let links = fs::read_to_string(package.0.join("build/links.txt")).unwrap();
    assert!(links.contains("/lib/release.a") && links.contains("system|pthread"));
    assert!(!links.contains("debug.a"));
    let result = package.configure("Debug");
    assert!(!result.status.success());
    assert!(String::from_utf8_lossy(&result.stderr).contains("requires the Release Slang ABI"));
}
