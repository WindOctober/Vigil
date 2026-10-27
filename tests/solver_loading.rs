//! ABI isolation must hold before main(), including indirect SDK dependencies.
#![cfg(target_os = "linux")]

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;
use std::process::Command;

use vigil::solver::{Backend, Config, ModelValue, Portfolio, Query, Status};
use vigil::symbolic::formula::Formula;

struct ConflictingLibraries(PathBuf);

impl ConflictingLibraries {
    fn new() -> Self {
        let path =
            std::env::temp_dir().join(format!("vigil-loader-conflict-{}", std::process::id()));
        fs::create_dir(&path).unwrap();
        // Invalid ELF files make accidental loading deterministic, without
        // requiring another solver installation or depending on an ABI crash.
        for library in [
            "libbitwuzla.so.0",
            "libcvc5.so.1",
            "libz3.so.5.3",
            "libbitwuzlabb.so",
            "libbitwuzlabv.so",
            "libbitwuzlals.so",
            "libpoly.so.0",
            "libpolyxx.so.0",
            "libgmp.so.10",
            "libmpfr.so.6",
        ] {
            fs::write(path.join(library), b"incompatible SDK library\n").unwrap();
        }
        Self(path)
    }
}

impl Drop for ConflictingLibraries {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn conflicting_library_path_cannot_replace_solver_sdks_or_their_dependencies() {
    let libraries = ConflictingLibraries::new();
    let binary = env!("CARGO_BIN_EXE_vigil");
    let startup = Command::new(binary)
        .arg("--help")
        .env("LD_LIBRARY_PATH", &libraries.0)
        .output()
        .unwrap();
    assert!(
        startup.status.success(),
        "{}",
        String::from_utf8_lossy(&startup.stderr)
    );

    // A wrapper changes only the child environment, leaving parallel tests alone.
    let quoted_binary = binary.replace('\'', "'\\''");
    let quoted_path = libraries.0.to_str().unwrap().replace('\'', "'\\''");
    let wrapper = libraries.0.join("worker");
    fs::write(
        &wrapper,
        format!(
            "#!/bin/sh\nexport LD_LIBRARY_PATH='{quoted_path}'\nexec '{quoted_binary}' \"$@\"\n"
        ),
    )
    .unwrap();
    fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o700)).unwrap();

    let mut formula = Formula::default();
    let x = formula.input("x".into(), 8);
    let value = formula.bits(8, 173);
    let equal = formula.eq(x.clone(), value);
    let not_equal = formula.not(equal.clone());
    for (backend, version) in [
        (Backend::Bitwuzla, "0.9.1"),
        (Backend::Cvc5, "1.4.2"),
        (Backend::Z3, "5.3.2"),
    ] {
        let mut config = Config::new(&wrapper);
        config.backends = vec![backend];
        let solver = Portfolio::new(config).unwrap();
        let sat = solver
            .check(&Query::new(std::slice::from_ref(&equal), std::slice::from_ref(&x)).unwrap())
            .unwrap();
        assert_eq!(sat.status, Status::Sat, "{sat:?}");
        assert_eq!(sat.model, vec![ModelValue::Bits("10101101".into())]);
        assert!(sat.attempts[0].version.contains(version), "{sat:?}");
        let unsat = solver
            .check(&Query::new(&[equal.clone(), not_equal.clone()], &[]).unwrap())
            .unwrap();
        assert_eq!(unsat.status, Status::Unsat, "{unsat:?}");
    }
}
