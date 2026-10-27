use std::time::{Duration, Instant};

use vigil::solver::{Backend, Config, ModelValue, Portfolio, Query, Status};
use vigil::symbolic::formula::Formula;

fn config() -> Config {
    Config::new(env!("CARGO_BIN_EXE_vigil"))
}

#[test]
fn every_native_backend_returns_exact_wide_models() {
    let mut f = Formula::default();
    let value = f.input("wide".into(), 129);
    let mask = f.input("mask".into(), 129);
    let payload = f.bits(129, 0x123456789abcdef0);
    let special = f.ones(129);
    let p = f.eq(value.clone(), payload);
    let s = f.eq(mask.clone(), special);
    let query = Query::new(&[p.clone(), s], &[value.clone(), mask, p.clone()]).unwrap();
    for (backend, version) in [
        (Backend::Bitwuzla, "0.9.1"),
        (Backend::Cvc5, "1.4.2"),
        (Backend::Z3, "5.3.2"),
    ] {
        let mut config = config();
        config.backends = vec![backend];
        let solver = Portfolio::new(config).unwrap();
        let answer = solver.check(&query).unwrap();
        assert_eq!(answer.status, Status::Sat, "{answer:?}");
        assert!(answer.attempts[0].version.contains(version), "{answer:?}");
        assert_eq!(
            answer.model,
            vec![
                ModelValue::Bits(format!("{:0129b}", 0x123456789abcdef0u64)),
                ModelValue::Bits("1".repeat(129)),
                ModelValue::Bool(true),
            ]
        );
        let not_p = f.not(p.clone());
        let impossible = Query::new(&[p.clone(), not_p], std::slice::from_ref(&value)).unwrap();
        let answer = solver.check(&impossible).unwrap();
        assert_eq!(answer.status, Status::Unsat, "{answer:?}");
        assert!(answer.model.is_empty());
    }
}

#[test]
fn nonboolean_assertions_and_malformed_worker_requests_are_rejected() {
    use std::io::Write;
    use std::process::{Command, Stdio};
    let mut f = Formula::default();
    let bits = f.bits(4, 0);
    assert!(Query::new(&[bits], &[]).is_err());
    let mut worker = Command::new(env!("CARGO_BIN_EXE_vigil"))
        .args(["--solver-worker", "z3"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    worker
        .stdin
        .take()
        .unwrap()
        .write_all(b"not a query")
        .unwrap();
    let output = worker.wait_with_output().unwrap();
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
}

#[cfg(unix)]
mod cancellation {
    use super::*;
    use std::os::unix::fs::PermissionsExt;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    struct Wrapper(PathBuf);
    impl Wrapper {
        fn new(body: &str) -> Self {
            static NEXT: AtomicU64 = AtomicU64::new(0);
            let path = std::env::temp_dir().join(format!(
                "vigil-solver-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            std::fs::write(&path, format!("#!/bin/sh\n{body}\n")).unwrap();
            std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o700)).unwrap();
            Self(path)
        }
    }
    impl Drop for Wrapper {
        fn drop(&mut self) {
            let _ = std::fs::remove_file(&self.0);
        }
    }
    fn assert_reaped(answer: &vigil::solver::Answer) {
        for attempt in &answer.attempts {
            let pid = attempt.pid.unwrap();
            // A reaped worker no longer exists, including as a zombie.
            assert_eq!(
                unsafe { libc::kill(pid as libc::pid_t, 0) },
                -1,
                "{attempt:?}"
            );
            assert_eq!(
                std::io::Error::last_os_error().raw_os_error(),
                Some(libc::ESRCH)
            );
        }
    }
    fn query() -> Query {
        Query::new(&[], &[]).unwrap()
    }

    #[test]
    fn first_native_answer_cancels_and_reaps_slow_peers() {
        let worker = env!("CARGO_BIN_EXE_vigil").replace('\'', "'\\''");
        let wrapper = Wrapper::new(&format!(
            "if [ \"$2\" = bitwuzla ]; then exec '{worker}' \"$@\"; fi\nexec /bin/sleep 30"
        ));
        let mut config = config();
        config.worker = wrapper.0.clone();
        let started = Instant::now();
        let answer = Portfolio::new(config).unwrap().check(&query()).unwrap();
        assert_eq!(answer.status, Status::Sat, "{answer:?}");
        assert_eq!(answer.winner, Some(Backend::Bitwuzla));
        assert!(
            answer
                .attempts
                .iter()
                .filter(|a| a.backend != Backend::Bitwuzla)
                .all(|a| a.status == Status::Cancelled),
            "{answer:?}"
        );
        assert!(started.elapsed() < Duration::from_secs(5));
        assert_reaped(&answer);
    }

    #[test]
    fn deadline_kills_and_reaps_every_worker() {
        let wrapper = Wrapper::new("exec /bin/sleep 30");
        let mut config = config();
        config.worker = wrapper.0.clone();
        config.timeout = Duration::from_millis(100);
        let started = Instant::now();
        let answer = Portfolio::new(config).unwrap().check(&query()).unwrap();
        assert_eq!(answer.status, Status::Unknown);
        assert!(
            answer.attempts.iter().all(|a| a.status == Status::Timeout),
            "{answer:?}"
        );
        assert!(started.elapsed() < Duration::from_secs(5));
        assert_reaped(&answer);
    }

    #[test]
    fn failed_peer_does_not_cancel_a_native_answer() {
        let worker = env!("CARGO_BIN_EXE_vigil").replace('\'', "'\\''");
        let wrapper = Wrapper::new(&format!(
            "if [ \"$2\" = z3 ]; then exec '{worker}' \"$@\"; fi\nexit 7"
        ));
        let mut config = config();
        config.worker = wrapper.0.clone();
        let answer = Portfolio::new(config).unwrap().check(&query()).unwrap();
        assert_eq!(answer.status, Status::Sat, "{answer:?}");
        assert_eq!(answer.winner, Some(Backend::Z3));
        assert_reaped(&answer);
    }

    #[test]
    fn unknown_reply_does_not_cancel_a_slower_native_answer() {
        use bincode::Options;
        // Deliberately construct an UNKNOWN protocol reply, not an SMT response.
        let bytes = bincode::DefaultOptions::new()
            .with_fixint_encoding()
            .serialize(&(
                1u32,
                Status::Unknown,
                Vec::<String>::new(),
                String::new(),
                "test".to_owned(),
            ))
            .unwrap();
        let octal: String = bytes.iter().map(|b| format!("\\{b:03o}")).collect();
        let worker = env!("CARGO_BIN_EXE_vigil").replace('\'', "'\\''");
        let wrapper = Wrapper::new(&format!(
            "if [ \"$2\" = z3 ]; then /bin/sleep 0.2; exec '{worker}' \"$@\"; fi\n/bin/cat >/dev/null\nprintf '{octal}'"
        ));
        let mut config = config();
        config.worker = wrapper.0.clone();
        let answer = Portfolio::new(config).unwrap().check(&query()).unwrap();
        assert_eq!(answer.status, Status::Sat, "{answer:?}");
        assert_eq!(answer.winner, Some(Backend::Z3));
        assert!(
            answer
                .attempts
                .iter()
                .filter(|a| a.backend != Backend::Z3)
                .all(|a| a.status == Status::Unknown),
            "{answer:?}"
        );
        assert_reaped(&answer);
    }
}
