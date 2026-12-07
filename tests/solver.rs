use std::sync::Arc;
use std::time::{Duration, Instant};

use vigil::solver::{Backend, Config, ModelValue, Portfolio, Query, SolverCache, Status};
use vigil::symbolic::formula::{BoolTerm, Formula};

fn config() -> Config {
    Config::new(env!("CARGO_BIN_EXE_vigil"))
}

#[test]
fn obvious_boolean_contradictions_need_neither_a_worker_nor_a_model() {
    let mut f = Formula::default();
    let p = f.bool_input("match".into());
    let other = Formula::default().bool_input("match".into());
    let not_p = f.not(p.clone());
    let impossible = f.and(p.clone(), not_p.clone());
    let exhaustive = f.or(not_p.clone(), p.clone());
    let no_worker = Portfolio::new(Config::new("/no-such-vigil-solver-worker")).unwrap();
    for assertions in [
        vec![other.clone(), f.boolean(false)],
        vec![impossible],
        vec![f.not(exhaustive)],
        vec![f.not(not_p.clone()), other.clone(), not_p.clone()],
    ] {
        let query = Query::new(&assertions, &[p.clone().into()]).unwrap();
        let result = no_worker.check(&query).unwrap();
        assert_eq!(result.status, Status::Unsat);
        assert!(result.winner.is_none() && result.attempts.is_empty() && result.model.is_empty());
    }
    // Same spelling is not the same symbol. This satisfiable query still
    // requires a solver and must preserve the requested observations.
    let q = Query::new(&[other.clone(), not_p], &[p.into(), other.into()]).unwrap();
    let result = Portfolio::new(config()).unwrap().check(&q).unwrap();
    assert_eq!(result.status, Status::Sat);
    assert_eq!(
        result.model,
        [ModelValue::Bool(false), ModelValue::Bool(true)]
    );
}

#[test]
fn definite_query_hits_still_write_inspections_and_never_substitute_for_models() {
    let cache = Arc::new(SolverCache::new());
    let solver = Portfolio::new(config()).unwrap().with_cache(cache.clone());
    let dir = tempfile::tempdir().unwrap();
    let inspecting = solver.inspecting(dir.path().into());
    let mut f = Formula::default();
    let x = f.input("x".into(), 4);
    let one = f.bits(4, 1);
    let two = f.bits(4, 2);
    // The comparison keeps x in the assertion cone with or without a projection.
    let not_x = f.bv_not(x.clone());
    let p = f.eq(not_x, one);
    let q = f.eq(x.clone(), two);
    for (assertions, status) in [(vec![p.clone()], Status::Sat), (vec![p, q], Status::Unsat)] {
        let observed = Query::new(&assertions, std::slice::from_ref(&x)).unwrap();
        let decision = Query::new(&assertions, &[]).unwrap();
        let cold = solver.check(&observed).unwrap();
        assert_eq!(cold.status, status);
        assert!(cold.winner.is_some());
        let hit = inspecting.check(&decision).unwrap();
        assert_eq!(hit.status, status);
        assert!(hit.winner.is_none() && hit.attempts.is_empty() && hit.smt2.unwrap().is_file());

        let before = cache.stats();
        for _ in 0..2 {
            let answer = solver.check(&observed).unwrap();
            assert_eq!(answer.status, status);
            assert!(answer.winner.is_none() && answer.attempts.is_empty());
            assert_eq!(answer.model, cold.model);
            if status == Status::Unsat {
                assert!(answer.model.is_empty());
            }
        }
        let after = cache.stats();
        assert_eq!(
            (after.hits - before.hits, after.misses - before.misses),
            (2, 0)
        );
    }
    assert_eq!(cache.stats().entries, 2);
}

#[test]
fn sat_models_are_specific_to_the_ordered_projection_and_uncached_replay_bypasses_both_caches() {
    let cache = Arc::new(SolverCache::new());
    let solver = Portfolio::new(config()).unwrap().with_cache(cache.clone());
    let mut f = Formula::default();
    let x = f.bool_input("x".into());
    let y = f.bool_input("y".into());
    let roots = [x.clone(), f.not(y.clone())];
    let decision = Query::new(&roots, &[]).unwrap();
    assert!(solver.check(&decision).unwrap().winner.is_some());
    let xy = Query::new(&roots, &[x.clone().into(), y.clone().into()]).unwrap();
    let yx = Query::new(&roots, &[y.into(), x.into()]).unwrap();
    for (query, expected) in [(&xy, [true, false]), (&yx, [false, true])] {
        let miss = solver.check(query).unwrap();
        assert_eq!(miss.model, expected.map(ModelValue::Bool));
        assert!(miss.winner.is_some());
        let hit = solver.check(query).unwrap();
        assert_eq!(hit.model, miss.model);
        assert!(hit.winner.is_none() && hit.attempts.is_empty());
    }
    let stats = cache.stats();
    assert_eq!((stats.hits, stats.misses, stats.entries), (2, 3, 1));
    for q in [&decision, &xy] {
        let a = solver.uncached().check(q).unwrap();
        assert!(a.winner.is_some() && !a.attempts.is_empty());
    }
    assert_eq!(cache.stats(), stats);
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
    let query = Query::new(&[p.clone(), s], &[value.clone(), mask, p.clone().into()]).unwrap();
    for backend in Backend::ALL {
        let mut config = config();
        config.backends = vec![backend];
        let solver = Portfolio::new(config).unwrap();
        let answer = solver.check(&query).unwrap();
        assert_eq!(answer.status, Status::Sat, "{answer:?}");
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
    for width in [1, 4, 129] {
        let bits = f.bits(width, 1);
        assert!(BoolTerm::try_from(bits).is_err());
    }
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
        config.head_start = Duration::ZERO;
        let started = Instant::now();
        let answer = Portfolio::new(config).unwrap().check(&query()).unwrap();
        assert_eq!(answer.status, Status::Sat, "{answer:?}");
        assert_eq!(answer.winner, Some(Backend::Bitwuzla));
        assert_eq!(answer.attempts.len(), Backend::ALL.len());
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
        let cache = Arc::new(SolverCache::new());
        let answer = Portfolio::new(config)
            .unwrap()
            .with_cache(cache.clone())
            .check(&query())
            .unwrap();
        assert_eq!(cache.stats().entries, 0);
        assert_eq!(cache.stats().misses, 1);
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
                2u32,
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
        config.persistent_workers = false; // This mock consumes the one-shot EOF protocol.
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

    #[test]
    fn head_start_skips_secondary_backends_on_fast_win_and_wakes_them_on_slow_or_error() {
        let worker = env!("CARGO_BIN_EXE_vigil").replace('\'', "'\\''");
        // 1. Fast lead win: secondary backends are never spawned.
        let fast_wrapper = Wrapper::new(&format!(
            "if [ \"$2\" = bitwuzla ]; then exec '{worker}' \"$@\"; fi\nexec /bin/sleep 30"
        ));
        let mut cfg = config();
        cfg.worker = fast_wrapper.0.clone();
        cfg.head_start = Duration::from_millis(500);
        let p = Portfolio::new(cfg).unwrap();
        // Warm Bitwuzla once so the second fast check is guaranteed well inside head_start.
        let first = p.check(&query()).unwrap();
        assert_eq!(first.status, Status::Sat);
        let fast = p.check(&query()).unwrap();
        assert_eq!(fast.status, Status::Sat);
        assert_eq!(fast.winner, Some(Backend::Bitwuzla));
        assert_eq!(fast.attempts.len(), 1, "{fast:?}");
        drop(p);
        assert_reaped(&fast);

        // 2. Slow lead: secondary backends wake up after head_start, win, and reap lead.
        let slow_wrapper = Wrapper::new(&format!(
            "if [ \"$2\" = bitwuzla ]; then exec /bin/sleep 30; fi\nexec '{worker}' \"$@\""
        ));
        let mut cfg = config();
        cfg.worker = slow_wrapper.0.clone();
        cfg.head_start = Duration::from_millis(50);
        let started = Instant::now();
        let slow = Portfolio::new(cfg).unwrap().check(&query()).unwrap();
        assert_eq!(slow.status, Status::Sat, "{slow:?}");
        assert_ne!(slow.winner, Some(Backend::Bitwuzla));
        assert!(
            slow.attempts
                .iter()
                .any(|a| a.backend == Backend::Bitwuzla && a.status == Status::Cancelled),
            "{slow:?}"
        );
        assert!(started.elapsed() < Duration::from_secs(5));
        assert_reaped(&slow);

        // 3. Immediate lead error: secondary backends wake immediately without waiting out head_start.
        let err_wrapper = Wrapper::new(&format!(
            "if [ \"$2\" = bitwuzla ]; then exit 7; fi\nexec '{worker}' \"$@\""
        ));
        let mut cfg = config();
        cfg.worker = err_wrapper.0.clone();
        cfg.head_start = Duration::from_secs(5);
        let started = Instant::now();
        let recovered = Portfolio::new(cfg).unwrap().check(&query()).unwrap();
        assert_eq!(recovered.status, Status::Sat, "{recovered:?}");
        assert_ne!(recovered.winner, Some(Backend::Bitwuzla));
        assert!(
            started.elapsed() < Duration::from_secs(2),
            "should not wait out 5s head_start after lead error: {:?}",
            started.elapsed()
        );
        assert_reaped(&recovered);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn worker_rss_cap_aborts_gracefully_and_high_water_recycles() {
        // 1. Worker exceeding max_worker_rss_bytes is killed and reported as memory-limited Unknown.
        let sleep_wrapper = Wrapper::new("exec /bin/sleep 30");
        let mut cfg = config();
        cfg.worker = sleep_wrapper.0.clone();
        cfg.backends = vec![Backend::Bitwuzla];
        cfg.max_worker_rss_bytes = 1;
        let started = Instant::now();
        let answer = Portfolio::new(cfg).unwrap().check(&query()).unwrap();
        assert_eq!(answer.status, Status::Unknown, "{answer:?}");
        assert!(answer.memory_limited(), "{answer:?}");
        assert!(
            started.elapsed() < Duration::from_secs(2),
            "RSS cap should abort promptly: {:?}",
            started.elapsed()
        );
        assert_reaped(&answer);

        // 2. Completed pooled worker above recycle_worker_rss_bytes is recycled instead of reused.
        let mut cfg = config();
        cfg.backends = vec![Backend::Bitwuzla];
        cfg.recycle_worker_rss_bytes = 1;
        let p = Portfolio::new(cfg).unwrap();
        let a1 = p.check(&query()).unwrap();
        let a2 = p.check(&query()).unwrap();
        assert_eq!(a1.status, Status::Sat, "{a1:?}");
        assert_eq!(a2.status, Status::Sat, "{a2:?}");
        assert_ne!(a1.attempts[0].pid, a2.attempts[0].pid);
        assert_reaped(&a1);
        drop(p);
        assert_reaped(&a2);
    }
}

#[cfg(unix)]
#[test]
fn pooled_native_queries_reuse_the_process_but_not_assertions_or_models() {
    for backend in Backend::ALL {
        let mut cfg = config();
        cfg.backends = vec![backend];
        let p = Portfolio::new(cfg).unwrap();
        let mut f = Formula::default();
        let x = f.input("same_name".into(), 8);
        let mut pid = None;
        for n in 0..5 {
            let value = f.bits(8, n);
            let eq = f.eq(x.clone(), value);
            let q = Query::new(&[eq], std::slice::from_ref(&x)).unwrap();
            let a = p.check(&q).unwrap();
            assert_eq!(a.winner, Some(backend), "{a:?}");
            assert_eq!(a.model, [ModelValue::Bits(format!("{n:08b}"))]);
            let next = a.attempts[0].pid.unwrap();
            assert_eq!(*pid.get_or_insert(next), next);
        }
        drop(p);
        assert_eq!(unsafe { libc::kill(pid.unwrap() as i32, 0) }, -1);
        assert_eq!(
            std::io::Error::last_os_error().raw_os_error(),
            Some(libc::ESRCH)
        );
    }
}

#[cfg(unix)]
#[test]
#[ignore = "comparative wall-clock microbenchmark"]
fn bench_fast_worker_queries() {
    let q = Query::new(&[], &[]).unwrap();
    let measure = |persistent, backends: &[Backend]| {
        let mut cfg = config();
        cfg.backends = backends.to_vec();
        cfg.persistent_workers = persistent;
        if !persistent {
            cfg.head_start = Duration::ZERO;
        }
        let start = Instant::now();
        let p = Portfolio::new(cfg).unwrap();
        for _ in 0..100 {
            let a = p.check(&q).unwrap();
            assert_eq!(a.status, Status::Sat);
            assert!((1..=backends.len()).contains(&a.attempts.len()));
        }
        drop(p);
        start.elapsed()
    };
    // Each sample includes cold pool creation, all requests, and teardown.
    for backends in [&[Backend::Bitwuzla][..], &Backend::ALL] {
        let mut samples = [Vec::new(), Vec::new()];
        for order in [[false, true], [true, false], [false, true]] {
            for mode in order {
                samples[mode as usize].push(measure(mode, backends));
            }
        }
        let [one, pool] = samples.each_mut().map(|s| {
            s.sort();
            s[1]
        });
        eprintln!(
            "100 uncached {backends:?} queries: median one-shot {one:?}, pooled {pool:?}, {:.4}x",
            one.as_secs_f64() / pool.as_secs_f64()
        );
    }
}
