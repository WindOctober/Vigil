use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::time::{Duration, Instant};
use vigil::llm::{Config, ErrorKind, codex};

fn run(
    body: &str,
    timeout: Duration,
    output_limit: usize,
) -> vigil::llm::Result<(Vec<u8>, Vec<u8>)> {
    // Avoid concurrent mock-script writes and process launches (ETXTBSY).
    static MOCK_PROCESS: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let _guard = MOCK_PROCESS.lock().unwrap();
    let dir = tempfile::tempdir().unwrap();
    let workspace = dir.path().join("proof");
    fs::create_dir(&workspace).unwrap();
    std::fs::create_dir(dir.path().join("tools")).unwrap();
    let script = dir.path().join("tools/codex");
    fs::write(&script, format!("#!/bin/sh\nset -eu\n{body}\n")).unwrap();
    fs::set_permissions(&script, fs::Permissions::from_mode(0o700)).unwrap();
    let config = Config::default()
        .with_executable(script)
        .unwrap()
        .with_limits(timeout, 4096, output_limit)
        .unwrap();
    codex::run(
        &config,
        &workspace,
        "proof request",
        dir.path(),
        &mut || Ok(()),
    )?;
    Ok((
        fs::read(dir.path().join("agent.jsonl")).unwrap(),
        fs::read(dir.path().join("agent.stderr")).unwrap(),
    ))
}

#[test]
fn process_status_is_independent_of_log_format() {
    let error = run(
        "echo private-marker >&2; exit 2",
        Duration::from_secs(3),
        4096,
    )
    .unwrap_err();
    assert_eq!(error.kind, ErrorKind::Process, "{error}");
    assert!(!error.to_string().contains("private-marker"));
    for body in [
        "true",
        "echo '{\"type\":\"turn.failed\"}'",
        "echo '{\"type\":\"item.completed\"}'",
        "echo plain-text-output",
    ] {
        run(body, Duration::from_secs(3), 4096).unwrap();
    }
}

#[test]
fn output_is_streamed_without_losing_chunks_or_final_bytes() {
    let (stdout, stderr) = run(
        "head -c 65536 /dev/zero; printf final; head -c 32768 /dev/zero >&2; printf diagnostic >&2",
        Duration::from_secs(3),
        128 * 1024,
    )
    .unwrap();
    assert_eq!(stdout, [vec![0; 65536], b"final".to_vec()].concat());
    assert_eq!(stderr, [vec![0; 32768], b"diagnostic".to_vec()].concat());
}

#[test]
fn bounded_output_and_timeout_cancel_processes_without_waiting_for_descendant_eof() {
    for body in ["head -c 8192 /dev/zero", "head -c 8192 /dev/zero >&2"] {
        assert_eq!(
            run(body, Duration::from_secs(3), 128).unwrap_err().kind,
            ErrorKind::Limit
        );
    }
    let start = Instant::now();
    assert_eq!(
        run("sleep 30 & wait", Duration::from_millis(60), 4096)
            .unwrap_err()
            .kind,
        ErrorKind::Timeout
    );
    assert!(start.elapsed() < Duration::from_secs(2));
    let start = Instant::now();
    run("sleep 30 &", Duration::from_secs(3), 4096).unwrap();
    assert!(start.elapsed() < Duration::from_secs(2));
}

#[test]
fn custom_base_url_and_api_key_inject_codex_provider_overrides() {
    let dir = tempfile::tempdir().unwrap();
    let workspace = dir.path().join("proof");
    fs::create_dir(&workspace).unwrap();
    fs::create_dir(dir.path().join("tools")).unwrap();
    let script = dir.path().join("tools/codex");
    fs::write(
        &script,
        "#!/bin/sh\nset -eu\nprintf 'ARGS:%s\\n' \"$*\"\nprintf 'KEY:%s\\n' \"${VIGIL_CODEX_API_KEY:-}\"\n",
    )
    .unwrap();
    fs::set_permissions(&script, fs::Permissions::from_mode(0o700)).unwrap();

    // Default config uses gpt-6.2-sol and injects no custom provider overrides.
    let default_cfg = Config::default()
        .with_executable(&script)
        .unwrap()
        .with_limits(Duration::from_secs(3), 4096, 4096)
        .unwrap();
    codex::run(&default_cfg, &workspace, "req", dir.path(), &mut || Ok(())).unwrap();
    let default_out = fs::read_to_string(dir.path().join("agent.jsonl")).unwrap();
    assert!(default_out.contains("--model gpt-6.2-sol"), "{default_out}");
    assert!(!default_out.contains("vigil_custom"), "{default_out}");

    // Custom base URL + API key configures a custom provider and passes the key via env.
    let custom_cfg = Config::default()
        .with_executable(&script)
        .unwrap()
        .with_model("my-model".into())
        .unwrap()
        .with_base_url("https://api.example.test/v1".into())
        .unwrap()
        .with_api_key("sk-test-token".into())
        .unwrap()
        .with_wire_api("chat".into())
        .unwrap()
        .with_limits(Duration::from_secs(3), 4096, 4096)
        .unwrap();
    assert!(!format!("{custom_cfg:?}").contains("sk-test-token"));
    codex::run(&custom_cfg, &workspace, "req", dir.path(), &mut || Ok(())).unwrap();
    let custom_out = fs::read_to_string(dir.path().join("agent.jsonl")).unwrap();
    assert!(custom_out.contains("--model my-model"), "{custom_out}");
    assert!(
        custom_out.contains("model_provider=\"vigil_custom\""),
        "{custom_out}"
    );
    assert!(
        custom_out.contains("model_providers.vigil_custom.base_url=\"https://api.example.test/v1\""),
        "{custom_out}"
    );
    assert!(
        custom_out.contains("model_providers.vigil_custom.env_key=\"VIGIL_CODEX_API_KEY\""),
        "{custom_out}"
    );
    assert!(
        custom_out.contains("model_providers.vigil_custom.wire_api=\"chat\""),
        "{custom_out}"
    );
    assert!(custom_out.contains("KEY:sk-test-token"), "{custom_out}");
}
