//! The mailbox carries diagnostic JSON, not bounded SVA certificate text.
use std::io::Write;
use std::time::{Duration, Instant};
use vigil::llm::session;
use vigil::verification::task::MAX_CERTIFICATE_BYTES;

#[test]
fn checker_feedback_is_not_limited_by_certificate_size() {
    let dir = tempfile::tempdir().unwrap();
    let mailbox = dir.path().join("mailbox");
    std::fs::create_dir(&mailbox).unwrap();
    let candidate = dir.path().join("candidate.sva");
    let source = "module Proof; endmodule";
    std::fs::write(&candidate, source).unwrap();
    let worker_mailbox = mailbox.clone();
    let (sender, receiver) = std::sync::mpsc::channel();
    let worker = std::thread::spawn(move || {
        let _ = sender.send(session::check_workspace(&worker_mailbox, &candidate));
    });
    let deadline = Instant::now() + Duration::from_secs(5);
    let request = loop {
        if let Some(path) = std::fs::read_dir(&mailbox)
            .unwrap()
            .filter_map(|e| e.ok())
            .map(|e| e.path())
            .find(|p| {
                p.file_name()
                    .unwrap()
                    .to_string_lossy()
                    .starts_with("request-")
            })
        {
            break path;
        }
        assert!(
            Instant::now() < deadline,
            "client did not publish its request"
        );
        std::thread::sleep(Duration::from_millis(5));
    };
    assert_eq!(std::fs::read_to_string(&request).unwrap(), source);
    let name = request.file_name().unwrap().to_str().unwrap();
    let id = name
        .strip_prefix("request-")
        .unwrap()
        .strip_suffix(".sva")
        .unwrap();
    let detail = "x".repeat(MAX_CERTIFICATE_BYTES + 1);
    let response =
        serde_json::json!({"request_id": id, "verdict": "CertificateRejected", "detail": detail});
    let mut file = tempfile::NamedTempFile::new_in(&mailbox).unwrap();
    file.write_all(serde_json::to_string(&response).unwrap().as_bytes())
        .unwrap();
    file.persist(mailbox.join(format!("response-{id}.json")))
        .unwrap();
    let result = receiver.recv_timeout(Duration::from_secs(5)).unwrap();
    worker.join().unwrap();
    assert_eq!(result.unwrap(), response);
}
