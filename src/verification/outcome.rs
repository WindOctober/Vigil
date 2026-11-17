//! Typed checker results, independent of report formatting.
use crate::liveness;

#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize)]
pub enum Verdict {
    Proven,
    CoverageFailed,
    CertificateRejected,
    NeedsCertificate,
    Inconclusive,
    RejectedInput,
    NotProven,
}

pub enum CheckResult {
    Proof(Box<liveness::Report>),
    Rejected(String),
}

impl CheckResult {
    pub fn verdict(&self) -> Verdict {
        match self {
            Self::Proof(report) => match report.verdict {
                liveness::Verdict::Proven => Verdict::Proven,
                liveness::Verdict::CoverageFailed => Verdict::CoverageFailed,
                liveness::Verdict::CertificateRejected => Verdict::CertificateRejected,
                liveness::Verdict::NeedsCertificate => Verdict::NeedsCertificate,
                liveness::Verdict::Inconclusive => Verdict::Inconclusive,
            },
            Self::Rejected(_) => Verdict::RejectedInput,
        }
    }
}

pub enum TaskResult {
    Single(CheckResult),
}

impl TaskResult {
    pub fn verdict(&self) -> Verdict {
        match self {
            Self::Single(result) => result.verdict(),
        }
    }
}
