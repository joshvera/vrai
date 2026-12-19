//! Opt-in proof-only results for the F0029 Surface graph and its core.
//! No engine observation or v1 strict receipt can supply a kernel conclusion.

use crate::evidence::{
    ClaimStatus, CoverageError, Digest, EXIT_CERTIFIED, EXIT_INCOMPLETE, EXIT_VIOLATION,
    EvidenceError, ExecutionProfile, Mandatory, ModelKey, Name, OmissionReason, Rejection, Request,
    RequestInventory, RequestKey, Resolution, RunIdentity, Text, UnknownReason, UnsupportedReason,
    bind_identity, exact_safety_cover, reject, requested_keys,
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Schema {
    #[serde(rename = "vrai.certification/2")]
    V2,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Policy {
    ProofOnly,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Scope {
    SurfaceAndCore,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Domain {
    Instance,
    PositiveAtoms { carrier: Name },
}

/// Which proof established the result, independently of how it was proposed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Method {
    FiniteClosure,
    Replay,
    Induction,
    ParametricInduction,
}

/// Untrusted. The selected strategy is part of the invocation's certification setup.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Candidate {
    pub schema: Schema,
    pub policy: Policy,
    pub scope: Scope,
    pub domain: Domain,
    pub identity: RunIdentity,
    pub conclusion: Conclusion,
}

/// The other branches of F0029.Finite.diagnose. An evaluation
/// fault is distinct from a predicate returning false.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub enum FailureKind {
    Generated,
    Deadlock,
    StepFault,
    PredicateFault { slot: u32 },
}

impl FailureKind {
    fn required(self) -> Option<Mandatory> {
        match self {
            Self::Generated => Some(Mandatory::TypeChecks),
            Self::Deadlock => Some(Mandatory::Deadlock),
            Self::StepFault | Self::PredicateFault { .. } => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case", deny_unknown_fields)]
pub enum Conclusion {
    Safe {
        covered: Vec<RequestKey>,
        #[serde(deserialize_with = "crate::evidence::unique_set")]
        mandatory: BTreeSet<Mandatory>,
        obligations: u64,
    },
    Violation {
        key: Box<RequestKey>,
        origin: ModelKey,
        trace: Digest,
        slot: u32,
        #[serde(skip_serializing_if = "Option::is_none")]
        size: Option<std::num::NonZeroU64>,
    },
    RequiredViolation {
        origin: ModelKey,
        trace: Digest,
        failure: FailureKind,
        #[serde(skip_serializing_if = "Option::is_none")]
        size: Option<std::num::NonZeroU64>,
    },
    Unsupported {
        reason: Text,
        affected: Vec<RequestKey>,
    },
    Inconclusive {
        obligation: Text,
    },
}

/// Wire data only. The pinned verifier must derive the statement from the checked theorem.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Statement {
    pub receipt: Digest,
    /// The entire ordered inventory, even if the proof refutes just one occurrence.
    pub requests: Vec<Request>,
    #[serde(deserialize_with = "crate::evidence::unique_set")]
    pub mandatory: BTreeSet<Mandatory>,
    pub checked: Candidate,
}

/// Supplied by the invoking CLI from a fresh verifier process, never deserialized.
pub enum Process<'a> {
    NotRun,
    TimedOut,
    Finished { sent: Digest, exit: Option<i32>, stdout: &'a [u8] },
}

#[derive(Debug, Serialize)]
struct Row<T> {
    subject: T,
    #[serde(flatten)]
    status: ClaimStatus,
}

/// The result of assessing this invocation. Wire input cannot construct a report.
///
/// ```compile_fail,E0277
/// fn decodable<T: serde::de::DeserializeOwned>() {}
/// decodable::<spock_report::evidence::proof_only::Report>();
/// ```
#[derive(Debug, Serialize)]
pub struct Report {
    schema: &'static str,
    policy: Policy,
    scope: Scope,
    domain: Domain,
    identity: RunIdentity,
    engine: &'static str,
    verifier: Option<&'static str>,
    method: Option<Method>,
    receipt: Option<Digest>,
    conclusion: Conclusion,
    claims: Vec<Row<Request>>,
    mandatory: Vec<Row<Mandatory>>,
}

impl Report {
    pub fn method(&self) -> Option<Method> {
        self.method
    }

    pub fn exit_code(&self) -> i32 {
        match self.conclusion {
            Conclusion::Safe { .. } => EXIT_CERTIFIED,
            Conclusion::Violation { .. } | Conclusion::RequiredViolation { .. } => EXIT_VIOLATION,
            Conclusion::Unsupported { .. } | Conclusion::Inconclusive { .. } => EXIT_INCOMPLETE,
        }
    }

    pub fn conclusion(&self) -> &Conclusion {
        &self.conclusion
    }
}

fn receipt(
    process: Process<'_>,
    candidate: &Candidate,
    inventory: &RequestInventory,
) -> Result<Option<Digest>, EvidenceError> {
    let decisive = matches!(
        candidate.conclusion,
        Conclusion::Safe { .. }
            | Conclusion::Violation { .. }
            | Conclusion::RequiredViolation { .. }
    );
    let (sent, stdout) = match process {
        Process::TimedOut => return Err(EvidenceError::TimedOut),
        Process::NotRun if !decisive => return Ok(None),
        Process::NotRun => return Err(EvidenceError::Missing),
        Process::Finished { sent, exit: Some(0), stdout } => (sent, stdout),
        Process::Finished { exit, .. } => return Err(EvidenceError::ToolFailure { exit }),
    };
    let statement: Statement =
        serde_json::from_slice(stdout).map_err(|e| EvidenceError::Malformed(e.to_string()))?;
    if statement.receipt != sent {
        return Err(reject(Rejection::Receipt { candidate: sent, checker: statement.receipt }));
    }
    if !decisive || &statement.checked != candidate {
        return Err(reject(Rejection::CheckerContradiction));
    }
    if statement.requests != inventory.requests() || &statement.mandatory != inventory.mandatory() {
        return Err(EvidenceError::Coverage(CoverageError::Identity));
    }
    Ok(Some(sent))
}

fn check_safety(
    inventory: &RequestInventory,
    covered: &[RequestKey],
    mandatory: &BTreeSet<Mandatory>,
    obligations: u64,
) -> Result<(), EvidenceError> {
    if obligations == 0 {
        return Err(reject(Rejection::NoObligations));
    }
    if inventory.has_unresolved_safety() {
        return Err(reject(Rejection::UnresolvedSafety));
    }
    if let Some(other) = inventory.requests().iter().find(|r| !r.key.kind.is_safety()) {
        return Err(reject(Rejection::MissingCoverage(Box::new(other.key.clone()))));
    }
    exact_safety_cover(inventory, covered.to_vec())?;
    if let Some(&missing) = inventory.mandatory().difference(mandatory).next() {
        return Err(EvidenceError::Coverage(CoverageError::MissingMandatory(missing)));
    }
    if let Some(&extra) = mandatory.difference(inventory.mandatory()).next() {
        return Err(EvidenceError::Coverage(CoverageError::UnexpectedMandatory(extra)));
    }
    Ok(())
}

fn status(conclusion: &Conclusion, key: Option<&RequestKey>) -> ClaimStatus {
    match conclusion {
        Conclusion::Safe { .. } => ClaimStatus::Established,
        Conclusion::Violation { key: failed, .. } if key == Some(failed.as_ref()) => {
            ClaimStatus::Refuted
        }
        Conclusion::Violation { .. } | Conclusion::RequiredViolation { .. } => {
            ClaimStatus::Unchecked(OmissionReason::StoppedAtFailure)
        }
        Conclusion::Unsupported { reason, affected } => {
            if affected.is_empty() || key.is_some_and(|k| affected.contains(k)) {
                ClaimStatus::Unsupported(UnsupportedReason::Refused { detail: reason.clone() })
            } else {
                ClaimStatus::Unchecked(OmissionReason::PrerequisiteUnavailable {
                    detail: reason.clone(),
                })
            }
        }
        Conclusion::Inconclusive { obligation } => {
            ClaimStatus::Unknown(UnknownReason::OpenObligation { obligation: obligation.clone() })
        }
    }
}

/// Check the proposal against both the independent request and the actual verifier result.
/// The caller owns the process boundary. It must pin the kernel verifier, commit the program,
/// inventory and limits in the settings digest, send the entire immutable artifact and
/// revalidate inputs before calling this function. Never supply proposer output as stdout.
pub fn assess(
    run: &RunIdentity,
    inventory: &RequestInventory,
    candidate: Candidate,
    process: Process<'_>,
) -> Result<Report, EvidenceError> {
    bind_identity(&candidate.identity, run)?;
    if inventory.model() != &run.model {
        return Err(EvidenceError::Coverage(CoverageError::Identity));
    }
    let receipt = receipt(process, &candidate, inventory)?;
    let strategy = run.certification.as_ref().map(|s| s.strategy.as_str());
    if receipt.is_some() {
        if !inventory.mandatory().contains(&Mandatory::Initialization) {
            return Err(EvidenceError::Coverage(CoverageError::MissingMandatory(
                Mandatory::Initialization,
            )));
        }
        if run.tools.checker.is_none()
            || run.profile != ExecutionProfile::Standard
            || !run.model.binding.bindings.is_empty()
            || !matches!(
                (strategy, &candidate.domain),
                (Some("finite" | "replay" | "inductive"), Domain::Instance)
                    | (Some("parametric" | "replay"), Domain::PositiveAtoms { .. })
            )
        {
            return Err(reject(Rejection::Identity));
        }
    }
    if let Conclusion::Violation { size, .. } | Conclusion::RequiredViolation { size, .. } =
        &candidate.conclusion
    {
        if size.is_some() != matches!(candidate.domain, Domain::PositiveAtoms { .. }) {
            return Err(reject(Rejection::Identity));
        }
    }
    let method = match &candidate.conclusion {
        Conclusion::Safe { covered, mandatory, obligations } => {
            check_safety(inventory, covered, mandatory, *obligations)?;
            Some(match strategy {
                Some("finite") => Method::FiniteClosure,
                Some("inductive") => Method::Induction,
                Some("parametric") => Method::ParametricInduction,
                _ => return Err(reject(Rejection::CheckerContradiction)),
            })
        }
        Conclusion::Violation { key, origin, .. } => {
            if origin != &run.model {
                return Err(reject(Rejection::CrossedOrigin(Box::new(origin.clone()))));
            }
            if !inventory
                .get(key)
                .is_some_and(|r| r.key.kind.is_safety() && r.resolution == Resolution::Resolved)
            {
                return Err(reject(Rejection::UnrequestedKey(key.clone())));
            }
            Some(Method::Replay)
        }
        Conclusion::RequiredViolation { origin, failure, .. } => {
            if origin != &run.model {
                return Err(reject(Rejection::CrossedOrigin(Box::new(origin.clone()))));
            }
            if let Some(subject) = failure.required() {
                if !inventory.mandatory().contains(&subject) {
                    return Err(EvidenceError::Coverage(CoverageError::UnexpectedMandatory(
                        subject,
                    )));
                }
            }
            Some(Method::Replay)
        }
        Conclusion::Unsupported { affected, .. } => {
            requested_keys(inventory, affected.clone())?;
            None
        }
        Conclusion::Inconclusive { .. } => None,
    };
    if method == Some(Method::Replay) && !matches!(strategy, Some("finite" | "replay")) {
        return Err(reject(Rejection::CheckerContradiction));
    }
    let claims = inventory
        .requests()
        .iter()
        .map(|request| Row {
            subject: request.clone(),
            status: match &request.resolution {
                Resolution::Resolved => status(&candidate.conclusion, Some(&request.key)),
                Resolution::Unresolved { reason } => {
                    ClaimStatus::Unsupported(UnsupportedReason::Unresolved {
                        detail: reason.clone(),
                    })
                }
            },
        })
        .collect();
    let mandatory = inventory
        .mandatory()
        .iter()
        .map(|&subject| Row {
            subject,
            status: match &candidate.conclusion {
                Conclusion::RequiredViolation { failure, .. }
                    if failure.required() == Some(subject) =>
                {
                    ClaimStatus::Refuted
                }
                other => status(other, None),
            },
        })
        .collect();
    // Preserve the actual open obligations on resolved rows. A missing
    // prerequisite takes precedence in the summary unless failure was proved.
    let mut conclusion = candidate.conclusion;
    if matches!(conclusion, Conclusion::Inconclusive { .. }) {
        for request in inventory.requests() {
            if let Resolution::Unresolved { reason } = &request.resolution {
                conclusion = Conclusion::Unsupported {
                    reason: reason.clone(),
                    affected: vec![request.key.clone()],
                };
                break;
            }
        }
    }
    Ok(Report {
        schema: "vrai.evidence-report/2",
        policy: candidate.policy,
        scope: candidate.scope,
        domain: candidate.domain,
        identity: candidate.identity,
        engine: "not_run",
        verifier: method.map(|_| "stock_lean_kernel"),
        method,
        receipt,
        conclusion,
        claims,
        mandatory,
    })
}
