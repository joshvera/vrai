//! Versioned serialization of evidence, and decoding of untrusted input.
//!
//! Two records cross process boundaries. A [`CertificationRecord`] is what a certification
//! driver (#558, #556) prints; [`decode_certification`] turns it into a
//! [`CertificationCandidate`], never into accepted evidence. A [`ReportRecord`] is what the CLI
//! prints about a [`VerificationReport`]; it decodes for consumers, and nothing converts it back
//! into a report or a certificate. An unknown or legacy schema is malformed input, never a
//! downgrade to "not requested" or "unsupported".

use serde::{Deserialize, Serialize};

use crate::evidence::{
    Aggregate, CandidateClaim, Certification, CertificationCandidate, CertifiedScope, ClaimStatus,
    Comparison, DependencyResult, Digest, EvidenceError, LeanObservation, Mandatory, ModelKey,
    RawExecution, RequestKey, Resolution, RunIdentity, RunScope, Text, VerificationReport,
};

/// The schema a certification driver's record carries.
pub const CERTIFICATION_SCHEMA: &str = "vrai.certification/1";
/// The schema of the CLI's evidence report. Its `outcome` counts only accepted certificates, a
/// departure from F0023 §4 (see docs/evidence-contract.md), so it is not a property-ledger version.
pub const REPORT_SCHEMA: &str = "vrai.evidence-report/1";

/// A driver's claim about one run, as printed. Untrusted.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CertificationRecord {
    pub schema: String,
    pub identity: RunIdentity,
    pub scope: CertifiedScope,
    pub outcome: OutcomeRecord,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "status", deny_unknown_fields)]
pub enum OutcomeRecord {
    Safe { covered: Vec<RequestKey>, obligations: u64, receipt: Digest },
    Violation { key: RequestKey, origin: ModelKey, trace: Digest, receipt: Digest },
    Unsupported { reason: Text, affected: Vec<RequestKey> },
    Inconclusive { obligation: Text },
}

impl CertificationRecord {
    /// The record a driver prints for `candidate`.
    pub fn of(candidate: &CertificationCandidate) -> CertificationRecord {
        let outcome = match candidate.claim.clone() {
            CandidateClaim::Safe { covered, obligations, receipt } => {
                OutcomeRecord::Safe { covered, obligations, receipt }
            }
            CandidateClaim::Violation { key, origin, trace, receipt } => {
                OutcomeRecord::Violation { key, origin, trace, receipt }
            }
            CandidateClaim::Unsupported { reason, affected } => {
                OutcomeRecord::Unsupported { reason, affected }
            }
            CandidateClaim::Inconclusive { obligation } => {
                OutcomeRecord::Inconclusive { obligation }
            }
        };
        CertificationRecord {
            schema: CERTIFICATION_SCHEMA.to_owned(),
            identity: candidate.identity.clone(),
            scope: candidate.scope,
            outcome,
        }
    }
}

/// Decode a driver's output. Shape errors, unknown fields and other schemas are malformed.
/// The result is a candidate for [`crate::evidence::accept`], nothing more.
pub fn decode_certification(json: &str) -> Result<CertificationCandidate, EvidenceError> {
    let record: CertificationRecord =
        serde_json::from_str(json).map_err(|e| EvidenceError::Malformed(e.to_string()))?;
    if record.schema != CERTIFICATION_SCHEMA {
        return Err(EvidenceError::Malformed(format!("unsupported schema {:?}", record.schema)));
    }
    let claim = match record.outcome {
        OutcomeRecord::Safe { covered, obligations, receipt } => {
            CandidateClaim::Safe { covered, obligations, receipt }
        }
        OutcomeRecord::Violation { key, origin, trace, receipt } => {
            CandidateClaim::Violation { key, origin, trace, receipt }
        }
        OutcomeRecord::Unsupported { reason, affected } => {
            CandidateClaim::Unsupported { reason, affected }
        }
        OutcomeRecord::Inconclusive { obligation } => CandidateClaim::Inconclusive { obligation },
    };
    Ok(CertificationCandidate { identity: record.identity, scope: record.scope, claim })
}

/// The engine tier's aggregate on the wire: always `engine_*`, never the bare names.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EngineAggregate {
    EngineFailure,
    EngineComplete,
    EnginePartialSafety,
    EngineIncomplete,
}

impl From<Aggregate> for EngineAggregate {
    fn from(aggregate: Aggregate) -> EngineAggregate {
        match aggregate {
            Aggregate::Failure => EngineAggregate::EngineFailure,
            Aggregate::Complete => EngineAggregate::EngineComplete,
            Aggregate::PartialSafety => EngineAggregate::EnginePartialSafety,
            Aggregate::Incomplete => EngineAggregate::EngineIncomplete,
        }
    }
}

/// The Lean observation tier's aggregate on the wire: always `lean_*`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LeanAggregate {
    LeanFailure,
    LeanComplete,
    LeanPartialSafety,
    LeanIncomplete,
}

impl From<Aggregate> for LeanAggregate {
    fn from(aggregate: Aggregate) -> LeanAggregate {
        match aggregate {
            Aggregate::Failure => LeanAggregate::LeanFailure,
            Aggregate::Complete => LeanAggregate::LeanComplete,
            Aggregate::PartialSafety => LeanAggregate::LeanPartialSafety,
            Aggregate::Incomplete => LeanAggregate::LeanIncomplete,
        }
    }
}

/// The run's certification as reported. A summary for readers; it is not evidence.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "status", deny_unknown_fields)]
pub enum CertificationSummary {
    NotRequested,
    Unsupported { reason: Text, affected: Vec<RequestKey> },
    Inconclusive { obligation: Text },
    Safe { scope: CertifiedScope, obligations: u64, receipt: Digest },
    Violation { scope: CertifiedScope, key: RequestKey, trace: Digest, receipt: Digest },
}

impl From<&Certification> for CertificationSummary {
    fn from(certification: &Certification) -> CertificationSummary {
        match certification {
            Certification::NotRequested => CertificationSummary::NotRequested,
            Certification::Unsupported(refusal) => CertificationSummary::Unsupported {
                reason: refusal.reason.clone(),
                affected: refusal.affected.iter().cloned().collect(),
            },
            Certification::Inconclusive(open) => {
                CertificationSummary::Inconclusive { obligation: open.obligation.clone() }
            }
            Certification::Safe(safe) => CertificationSummary::Safe {
                scope: safe.scope(),
                obligations: safe.obligations(),
                receipt: safe.receipt().clone(),
            },
            Certification::Violation(replay) => CertificationSummary::Violation {
                scope: replay.scope(),
                key: replay.key().clone(),
                trace: replay.trace().clone(),
                receipt: replay.receipt().clone(),
            },
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ClaimRecord {
    pub key: RequestKey,
    pub resolution: Resolution,
    pub dependencies: Vec<DependencyResult>,
    /// The engine tier's status, after any promotion by this report's accepted replay.
    pub engine: ClaimStatus,
    /// What the engine reported, before any promotion.
    pub engine_reported: ClaimStatus,
    pub lean: Option<LeanObservation>,
    pub comparison: Comparison,
    pub certified: ClaimStatus,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MandatoryRecord {
    pub obligation: Mandatory,
    pub engine: ClaimStatus,
    pub lean: Option<LeanObservation>,
    pub certified: ClaimStatus,
}

/// The CLI's evidence report for one model.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReportRecord {
    pub schema: String,
    pub identity: RunIdentity,
    pub scope: RunScope,
    pub raw: RawExecution,
    pub engine_outcome: EngineAggregate,
    /// Lean observations only. Shown beside the comparison; never certification.
    pub lean_outcome: LeanAggregate,
    /// The certified tier. `complete` here and nowhere else means certified completion.
    pub outcome: Aggregate,
    pub certification: CertificationSummary,
    pub certified_claims: usize,
    pub named_claims: usize,
    pub claims: Vec<ClaimRecord>,
    pub mandatory: Vec<MandatoryRecord>,
}

impl ReportRecord {
    pub fn of(report: &VerificationReport) -> ReportRecord {
        let certified_mandatory = report.certification().mandatory_status();
        let claims = report
            .claims()
            .iter()
            .zip(report.inventory().requests())
            .map(|(claim, request)| ClaimRecord {
                key: claim.key().clone(),
                resolution: request.resolution.clone(),
                dependencies: claim.dependencies().to_vec(),
                engine: report.engine_status_of(claim),
                engine_reported: claim.engine().status().clone(),
                lean: claim.lean().cloned(),
                comparison: claim.comparison().clone(),
                certified: report.certified_status_of(claim),
            })
            .collect();
        let mandatory = report
            .mandatory()
            .iter()
            .map(|m| MandatoryRecord {
                obligation: m.obligation,
                engine: m.engine.status().clone(),
                lean: m.lean.clone(),
                certified: certified_mandatory.clone(),
            })
            .collect();
        ReportRecord {
            schema: REPORT_SCHEMA.to_owned(),
            identity: report.identity().clone(),
            scope: report.scope(),
            raw: report.raw(),
            engine_outcome: report.engine_outcome().0.into(),
            lean_outcome: report.lean_outcome().0.into(),
            outcome: report.outcome().0,
            certification: report.certification().into(),
            certified_claims: report.certified_count(),
            named_claims: report.claims().len(),
            claims,
            mandatory,
        }
    }
}
