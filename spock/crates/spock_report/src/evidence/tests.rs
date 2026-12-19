use std::collections::{BTreeMap, BTreeSet};

use super::wire::{self, CertificationRecord, ReportRecord};
use super::*;

mod proof_only;

fn digest(c: char) -> Digest {
    Digest::parse(&c.to_string().repeat(64)).unwrap()
}

fn text(s: &str) -> Text {
    Text::parse(s).unwrap()
}

fn model(name: &str) -> ModelKey {
    ModelKey {
        entry: EntryPath::parse("lost_update.spock").unwrap(),
        binding: ModelBinding {
            model: Name::parse(name).unwrap(),
            bindings: BTreeMap::from([(Name::parse("N").unwrap(), text("2"))]),
        },
    }
}

fn identity(name: &str) -> RunIdentity {
    RunIdentity {
        model: model(name),
        graph: digest('a'),
        settings: digest('b'),
        profile: ExecutionProfile::Standard,
        tools: ToolIdentity {
            spock: text("spock 1a3d92a43"),
            exporter: text("ast_dump 1a3d92a43"),
            checker: Some(text("certified-check 1a3d92a43")),
        },
        certification: Some(CertificationSetup {
            toolchain: text("leanprover/lean4:v4.20.0"),
            strategy: text("cover"),
            assumptions: BTreeSet::from([text("compiled evaluation")]),
        }),
        invocation: text("run-0001"),
    }
}

fn key(of: &str, kind: ClaimKind, name: &str, occurrence: u32, lo: u32) -> RequestKey {
    RequestKey {
        model: model(of),
        kind,
        name: QualifiedName::parse(name).unwrap(),
        specialization: vec![],
        occurrence,
        origin: Origin::Source {
            site: SourceSite {
                file: EntryPath::parse("lost_update.spock").unwrap(),
                lo,
                hi: lo + 9,
            },
        },
    }
}

fn resolved(key: RequestKey) -> Request {
    Request { key, resolution: Resolution::Resolved }
}

fn mandatory() -> BTreeSet<Mandatory> {
    BTreeSet::from([Mandatory::Initialization, Mandatory::Deadlock])
}

/// One invariant, one step property, one temporal property of `one_proc`.
fn keys() -> Vec<RequestKey> {
    vec![
        key("one_proc", ClaimKind::Invariant, "lost_update::State::count_ok", 0, 100),
        key("one_proc", ClaimKind::StepProperty, "lost_update::State::monotone", 1, 200),
        key("one_proc", ClaimKind::Temporal, "lost_update::State::finishes", 2, 300),
    ]
}

fn inventory(keys: &[RequestKey]) -> RequestInventory {
    RequestInventory::new(
        model("one_proc"),
        keys.iter().cloned().map(resolved).collect(),
        mandatory(),
    )
    .unwrap()
}

fn engine_pass(keys: &[RequestKey]) -> (Vec<ClaimResult>, Vec<MandatoryResult>) {
    let claims = keys
        .iter()
        .map(|k| ClaimResult::new(k.clone(), vec![], EngineObservation::established(), None))
        .collect();
    (claims, engine_mandatory())
}

fn engine_mandatory() -> Vec<MandatoryResult> {
    mandatory()
        .into_iter()
        .map(|obligation| MandatoryResult {
            obligation,
            engine: EngineObservation::established(),
            lean: None,
        })
        .collect()
}

fn fresh() -> RawExecution {
    RawExecution { exit: Some(0), cached: false }
}

fn safe_candidate(covered: Vec<RequestKey>) -> CertificationCandidate {
    CertificationCandidate {
        identity: identity("one_proc"),
        scope: CertifiedScope::TypedModel,
        claim: CandidateClaim::Safe { covered, obligations: 12, receipt: digest('c') },
    }
}

fn checked() -> CheckerVerdict {
    CheckerVerdict::from_process(digest('c'), Some(0), b"certified\n")
}

fn expected<'a>(identity: &'a RunIdentity, inventory: &'a RequestInventory) -> Expected<'a> {
    Expected { identity, inventory, scope: CertifiedScope::TypedModel }
}

fn safety(keys: &[RequestKey]) -> Vec<RequestKey> {
    keys.iter().filter(|k| k.kind.is_safety()).cloned().collect()
}

fn report_with(
    keys: &[RequestKey],
    claims: Vec<ClaimResult>,
    certification: Certification,
) -> VerificationReport {
    report_with_exit(keys, claims, certification, 0)
}

fn report_with_exit(
    keys: &[RequestKey],
    claims: Vec<ClaimResult>,
    certification: Certification,
    exit: i32,
) -> VerificationReport {
    VerificationReport::assemble(
        identity("one_proc"),
        inventory(keys),
        RunScope::Model,
        RawExecution { exit: Some(exit), cached: false },
        claims,
        engine_mandatory(),
        certification,
    )
    .unwrap()
}

fn certified_safe(keys: &[RequestKey]) -> Certification {
    let id = identity("one_proc");
    let inv = inventory(keys);
    accept(safe_candidate(safety(keys)), checked(), &expected(&id, &inv)).unwrap()
}

// ---- aggregation -----------------------------------------------------------------------------

#[test]
fn a_rust_only_pass_is_engine_complete_and_never_certified() {
    let keys = keys();
    let (claims, _) = engine_pass(&keys);
    let report = report_with(&keys, claims, Certification::NotRequested);
    assert_eq!(report.engine_outcome(), EngineOutcome(Aggregate::Complete));
    assert_eq!(report.engine_outcome().as_str(), "engine_complete");
    assert_eq!(report.outcome(), CertifiedOutcome(Aggregate::Incomplete));
    assert_eq!(report.certified_count(), 0);
    let verdict = strict(Ok(&report), CertifiedScope::TypedModel);
    assert_eq!(verdict, StrictVerdict::Evidence(StrictFailure::NotCertified));
    assert_eq!(verdict.exit_code(), EXIT_EVIDENCE);
}

#[test]
fn certified_safety_with_an_open_temporal_claim_is_partial_safety() {
    let keys = keys();
    let (claims, _) = engine_pass(&keys);
    let report = report_with(&keys, claims, certified_safe(&keys));
    assert_eq!(report.outcome(), CertifiedOutcome(Aggregate::PartialSafety));
    assert_eq!(report.certified_count(), 2);
    let temporal = &report.claims()[2];
    assert_eq!(
        report.certified_status(temporal.key()).unwrap(),
        ClaimStatus::Unchecked(OmissionReason::OutsideScope)
    );
    let verdict = strict(Ok(&report), CertifiedScope::TypedModel);
    assert_eq!(
        verdict,
        StrictVerdict::Incomplete(CertifiedOutcome(Aggregate::PartialSafety), RunScope::Model)
    );
    assert_eq!(verdict.exit_code(), EXIT_INCOMPLETE);
}

#[test]
fn certified_safety_of_every_request_is_complete_and_exits_zero() {
    let keys = safety(&keys());
    let (claims, _) = engine_pass(&keys);
    let report = report_with(&keys, claims, certified_safe(&keys));
    assert_eq!(report.outcome(), CertifiedOutcome(Aggregate::Complete));
    assert_eq!(strict(Ok(&report), CertifiedScope::TypedModel).exit_code(), EXIT_CERTIFIED);
}

#[test]
fn a_subset_run_is_never_strictly_complete() {
    let keys = safety(&keys());
    let (claims, mandatory) = engine_pass(&keys);
    let report = VerificationReport::assemble(
        identity("one_proc"),
        inventory(&keys),
        RunScope::Subset,
        fresh(),
        claims,
        mandatory,
        certified_safe(&keys),
    )
    .unwrap();
    assert_eq!(report.outcome(), CertifiedOutcome(Aggregate::Complete));
    assert_eq!(strict(Ok(&report), CertifiedScope::TypedModel).exit_code(), EXIT_INCOMPLETE);
}

#[test]
fn a_cached_engine_pass_cannot_satisfy_strict_certification() {
    let keys = safety(&keys());
    let (claims, mandatory) = engine_pass(&keys);
    let report = VerificationReport::assemble(
        identity("one_proc"),
        inventory(&keys),
        RunScope::Model,
        RawExecution { exit: Some(0), cached: true },
        claims,
        mandatory,
        certified_safe(&keys),
    )
    .unwrap();
    assert_eq!(
        strict(Ok(&report), CertifiedScope::TypedModel),
        StrictVerdict::Evidence(StrictFailure::CachedExecution)
    );
}

#[test]
fn unsupported_fairness_keeps_a_certified_claim_from_completing() {
    let keys = safety(&keys());
    let mut claims = engine_pass(&keys).0;
    claims[0] = ClaimResult::new(
        keys[0].clone(),
        vec![DependencyResult {
            setting: Setting::Fairness,
            status: DependencyStatus::Unsupported { reason: text("fairness translation failed") },
        }],
        EngineObservation::established(),
        None,
    );
    let report = report_with(&keys, claims, certified_safe(&keys));
    assert!(matches!(
        report.certified_status(report.claims()[0].key()).unwrap(),
        ClaimStatus::Unsupported(UnsupportedReason::Dependency { setting: Setting::Fairness, .. })
    ));
    assert_eq!(report.outcome(), CertifiedOutcome(Aggregate::PartialSafety));
}

#[test]
fn an_engine_violation_without_replay_is_unknown_not_refuted() {
    let keys = keys();
    let violation = RawViolation { exit: 12, reported: text("State::count_ok") };
    let mut claims = engine_pass(&keys).0;
    claims[0] = ClaimResult::new(
        keys[0].clone(),
        vec![],
        EngineObservation::reported_violation(violation.clone()),
        None,
    );
    let report = report_with(&keys, claims, Certification::NotRequested);
    assert_eq!(
        report.claims()[0].engine().status(),
        &ClaimStatus::Unknown(UnknownReason::UnvalidatedViolation { violation })
    );
    assert_eq!(report.engine_outcome(), EngineOutcome(Aggregate::PartialSafety));
}

#[test]
fn a_certified_violation_fails_the_model_and_keeps_the_raw_violation() {
    let keys = keys();
    let id = identity("one_proc");
    let inv = inventory(&keys);
    let candidate = CertificationCandidate {
        identity: id.clone(),
        scope: CertifiedScope::TypedModel,
        claim: CandidateClaim::Violation {
            key: keys[0].clone(),
            origin: model("one_proc"),
            trace: digest('d'),
            receipt: digest('c'),
        },
    };
    let certification = accept(candidate, checked(), &expected(&id, &inv)).unwrap();
    let violation = RawViolation { exit: 12, reported: text("State::count_ok") };
    let mut claims = engine_pass(&keys).0;
    claims[0] = ClaimResult::new(
        keys[0].clone(),
        vec![],
        EngineObservation::reported_violation(violation.clone()),
        None,
    );
    let report = report_with_exit(&keys, claims, certification, 12);
    assert_eq!(report.outcome(), CertifiedOutcome(Aggregate::Failure));
    assert_eq!(report.certified_status(report.claims()[0].key()), Some(ClaimStatus::Refuted));
    assert!(report.contradictions().is_empty());
    let verdict = strict(Ok(&report), CertifiedScope::TypedModel);
    assert_eq!(verdict, StrictVerdict::CertifiedViolation);
    assert_eq!(verdict.exit_code(), EXIT_VIOLATION);
    let record = ReportRecord::of(&report);
    assert_eq!(
        record.claims[0].engine_reported,
        ClaimStatus::Unknown(UnknownReason::UnvalidatedViolation { violation })
    );
    assert_eq!(record.claims[0].certified, ClaimStatus::Refuted);
}

#[test]
fn an_engine_pass_against_a_certified_violation_is_a_contradiction() {
    let keys = keys();
    let id = identity("one_proc");
    let inv = inventory(&keys);
    let candidate = CertificationCandidate {
        identity: id.clone(),
        scope: CertifiedScope::TypedModel,
        claim: CandidateClaim::Violation {
            key: keys[0].clone(),
            origin: model("one_proc"),
            trace: digest('d'),
            receipt: digest('c'),
        },
    };
    let certification = accept(candidate, checked(), &expected(&id, &inv)).unwrap();
    let report = report_with(&keys, engine_pass(&keys).0, certification);
    let verdict = strict(Ok(&report), CertifiedScope::TypedModel);
    assert!(
        matches!(verdict, StrictVerdict::Evidence(StrictFailure::Contradictions(ref c)) if c.len() == 1)
    );
    assert_eq!(verdict.exit_code(), EXIT_EVIDENCE);
}

#[test]
fn refusals_and_inconclusive_certification_exit_fifteen() {
    let keys = keys();
    let id = identity("one_proc");
    let inv = inventory(&keys);
    let refusal = CertificationCandidate {
        identity: id.clone(),
        scope: CertifiedScope::TypedModel,
        claim: CandidateClaim::Unsupported {
            reason: text("generic function map_seq"),
            affected: vec![keys[0].clone()],
        },
    };
    let inconclusive = CertificationCandidate {
        identity: id.clone(),
        scope: CertifiedScope::TypedModel,
        claim: CandidateClaim::Inconclusive { obligation: text("kernel heartbeats") },
    };
    for candidate in [refusal, inconclusive] {
        let certification =
            accept(candidate, CheckerVerdict::not_run(), &expected(&id, &inv)).unwrap();
        let report = report_with(&keys, engine_pass(&keys).0, certification);
        assert_eq!(report.outcome(), CertifiedOutcome(Aggregate::Incomplete));
        assert_eq!(strict(Ok(&report), CertifiedScope::TypedModel).exit_code(), EXIT_INCOMPLETE);
    }
}

#[test]
fn evidence_errors_always_exit_one_fifty() {
    for error in [
        EvidenceError::Missing,
        EvidenceError::Malformed("eof".into()),
        EvidenceError::TimedOut,
        EvidenceError::ToolFailure { exit: Some(2) },
        EvidenceError::Rejected(Rejection::Identity),
    ] {
        assert_eq!(strict(Err(error), CertifiedScope::TypedModel).exit_code(), EXIT_EVIDENCE);
    }
}

#[test]
fn a_typed_certificate_does_not_satisfy_a_source_requirement() {
    let keys = safety(&keys());
    let report = report_with(&keys, engine_pass(&keys).0, certified_safe(&keys));
    assert_eq!(
        strict(Ok(&report), CertifiedScope::SourceModel),
        StrictVerdict::Evidence(StrictFailure::Scope {
            expected: CertifiedScope::SourceModel,
            found: CertifiedScope::TypedModel,
        })
    );
}

#[test]
fn comparison_agreement_is_not_certification() {
    let keys = safety(&keys());
    let lean = LeanObservation { status: ClaimStatus::Established, route: EvaluationRoute::Native };
    let claims: Vec<_> = keys
        .iter()
        .map(|k| {
            ClaimResult::new(
                k.clone(),
                vec![],
                EngineObservation::established(),
                Some(lean.clone()),
            )
        })
        .collect();
    let report = report_with(&keys, claims, Certification::NotRequested);
    assert!(report.claims().iter().all(|c| matches!(c.comparison(), Comparison::Agreed { .. })));
    assert_eq!(report.outcome(), CertifiedOutcome(Aggregate::Incomplete));
    assert_eq!(report.certified_count(), 0);
}

#[test]
fn certification_does_not_overwrite_a_disagreement() {
    let keys = safety(&keys());
    let lean = LeanObservation { status: ClaimStatus::Refuted, route: EvaluationRoute::Executable };
    let mut claims = engine_pass(&keys).0;
    claims[0] =
        ClaimResult::new(keys[0].clone(), vec![], EngineObservation::established(), Some(lean));
    let report = report_with(&keys, claims, certified_safe(&keys));
    assert_eq!(
        report.claims()[0].comparison(),
        &Comparison::Disagreed {
            engine: Decision::Established,
            lean: Decision::Refuted,
            route: EvaluationRoute::Executable,
        }
    );
    assert_eq!(report.certified_status(report.claims()[0].key()), Some(ClaimStatus::Established));
}

#[test]
fn a_model_without_mandatory_obligations_is_refused() {
    assert_eq!(
        RequestInventory::new(model("one_proc"), vec![], BTreeSet::new()),
        Err(EvidenceError::Inventory(InventoryError::NoMandatory))
    );
}

#[test]
fn zero_discharged_obligations_cannot_certify() {
    let keys = safety(&keys());
    let id = identity("one_proc");
    let inv = inventory(&keys);
    let mut candidate = safe_candidate(keys.clone());
    candidate.claim = CandidateClaim::Safe { covered: keys, obligations: 0, receipt: digest('c') };
    assert_eq!(
        accept(candidate, checked(), &expected(&id, &inv)),
        Err(EvidenceError::Rejected(Rejection::NoObligations))
    );
}

// ---- occurrence identity ---------------------------------------------------------------------

/// The same invariant listed twice at two sites: two requests.
fn repeated() -> Vec<RequestKey> {
    vec![
        key("one_proc", ClaimKind::Invariant, "lost_update::State::count_ok", 0, 100),
        key("one_proc", ClaimKind::Invariant, "lost_update::State::count_ok", 1, 140),
    ]
}

#[test]
fn repeated_occurrences_are_distinct_requests() {
    let keys = repeated();
    assert_ne!(keys[0], keys[1]);
    let report = report_with(&keys, engine_pass(&keys).0, certified_safe(&keys));
    assert_eq!(report.claims().len(), 2);
    assert_eq!(report.outcome(), CertifiedOutcome(Aggregate::Complete));
}

#[test]
fn a_missing_occurrence_is_a_coverage_error() {
    let keys = repeated();
    let claims = engine_pass(&keys[..1]).0;
    let result = VerificationReport::assemble(
        identity("one_proc"),
        inventory(&keys),
        RunScope::Model,
        fresh(),
        claims,
        engine_mandatory(),
        Certification::NotRequested,
    );
    assert_eq!(
        result,
        Err(EvidenceError::Coverage(CoverageError::Missing(Box::new(keys[1].clone()))))
    );
}

#[test]
fn a_duplicate_transport_record_is_a_coverage_error() {
    let keys = repeated();
    let mut claims = engine_pass(&keys).0;
    claims[1] = claims[0].clone();
    let result = VerificationReport::assemble(
        identity("one_proc"),
        inventory(&keys),
        RunScope::Model,
        fresh(),
        claims,
        engine_mandatory(),
        Certification::NotRequested,
    );
    assert_eq!(
        result,
        Err(EvidenceError::Coverage(CoverageError::Duplicate(Box::new(keys[0].clone()))))
    );
}

#[test]
fn one_occurrence_transported_twice_is_not_an_inventory() {
    let first = key("one_proc", ClaimKind::Invariant, "lost_update::State::count_ok", 0, 100);
    let second = RequestKey { occurrence: 1, ..first.clone() };
    let result = RequestInventory::new(
        model("one_proc"),
        vec![resolved(first.clone()), resolved(second.clone())],
        mandatory(),
    );
    assert_eq!(
        result,
        Err(EvidenceError::Inventory(InventoryError::Duplicate(Box::new(first), Box::new(second))))
    );
}

#[test]
fn a_matching_count_with_a_crossed_occurrence_cannot_certify() {
    let keys = repeated();
    let id = identity("one_proc");
    let inv = inventory(&keys);
    let candidate = safe_candidate(vec![keys[0].clone(), keys[0].clone()]);
    assert_eq!(
        accept(candidate, checked(), &expected(&id, &inv)),
        Err(EvidenceError::Rejected(Rejection::DuplicateCoverage(Box::new(keys[0].clone()))))
    );
    let candidate = safe_candidate(vec![keys[0].clone()]);
    assert_eq!(
        accept(candidate, checked(), &expected(&id, &inv)),
        Err(EvidenceError::Rejected(Rejection::MissingCoverage(Box::new(keys[1].clone()))))
    );
}

#[test]
fn an_unresolved_safety_request_cannot_be_certified_safe() {
    let keys = safety(&keys());
    let requests = vec![
        resolved(keys[0].clone()),
        Request {
            key: keys[1].clone(),
            resolution: Resolution::Unresolved { reason: text("no such step property") },
        },
    ];
    let inv = RequestInventory::new(model("one_proc"), requests, mandatory()).unwrap();
    let id = identity("one_proc");
    assert_eq!(
        accept(safe_candidate(vec![keys[0].clone()]), checked(), &expected(&id, &inv)),
        Err(EvidenceError::Rejected(Rejection::UnresolvedSafety))
    );
}

// ---- trust boundary --------------------------------------------------------------------------

#[test]
fn a_crossed_model_identity_is_rejected() {
    let keys = safety(&keys());
    let inv = inventory(&keys);
    let id = identity("one_proc");
    let mut candidate = safe_candidate(keys);
    candidate.identity = identity("two_proc");
    assert!(matches!(
        accept(candidate, checked(), &expected(&id, &inv)),
        Err(EvidenceError::Rejected(Rejection::Model { .. }))
    ));
}

#[test]
fn a_changed_source_graph_is_rejected() {
    let keys = safety(&keys());
    let inv = inventory(&keys);
    let id = identity("one_proc");
    let mut candidate = safe_candidate(keys);
    candidate.identity.graph = digest('e');
    assert_eq!(
        accept(candidate, checked(), &expected(&id, &inv)),
        Err(EvidenceError::Rejected(Rejection::SourceGraph {
            expected: digest('a'),
            found: digest('e'),
        }))
    );
}

#[test]
fn a_stale_invocation_is_rejected() {
    let keys = safety(&keys());
    let inv = inventory(&keys);
    let id = identity("one_proc");
    let mut candidate = safe_candidate(keys);
    candidate.identity.invocation = text("run-0000");
    assert_eq!(
        accept(candidate, checked(), &expected(&id, &inv)),
        Err(EvidenceError::Rejected(Rejection::Identity))
    );
}

#[test]
fn a_replay_from_another_model_is_rejected() {
    let keys = keys();
    let inv = inventory(&keys);
    let id = identity("one_proc");
    let candidate = CertificationCandidate {
        identity: id.clone(),
        scope: CertifiedScope::TypedModel,
        claim: CandidateClaim::Violation {
            key: keys[0].clone(),
            origin: model("two_proc"),
            trace: digest('d'),
            receipt: digest('c'),
        },
    };
    assert_eq!(
        accept(candidate, checked(), &expected(&id, &inv)),
        Err(EvidenceError::Rejected(Rejection::CrossedOrigin(Box::new(model("two_proc")))))
    );
}

#[test]
fn a_safe_claim_needs_the_checker_to_accept_that_receipt() {
    let keys = safety(&keys());
    let inv = inventory(&keys);
    let id = identity("one_proc");
    let outcomes = [
        (CheckerVerdict::not_run(), EvidenceError::Missing),
        (CheckerVerdict::timed_out(), EvidenceError::TimedOut),
        (
            CheckerVerdict::from_process(digest('c'), None, b""),
            EvidenceError::ToolFailure { exit: None },
        ),
        (
            CheckerVerdict::from_process(digest('c'), Some(1), b"uncertified: lowering mismatch\n"),
            EvidenceError::Rejected(Rejection::CheckerRefused(text("lowering mismatch"))),
        ),
        (
            CheckerVerdict::from_process(digest('f'), Some(0), b"certified\n"),
            EvidenceError::Rejected(Rejection::Receipt {
                candidate: digest('c'),
                checker: digest('f'),
            }),
        ),
    ];
    for (checker, error) in outcomes {
        assert_eq!(accept(safe_candidate(keys.clone()), checker, &expected(&id, &inv)), Err(error));
    }
}

#[test]
fn a_refusal_the_checker_accepted_is_a_contradiction() {
    let keys = keys();
    let inv = inventory(&keys);
    let id = identity("one_proc");
    let candidate = CertificationCandidate {
        identity: id.clone(),
        scope: CertifiedScope::TypedModel,
        claim: CandidateClaim::Inconclusive { obligation: text("memory") },
    };
    assert_eq!(
        accept(candidate, checked(), &expected(&id, &inv)),
        Err(EvidenceError::Rejected(Rejection::CheckerContradiction))
    );
}

#[test]
fn a_certificate_for_another_run_does_not_assemble() {
    let keys = safety(&keys());
    let other = identity("one_proc");
    let inv = inventory(&keys);
    let mut id = other.clone();
    id.invocation = text("run-0002");
    let certification =
        accept(safe_candidate(keys.clone()), checked(), &expected(&other, &inv)).unwrap();
    let result = VerificationReport::assemble(
        id,
        inventory(&keys),
        RunScope::Model,
        fresh(),
        engine_pass(&keys).0,
        engine_mandatory(),
        certification,
    );
    assert_eq!(result, Err(EvidenceError::Coverage(CoverageError::Identity)));
}

// ---- wire ------------------------------------------------------------------------------------

#[test]
fn a_certification_record_round_trips_to_the_same_candidate() {
    let candidates = [
        safe_candidate(safety(&keys())),
        CertificationCandidate {
            identity: identity("one_proc"),
            scope: CertifiedScope::SourceModel,
            claim: CandidateClaim::Violation {
                key: keys()[1].clone(),
                origin: model("one_proc"),
                trace: digest('d'),
                receipt: digest('c'),
            },
        },
        CertificationCandidate {
            identity: identity("one_proc"),
            scope: CertifiedScope::TypedModel,
            claim: CandidateClaim::Unsupported {
                reason: text("past operator once"),
                affected: vec![keys()[2].clone()],
            },
        },
    ];
    for candidate in candidates {
        let json = serde_json::to_string(&CertificationRecord::of(&candidate)).unwrap();
        assert_eq!(wire::decode_certification(&json), Ok(candidate));
    }
}

#[test]
fn a_report_record_round_trips() {
    let keys = keys();
    let mut claims = engine_pass(&keys).0;
    claims[2] = ClaimResult::new(
        keys[2].clone(),
        vec![DependencyResult { setting: Setting::Fairness, status: DependencyStatus::Applied }],
        EngineObservation::established(),
        Some(LeanObservation {
            status: ClaimStatus::Unsupported(UnsupportedReason::Translation {
                detail: text("generic function map_seq"),
            }),
            route: EvaluationRoute::Executable,
        }),
    );
    let report = report_with(&keys, claims, certified_safe(&keys));
    let record = ReportRecord::of(&report);
    let json = serde_json::to_string(&record).unwrap();
    let decoded: ReportRecord = serde_json::from_str(&json).unwrap();
    assert_eq!(decoded, record);
    assert_eq!(decoded.schema, wire::REPORT_SCHEMA);
    assert_eq!(decoded.engine_outcome, wire::EngineAggregate::EngineComplete);
    assert_eq!(decoded.outcome, Aggregate::PartialSafety);
    assert_eq!((decoded.certified_claims, decoded.named_claims), (2, 3));
    let value: serde_json::Value = serde_json::from_str(&json).unwrap();
    assert_eq!(value["engine_outcome"], "engine_complete");
    assert_eq!(value["outcome"], "partial_safety");
}

#[test]
fn invalid_identity_components_do_not_decode() {
    assert!(Digest::parse(&"A".repeat(64)).is_err());
    assert!(Digest::parse("abc").is_err());
    assert!(EntryPath::parse("../escape.spock").is_err());
    assert!(EntryPath::parse("/abs.spock").is_err());
    assert!(QualifiedName::parse("State::").is_err());
    assert!(Text::parse(" padded").is_err());
    let mut value =
        serde_json::to_value(key("one_proc", ClaimKind::Invariant, "a::b", 0, 1)).unwrap();
    value["model"]["entry"] = "spec/../x.spock".into();
    assert!(serde_json::from_value::<RequestKey>(value).is_err());
}

/// A record that says `safe` with all the right shapes. Raw JSON from here on.
fn safe_json() -> serde_json::Value {
    serde_json::to_value(CertificationRecord::of(&safe_candidate(safety(&keys())))).unwrap()
}

#[test]
fn a_record_claiming_acceptance_is_malformed() {
    let mut value = safe_json();
    value["accepted"] = true.into();
    assert!(matches!(
        wire::decode_certification(&value.to_string()),
        Err(EvidenceError::Malformed(_))
    ));
    let mut value = safe_json();
    value["outcome"]["certified"] = true.into();
    assert!(matches!(
        wire::decode_certification(&value.to_string()),
        Err(EvidenceError::Malformed(_))
    ));
}

#[test]
fn legacy_and_unknown_schemas_are_malformed_not_downgraded() {
    for schema in ["vrai.property-ledger/1", "vrai.certification/2", ""] {
        let mut value = safe_json();
        value["schema"] = schema.into();
        assert!(matches!(
            wire::decode_certification(&value.to_string()),
            Err(EvidenceError::Malformed(_))
        ));
    }
    let collector = r#"{"certification":"certified","evidence":"cc","scope":"typed safety"}"#;
    assert!(matches!(wire::decode_certification(collector), Err(EvidenceError::Malformed(_))));
}

#[test]
fn a_well_formed_safe_record_is_only_a_candidate() {
    let keys = safety(&keys());
    let inv = inventory(&keys);
    let id = identity("one_proc");
    let candidate = wire::decode_certification(&safe_json().to_string()).unwrap();
    // Without the checker's own verdict, the record's word is not evidence.
    assert_eq!(
        accept(candidate.clone(), CheckerVerdict::not_run(), &expected(&id, &inv)),
        Err(EvidenceError::Missing)
    );
    // With it, but for another invocation, still not.
    let mut other = id.clone();
    other.invocation = text("run-0002");
    assert_eq!(
        accept(candidate, checked(), &expected(&other, &inv)),
        Err(EvidenceError::Rejected(Rejection::Identity))
    );
}

#[test]
fn an_engine_deadlock_against_a_certified_safe_model_is_a_contradiction() {
    let keys = safety(&keys());
    let mut mandatory = engine_mandatory();
    let deadlock = mandatory.iter_mut().find(|m| m.obligation == Mandatory::Deadlock).unwrap();
    deadlock.engine = EngineObservation::reported_violation(RawViolation {
        exit: 11,
        reported: text("deadlock"),
    });
    let report = VerificationReport::assemble(
        identity("one_proc"),
        inventory(&keys),
        RunScope::Model,
        RawExecution { exit: Some(11), cached: false },
        engine_pass(&keys).0,
        mandatory,
        certified_safe(&keys),
    )
    .unwrap();
    let verdict = strict(Ok(&report), CertifiedScope::TypedModel);
    assert!(matches!(
        &verdict,
        StrictVerdict::Evidence(StrictFailure::Contradictions(c))
            if c.len() == 1 && c[0].subject == Subject::Mandatory(Mandatory::Deadlock)
    ));
    assert_eq!(verdict.exit_code(), EXIT_EVIDENCE);
}

#[test]
fn a_replay_of_another_property_than_the_engine_reported_is_a_contradiction() {
    let keys = keys();
    let id = identity("one_proc");
    let inv = inventory(&keys);
    let candidate = CertificationCandidate {
        identity: id.clone(),
        scope: CertifiedScope::TypedModel,
        claim: CandidateClaim::Violation {
            key: keys[1].clone(),
            origin: model("one_proc"),
            trace: digest('d'),
            receipt: digest('c'),
        },
    };
    let certification = accept(candidate, checked(), &expected(&id, &inv)).unwrap();
    let mut claims = engine_pass(&keys).0;
    claims[0] = ClaimResult::new(
        keys[0].clone(),
        vec![],
        EngineObservation::reported_violation(RawViolation {
            exit: 12,
            reported: text("State::count_ok"),
        }),
        None,
    );
    let report = report_with(&keys, claims, certification);
    let verdict = strict(Ok(&report), CertifiedScope::TypedModel);
    assert!(matches!(
        &verdict,
        StrictVerdict::Evidence(StrictFailure::Contradictions(c))
            if c.iter().any(|c| c.subject == Subject::Claim(keys[0].clone()))
    ));
    assert_eq!(verdict.exit_code(), EXIT_EVIDENCE);
}

#[test]
fn a_model_with_no_named_requests_completes_on_certified_mandatory_checks() {
    let keys: Vec<RequestKey> = vec![];
    let report = report_with(&keys, vec![], certified_safe(&keys));
    assert_eq!(report.outcome(), CertifiedOutcome(Aggregate::Complete));
    assert_eq!(strict(Ok(&report), CertifiedScope::TypedModel).exit_code(), EXIT_CERTIFIED);
}

#[test]
fn a_certificate_over_an_incomplete_engine_run_is_not_strict_success() {
    let keys = safety(&keys());
    let mut claims = engine_pass(&keys).0;
    claims[1] = ClaimResult::new(
        keys[1].clone(),
        vec![],
        EngineObservation::unknown(UnknownReason::Budget { resource: text("max distinct") }),
        None,
    );
    let report = report_with(&keys, claims, certified_safe(&keys));
    assert_eq!(report.outcome(), CertifiedOutcome(Aggregate::Complete));
    assert_eq!(
        strict(Ok(&report), CertifiedScope::TypedModel),
        StrictVerdict::Incomplete(CertifiedOutcome(Aggregate::Complete), RunScope::Model)
    );
}

// ---- review of 363949e8e -----------------------------------------------------------------------

#[test]
fn a_failing_raw_engine_exit_is_never_strict_success() {
    let keys = safety(&keys());
    // `None`: no search ran, so nothing the engine said can back a certificate either.
    for exit in [Some(10), Some(11), Some(12), Some(13), Some(20), Some(150), Some(7), None] {
        let (claims, mandatory) = engine_pass(&keys);
        let report = VerificationReport::assemble(
            identity("one_proc"),
            inventory(&keys),
            RunScope::Model,
            RawExecution { exit, cached: false },
            claims,
            mandatory,
            certified_safe(&keys),
        )
        .unwrap();
        let verdict = strict(Ok(&report), CertifiedScope::TypedModel);
        assert_ne!(verdict.exit_code(), EXIT_CERTIFIED, "raw exit {exit:?}: {verdict:?}");
    }
}

#[test]
fn an_accepted_certificate_does_not_move_to_another_inventory() {
    let all = keys();
    let id = identity("one_proc");
    let wide = inventory(&all);
    let certification =
        accept(safe_candidate(safety(&all)), checked(), &expected(&id, &wide)).unwrap();
    let narrow = safety(&all);
    let (claims, mandatory) = engine_pass(&narrow);
    let moved = VerificationReport::assemble(
        id.clone(),
        inventory(&narrow),
        RunScope::Model,
        fresh(),
        claims,
        mandatory,
        certification.clone(),
    );
    assert!(moved.is_err(), "{moved:?}");
    let fewer = RequestInventory::new(
        model("one_proc"),
        all.iter().cloned().map(resolved).collect(),
        BTreeSet::from([Mandatory::Initialization]),
    )
    .unwrap();
    let dropped = VerificationReport::assemble(
        id,
        fewer,
        RunScope::Model,
        fresh(),
        engine_pass(&all).0,
        vec![MandatoryResult {
            obligation: Mandatory::Initialization,
            engine: EngineObservation::established(),
            lean: None,
        }],
        certification,
    );
    assert!(dropped.is_err(), "{dropped:?}");
}

#[test]
fn a_certified_replay_promotes_only_the_engine_violation_it_replayed() {
    let keys = keys();
    let id = identity("one_proc");
    let inv = inventory(&keys);
    let candidate = CertificationCandidate {
        identity: id.clone(),
        scope: CertifiedScope::TypedModel,
        claim: CandidateClaim::Violation {
            key: keys[0].clone(),
            origin: model("one_proc"),
            trace: digest('d'),
            receipt: digest('c'),
        },
    };
    let certification = accept(candidate, checked(), &expected(&id, &inv)).unwrap();
    let mut claims = engine_pass(&keys).0;
    claims[0] = ClaimResult::new(
        keys[0].clone(),
        vec![],
        EngineObservation::reported_violation(RawViolation {
            exit: 12,
            reported: text("State::count_ok"),
        }),
        None,
    );
    let report = report_with(&keys, claims, certification);
    assert_eq!(report.engine_outcome(), EngineOutcome(Aggregate::Failure));
    let record = ReportRecord::of(&report);
    assert_eq!(record.claims[0].engine, ClaimStatus::Refuted);
    assert_eq!(record.claims[1].engine, ClaimStatus::Established);
}

#[test]
fn duplicate_binding_names_do_not_decode() {
    let json = serde_json::to_string(&identity("one_proc")).unwrap();
    assert!(json.contains(r#""N":"2""#), "{json}");
    let duplicated = json.replace(r#""N":"2""#, r#""N":"3","N":"2""#);
    assert!(serde_json::from_str::<RunIdentity>(&duplicated).is_err(), "{duplicated}");
    let mut setup = serde_json::to_value(&identity("one_proc").certification).unwrap();
    setup["assumptions"] = serde_json::json!(["compiled evaluation", "compiled evaluation"]);
    assert!(serde_json::from_value::<CertificationSetup>(setup).is_err());
}

#[test]
fn the_report_record_keeps_the_lean_observation_tier() {
    let keys = keys();
    let report = report_with(&keys, engine_pass(&keys).0, certified_safe(&keys));
    let value = serde_json::to_value(ReportRecord::of(&report)).unwrap();
    assert_eq!(value["schema"], "vrai.evidence-report/1");
    assert_eq!(value["lean_outcome"], "lean_incomplete", "{value}");
    assert!(value["mandatory"][0].get("lean").is_some(), "{value}");
}

#[test]
fn lean_observations_are_shown_as_their_own_tier_and_never_certify() {
    let keys = safety(&keys());
    let lean = LeanObservation { status: ClaimStatus::Established, route: EvaluationRoute::Native };
    let claims = keys
        .iter()
        .map(|k| {
            ClaimResult::new(
                k.clone(),
                vec![],
                EngineObservation::established(),
                Some(lean.clone()),
            )
        })
        .collect();
    let mandatory = mandatory()
        .into_iter()
        .map(|obligation| MandatoryResult {
            obligation,
            engine: EngineObservation::established(),
            lean: Some(lean.clone()),
        })
        .collect();
    let report = VerificationReport::assemble(
        identity("one_proc"),
        inventory(&keys),
        RunScope::Model,
        fresh(),
        claims,
        mandatory,
        Certification::NotRequested,
    )
    .unwrap();
    assert_eq!(report.lean_outcome(), LeanOutcome(Aggregate::Complete));
    assert_eq!(report.lean_outcome().as_str(), "lean_complete");
    assert_eq!(report.outcome(), CertifiedOutcome(Aggregate::Incomplete));
    assert_eq!(strict(Ok(&report), CertifiedScope::TypedModel).exit_code(), EXIT_EVIDENCE);
    let record = ReportRecord::of(&report);
    assert_eq!(record.lean_outcome, wire::LeanAggregate::LeanComplete);
    assert_eq!(record.mandatory[0].lean, Some(lean));
}

#[test]
fn only_the_exact_checker_protocol_accepts() {
    let keys = safety(&keys());
    let id = identity("one_proc");
    let inv = inventory(&keys);
    for (exit, stdout) in [
        (Some(1), &b"certified\n"[..]),
        (Some(0), &b"certified"[..]),
        (Some(0), &b"certified\nextra\n"[..]),
        (Some(0), &b"uncertified: no\n"[..]),
        (None, &b"certified\n"[..]),
        (Some(1), &b"uncertified: \n"[..]),
    ] {
        let verdict = CheckerVerdict::from_process(digest('c'), exit, stdout);
        let result = accept(safe_candidate(keys.clone()), verdict, &expected(&id, &inv));
        assert!(result.is_err(), "{exit:?} {stdout:?}: {result:?}");
    }
}

#[test]
fn replay_promotion_reads_only_the_reports_own_observation() {
    let keys = keys();
    let id = identity("one_proc");
    let inv = inventory(&keys);
    let candidate = CertificationCandidate {
        identity: id.clone(),
        scope: CertifiedScope::TypedModel,
        claim: CandidateClaim::Violation {
            key: keys[0].clone(),
            origin: model("one_proc"),
            trace: digest('d'),
            receipt: digest('c'),
        },
    };
    let certification = accept(candidate, checked(), &expected(&id, &inv)).unwrap();
    // This run's engine established the request; another run with the same keys reported a
    // violation of it. The other run's observation is not this report's to promote.
    let report = report_with(&keys, engine_pass(&keys).0, certification);
    let foreign = ClaimResult::new(
        keys[0].clone(),
        vec![],
        EngineObservation::reported_violation(RawViolation {
            exit: 12,
            reported: text("State::count_ok"),
        }),
        None,
    );
    assert_eq!(report.engine_status(foreign.key()), Some(ClaimStatus::Established));
}
