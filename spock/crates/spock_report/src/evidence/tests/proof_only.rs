use crate::evidence::proof_only::{
    Candidate, Conclusion, Domain, Method, Policy, Process, Report, Schema, Scope, Statement,
    assess,
};
use crate::evidence::tests::{digest, identity, keys, mandatory, model, resolved, safety, text};
use crate::evidence::{
    EXIT_CERTIFIED, EXIT_INCOMPLETE, EXIT_VIOLATION, EvidenceError, Mandatory, RequestInventory,
    RunIdentity, wire,
};

fn run() -> RunIdentity {
    let mut run = identity("one_proc");
    run.model.binding.bindings.clear();
    run.tools.checker = Some(text("pinned verifier"));
    let setup = run.certification.as_mut().unwrap();
    setup.toolchain = text("leanprover/lean4:v4.37.0");
    setup.strategy = text("finite");
    setup.assumptions = [text("stock Lean kernel")].into();
    run
}

fn fixture() -> (RunIdentity, RequestInventory, Candidate) {
    let run = run();
    let mut goals = safety(&keys());
    for goal in &mut goals {
        goal.model = run.model.clone();
    }
    let requests = goals.iter().cloned().map(resolved).collect();
    let inventory = RequestInventory::new(run.model.clone(), requests, mandatory()).unwrap();
    let claim = Conclusion::Safe { covered: goals, mandatory: mandatory(), obligations: 4 };
    let candidate = Candidate {
        schema: Schema::V2,
        policy: Policy::ProofOnly,
        scope: Scope::SurfaceAndCore,
        domain: Domain::Instance,
        identity: run.clone(),
        conclusion: claim,
    };
    (run, inventory, candidate)
}

fn output(inventory: &RequestInventory, candidate: &Candidate) -> Vec<u8> {
    serde_json::to_vec(&Statement {
        receipt: digest('c'),
        requests: inventory.requests().to_vec(),
        mandatory: inventory.mandatory().clone(),
        checked: candidate.clone(),
    })
    .unwrap()
}

fn verify(
    run: &RunIdentity,
    inventory: &RequestInventory,
    candidate: Candidate,
    stdout: &[u8],
) -> Result<Report, EvidenceError> {
    let process = Process::Finished { sent: digest('c'), exit: Some(0), stdout };
    assess(run, inventory, candidate, process)
}

#[test]
fn kernel_coverage_completes_without_an_engine_or_a_v1_success() {
    let (run, inventory, candidate) = fixture();
    let record = serde_json::to_string(&candidate).unwrap();
    assert!(wire::decode_certification(&record).is_err());
    let report = verify(
        &run,
        &inventory,
        serde_json::from_str(&record).unwrap(),
        &output(&inventory, &candidate),
    )
    .expect("checked every requested and mandatory item");
    assert_eq!(report.exit_code(), EXIT_CERTIFIED);
    assert_eq!(report.method(), Some(Method::FiniteClosure));
    let json = serde_json::to_value(&report).unwrap();
    assert_eq!(json["schema"], "vrai.evidence-report/2");
    assert_eq!(json["policy"], "proof_only");
    assert_eq!(json["scope"], "surface_and_core");
    assert_eq!(json["domain"], "instance");
    assert_eq!(json["method"], "finite_closure");
    assert_eq!(json["engine"], "not_run");
    assert_eq!(json["verifier"], "stock_lean_kernel");
    assert_eq!(json["receipt"], digest('c').as_str());
    assert_eq!(json["claims"].as_array().unwrap().len(), 2);
    assert_eq!(json["mandatory"].as_array().unwrap().len(), 2);
    assert_eq!(json["claims"][1]["status"], "established");
    assert_eq!(json["mandatory"][0]["status"], "established");
}

#[test]
fn the_receipt_cannot_be_taken_from_v1_or_the_proposer() {
    let (run, inventory, candidate) = fixture();
    for stdout in [b"certified\n".as_slice(), &serde_json::to_vec(&candidate).unwrap()] {
        assert!(verify(&run, &inventory, candidate.clone(), stdout).is_err());
    }
    assert!(assess(&run, &inventory, candidate, Process::NotRun).is_err());
}

#[test]
fn replay_refutes_only_its_actual_occurrence() {
    let (mut run, inventory, mut candidate) = fixture();
    run.certification.as_mut().unwrap().strategy = text("replay");
    candidate.identity = run.clone();
    let key = inventory.requests()[0].key.clone();
    candidate.conclusion = Conclusion::Violation {
        key: Box::new(key),
        origin: run.model.clone(),
        trace: digest('d'),
        size: None,
        slot: 1,
    };
    let bytes = output(&inventory, &candidate);
    let report = verify(&run, &inventory, candidate.clone(), &bytes).unwrap();
    assert_eq!(report.exit_code(), EXIT_VIOLATION);
    assert_eq!(report.method(), Some(Method::Replay));
    let json = serde_json::to_value(report).unwrap();
    assert_eq!(json["claims"][0]["status"], "refuted");
    assert_eq!(json["claims"][1]["status"], "unchecked");
    assert_eq!(json["mandatory"][0]["status"], "unchecked");
    assert_eq!(json["conclusion"]["trace"], digest('d').as_str());
    for i in 0..3 {
        let mut changed = candidate.clone();
        let Conclusion::Violation { trace, slot, key, .. } = &mut changed.conclusion else {
            unreachable!()
        };
        match i {
            0 => *trace = digest('e'),
            1 => *slot = 0,
            _ => **key = inventory.requests()[1].key.clone(),
        }
        assert!(verify(&run, &inventory, changed, &bytes).is_err());
    }
    let Conclusion::Violation { origin, .. } = &mut candidate.conclusion else { unreachable!() };
    *origin = model("another");
    assert!(verify(&run, &inventory, candidate.clone(), &output(&inventory, &candidate)).is_err());
}

#[test]
fn refusals_and_open_goals_are_distinct_and_neither_can_hide_a_failed_verifier() {
    let (run, inventory, mut candidate) = fixture();
    for (conclusion, kind) in [
        (
            Conclusion::Unsupported {
                reason: text("unhandled setting"),
                affected: vec![inventory.requests()[0].key.clone()],
            },
            "unsupported",
        ),
        (
            Conclusion::Inconclusive { obligation: text("closure: limit 1024 states") },
            "inconclusive",
        ),
    ] {
        candidate.conclusion = conclusion;
        let report = assess(&run, &inventory, candidate.clone(), Process::NotRun).unwrap();
        assert_eq!(report.exit_code(), EXIT_INCOMPLETE);
        assert_eq!(report.method(), None);
        let json = serde_json::to_value(report).unwrap();
        assert_eq!(json["conclusion"]["status"], kind);
        assert!(json["receipt"].is_null());
        assert!(
            verify(&run, &inventory, candidate.clone(), &output(&inventory, &candidate)).is_err()
        );
        assert!(matches!(
            assess(&run, &inventory, candidate.clone(), Process::TimedOut),
            Err(EvidenceError::TimedOut)
        ));
    }
}

#[test]
fn only_complete_nonvacuous_coverage_can_pass() {
    let (run, inventory, candidate) = fixture();
    for i in 0..5 {
        let mut changed = candidate.clone();
        let Conclusion::Safe { covered, mandatory, obligations } = &mut changed.conclusion else {
            unreachable!()
        };
        match i {
            0 => *obligations = 0,
            1 => {
                mandatory.remove(&Mandatory::Deadlock);
            }
            2 => {
                mandatory.insert(Mandatory::Constraints);
            }
            3 => {
                covered.pop();
            }
            _ => covered[1] = covered[0].clone(),
        }
        assert!(verify(&run, &inventory, changed.clone(), &output(&inventory, &changed)).is_err());
    }
    let mut all = keys();
    for key in &mut all {
        key.model = run.model.clone();
    }
    let extra = RequestInventory::new(
        run.model.clone(),
        all.into_iter().map(resolved).collect(),
        mandatory(),
    )
    .unwrap();
    assert!(verify(&run, &extra, candidate.clone(), &output(&extra, &candidate)).is_err());
}

#[test]
fn an_empty_named_inventory_still_needs_initialization_and_the_exact_mandatory_set() {
    let (run, _, mut candidate) = fixture();
    let inventory = RequestInventory::new(run.model.clone(), vec![], mandatory()).unwrap();
    candidate.conclusion =
        Conclusion::Safe { covered: vec![], mandatory: mandatory(), obligations: 2 };
    assert_eq!(
        verify(&run, &inventory, candidate.clone(), &output(&inventory, &candidate))
            .unwrap()
            .exit_code(),
        EXIT_CERTIFIED
    );
    let only_deadlock = [Mandatory::Deadlock].into();
    let inventory = RequestInventory::new(run.model.clone(), vec![], only_deadlock).unwrap();
    candidate.conclusion = Conclusion::Safe {
        covered: vec![],
        mandatory: inventory.mandatory().clone(),
        obligations: 1,
    };
    assert!(verify(&run, &inventory, candidate.clone(), &output(&inventory, &candidate)).is_err());
}

#[test]
fn a_failing_checker_cannot_use_good_output_to_certify() {
    let (run, inventory, candidate) = fixture();
    let stdout = output(&inventory, &candidate);
    for exit in [None, Some(1), Some(150)] {
        let process = Process::Finished { sent: digest('c'), exit, stdout: &stdout };
        assert!(matches!(
            assess(&run, &inventory, candidate.clone(), process),
            Err(EvidenceError::ToolFailure { exit: observed }) if observed == exit
        ));
    }
    let crossed = Process::Finished { sent: digest('e'), exit: Some(0), stdout: &stdout };
    assert!(assess(&run, &inventory, candidate.clone(), crossed).is_err());
    let mut stale = run.clone();
    stale.invocation = text("new-run");
    assert!(verify(&stale, &inventory, candidate.clone(), &stdout).is_err());
    let mut doubled = stdout.clone();
    doubled.extend_from_slice(&stdout);
    assert!(verify(&run, &inventory, candidate, &doubled).is_err());
}

#[test]
fn replay_only_or_legacy_strategies_cannot_prove_safety() {
    let (mut run, inventory, mut candidate) = fixture();
    for strategy in ["replay", "cover or replay"] {
        run.certification.as_mut().unwrap().strategy = text(strategy);
        candidate.identity = run.clone();
        assert!(
            verify(&run, &inventory, candidate.clone(), &output(&inventory, &candidate)).is_err()
        );
    }
}

#[test]
fn an_unchanged_violation_cannot_move_to_an_inventory_with_different_siblings() {
    let (run, inventory, mut candidate) = fixture();
    candidate.conclusion = Conclusion::Violation {
        key: Box::new(inventory.requests()[0].key.clone()),
        origin: run.model.clone(),
        trace: digest('d'),
        size: None,
        slot: 0,
    };
    let bytes = output(&inventory, &candidate);
    assert_eq!(
        verify(&run, &inventory, candidate.clone(), &bytes).unwrap().method(),
        Some(Method::Replay)
    );
    let mut claims = inventory.requests().to_vec();
    claims[1].key.specialization.push(text("Nat"));
    let different = RequestInventory::new(run.model.clone(), claims, mandatory()).unwrap();
    assert!(verify(&run, &different, candidate.clone(), &bytes).is_err());
    let different = RequestInventory::new(
        run.model.clone(),
        inventory.requests().to_vec(),
        [Mandatory::Initialization].into(),
    )
    .unwrap();
    assert!(verify(&run, &different, candidate, &bytes).is_err());
}

#[test]
fn wire_cannot_change_policy_version_domain_scope_or_assert_its_own_verdict() {
    let (_, _, candidate) = fixture();
    for (field, value) in [
        ("schema", "vrai.certification/1"),
        ("policy", "strict"),
        ("domain", "every_n"),
        ("scope", "typed_model"),
        ("verifier", "stock_lean_kernel"),
    ] {
        let mut record = serde_json::to_value(&candidate).unwrap();
        record[field] = value.into();
        assert!(serde_json::from_value::<Candidate>(record).is_err(), "{field}");
    }
}

fn unresolved_sibling() -> (RunIdentity, RequestInventory, Candidate) {
    let (run, inventory, candidate) = fixture();
    let mut requests = inventory.requests().to_vec();
    requests[1].resolution =
        crate::evidence::Resolution::Unresolved { reason: text("missing specialization") };
    let inventory = RequestInventory::new(run.model.clone(), requests, mandatory()).unwrap();
    (run, inventory, candidate)
}

#[test]
fn unresolved_request_precedes_an_open_obligation() {
    let (run, inventory, mut candidate) = unresolved_sibling();
    candidate.conclusion = Conclusion::Inconclusive { obligation: text("state cap") };
    let report = assess(&run, &inventory, candidate, Process::NotRun).unwrap();
    let json = serde_json::to_value(&report).unwrap();
    assert_eq!(json["claims"][1]["why"]["reason"], "unresolved");
    assert_eq!(json["claims"][1]["why"]["detail"], "missing specialization");
    assert_eq!(json["claims"][0]["status"], "unknown");
    assert_eq!(
        report.conclusion(),
        &Conclusion::Unsupported {
            reason: text("missing specialization"),
            affected: vec![inventory.requests()[1].key.clone()],
        }
    );
}

#[test]
fn a_verified_counterexample_keeps_the_unresolved_sibling_visible() {
    let (run, inventory, mut candidate) = unresolved_sibling();
    candidate.conclusion = Conclusion::Violation {
        key: Box::new(inventory.requests()[0].key.clone()),
        origin: run.model.clone(),
        trace: digest('d'),
        size: None,
        slot: 0,
    };
    let report =
        verify(&run, &inventory, candidate.clone(), &output(&inventory, &candidate)).unwrap();
    let json = serde_json::to_value(&report).unwrap();
    assert_eq!(report.exit_code(), EXIT_VIOLATION);
    assert_eq!(json["claims"][0]["status"], "refuted");
    assert_eq!(json["claims"][1]["status"], "unsupported");
    assert_eq!(json["claims"][1]["why"]["reason"], "unresolved");
    assert_eq!(json["claims"][1]["why"]["detail"], "missing specialization");
}

#[test]
fn replay_of_a_required_check_needs_its_own_policy_and_preserves_named_goals() {
    use crate::evidence::proof_only::FailureKind;
    let (run, inventory, mut candidate) = fixture();
    let attack = |failure| Conclusion::RequiredViolation {
        origin: run.model.clone(),
        trace: digest('a'),
        size: None,
        failure,
    };
    candidate.conclusion = attack(FailureKind::Deadlock);
    let report =
        verify(&run, &inventory, candidate.clone(), &output(&inventory, &candidate)).unwrap();
    assert_eq!(report.exit_code(), EXIT_VIOLATION);
    let json = serde_json::to_value(report).unwrap();
    assert_eq!(json["claims"][0]["status"], "unchecked");
    assert_eq!(json["mandatory"][1]["status"], "refuted");
    let missing = RequestInventory::new(
        run.model.clone(),
        inventory.requests().to_vec(),
        [Mandatory::Initialization].into(),
    )
    .unwrap();
    assert!(verify(&run, &missing, candidate.clone(), &output(&missing, &candidate)).is_err());
    candidate.conclusion = attack(FailureKind::Generated);
    assert!(verify(&run, &missing, candidate.clone(), &output(&missing, &candidate)).is_err());
    for failure in [FailureKind::StepFault, FailureKind::PredicateFault { slot: 0 }] {
        candidate.conclusion = attack(failure);
        let report =
            verify(&run, &inventory, candidate.clone(), &output(&inventory, &candidate)).unwrap();
        assert_eq!(report.exit_code(), EXIT_VIOLATION);
        let json = serde_json::to_value(report).unwrap();
        assert_eq!(json["claims"][0]["status"], "unchecked");
    }
}

#[test]
fn an_induction_certificate_cannot_change_domain_or_claim_a_replay() {
    use crate::evidence::Name;
    let (mut run, inventory, mut candidate) = fixture();
    let family = Domain::PositiveAtoms { carrier: Name::parse("Actor").unwrap() };
    for (strategy, domain, method) in [
        ("inductive", Domain::Instance, Method::Induction),
        ("parametric", family.clone(), Method::ParametricInduction),
    ] {
        run.certification.as_mut().unwrap().strategy = text(strategy);
        candidate.identity = run.clone();
        candidate.domain = domain.clone();
        let checked = |c: Candidate| verify(&run, &inventory, c.clone(), &output(&inventory, &c));
        assert_eq!(checked(candidate.clone()).unwrap().method(), Some(method));
        let mut crossed = candidate.clone();
        crossed.domain = if domain == Domain::Instance { family.clone() } else { Domain::Instance };
        assert!(checked(crossed).is_err());
        let mut violation = candidate.clone();
        violation.conclusion = Conclusion::Violation {
            key: Box::new(inventory.requests()[0].key.clone()),
            origin: run.model.clone(),
            trace: digest('d'),
            size: None,
            slot: 0,
        };
        assert!(checked(violation).is_err());
    }
}

#[test]
fn family_replay_needs_the_checked_positive_size_and_matching_domain() {
    use crate::evidence::Name;
    let (mut run, inventory, mut candidate) = fixture();
    run.certification.as_mut().unwrap().strategy = text("replay");
    candidate.identity = run.clone();
    candidate.domain = Domain::PositiveAtoms { carrier: Name::parse("Actor").unwrap() };
    let violation = |size| Conclusion::Violation {
        key: Box::new(inventory.requests()[0].key.clone()),
        origin: run.model.clone(),
        trace: digest('d'),
        slot: 0,
        size: std::num::NonZeroU64::new(size),
    };
    candidate.conclusion = violation(2);
    let bytes = output(&inventory, &candidate);
    assert_eq!(
        verify(&run, &inventory, candidate.clone(), &bytes).unwrap().exit_code(),
        EXIT_VIOLATION
    );
    let mut malformed = serde_json::to_value(&candidate).unwrap();
    malformed["conclusion"]["size"] = 0.into();
    assert!(serde_json::from_value::<Candidate>(malformed).is_err());
    candidate.conclusion = violation(3);
    assert!(verify(&run, &inventory, candidate.clone(), &bytes).is_err());
    candidate.conclusion = violation(0);
    assert!(verify(&run, &inventory, candidate.clone(), &output(&inventory, &candidate)).is_err());
    candidate.conclusion = violation(2);
    candidate.domain = Domain::Instance;
    assert!(verify(&run, &inventory, candidate.clone(), &output(&inventory, &candidate)).is_err());
}
