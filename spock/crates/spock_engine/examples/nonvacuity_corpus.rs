//! F0017 / #560. Run the same bounded engine policy as prove on the F0023
//! inventory, without charging the SMT solver for a second proof of each model.
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

use spock_engine::nonvacuity::{Activation, Analysis, Policy, check};

#[derive(Default)]
struct Request<'a> {
    fairness: bool,
    temporal: BTreeSet<&'a str>,
    refusal: Option<&'a str>,
}

fn inventory() -> Result<BTreeMap<&'static str, Request<'static>>, String> {
    let mut models = BTreeMap::new();
    for line in include_str!("../../../../ci/props_expected.txt").lines() {
        if !line.starts_with("examples/") && !line.starts_with("specs/") {
            continue;
        }
        let fields: Vec<_> = line.split(" | ").collect();
        let &[key, claim, settings, _, rust] = fields.as_slice() else {
            return Err(format!("invalid inventory row {line}"));
        };
        if claim == "model" {
            let mut request =
                Request { fairness: settings.contains("fair=1/"), ..Request::default() };
            if settings.starts_with("unlowered") {
                request.refusal = Some(rust.strip_prefix("unsupported:").ok_or(line)?);
            }
            if models.insert(key, request).is_some() {
                return Err(format!("duplicate model {key}"));
            }
        } else if let Some(name) = claim.strip_prefix("temporal ")
            && !models.get_mut(key).ok_or(line)?.temporal.insert(name)
        {
            return Err(format!("duplicate request {line}"));
        }
    }
    let fair = models.values().filter(|r| r.fairness).count();
    let temporal: usize = models.values().map(|r| r.temporal.len()).sum();
    if (models.len(), fair, temporal) != (294, 104, 155) {
        return Err(format!(
            "inventory changed: {} models, {fair} fair, {temporal} temporal",
            models.len()
        ));
    }
    Ok(models)
}

#[derive(Default, Debug, PartialEq, Eq)]
struct Counts {
    refused: usize,
    excluded: usize,
    budget: usize,
    violations: usize,
    complete: usize,
    fair_complete: usize,
    temporal_complete: usize,
    temporal_active: usize,
    passed: usize,
    blocked: Vec<String>,
    missing: Vec<String>,
}

fn run(key: &str, request: &Request, counts: &mut Counts) -> Result<(), String> {
    let (spec, model) = key.split_once(' ').ok_or(key)?;
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join(spec);
    let text = fs::read_to_string(&path).map_err(|e| format!("{key}: {e}"))?;
    let program = match spock_types::load(path.to_str().ok_or(key)?, &text, Some(model)) {
        Err(error)
            if request.refusal == Some(error.message.as_str())
                && !request.fairness
                && request.temporal.is_empty() =>
        {
            println!("{key}: unavailable ({})", error.message);
            counts.refused += 1;
            return Ok(());
        }
        Err(error) => return Err(format!("{key}: {}", error.message)),
        Ok(p) => p,
    };
    let m = &program.model;
    if request.refusal.is_some() || m.name != model || request.fairness == m.fairness.is_empty() {
        return Err(format!("{key}: changed model or fairness"));
    }
    // Generated refinement children have separate parents in F0023. They
    // still run, but cannot inflate the count of declared temporal requests.
    let mut direct = BTreeMap::new();
    for (index, property) in m.properties.iter().enumerate() {
        if property.name.starts_with("refines ") {
            continue;
        }
        let mut name = property.name.clone();
        if name.starts_with("property ") {
            name.push_str(&format!("@{}", property.span.lo));
        }
        if !request.temporal.contains(name.as_str()) || direct.insert(name, index).is_some() {
            return Err(format!("{key}: unexpected property {}", property.name));
        }
    }
    if direct.len() != request.temporal.len() {
        return Err(format!("{key}: missing temporal request"));
    }
    let analysis = check(&program, 2, 100_000);
    let policy = analysis.policy();
    let (machine_closed, triggers) = match &analysis {
        Analysis::Complete { machine_closed, triggers, .. } => (machine_closed, triggers),
        Analysis::Unknown { reason } => {
            if policy != Policy::Inconclusive || reason.is_empty() {
                return Err(format!("{key}: invalid partial result"));
            }
            if reason.starts_with("nonvacuity does not support ") {
                counts.excluded += 1;
            } else if reason.starts_with("stopped after ") && reason.ends_with("(limit 100000)") {
                counts.budget += 1;
            } else if reason.starts_with("search stopped before closure: InvariantViolated")
                || reason.starts_with("search stopped before closure: PropertyViolated")
            {
                counts.violations += 1;
            } else {
                return Err(format!("{key}: unexpected search stop: {reason}"));
            }
            println!(
                "{key}: inconclusive ({:.160}), fair={}, requests={:?}",
                reason, request.fairness, request.temporal
            );
            return Ok(());
        }
    };
    counts.complete += 1;
    counts.fair_complete += usize::from(request.fairness);
    counts.temporal_complete += direct.len();
    let witnessed =
        !triggers.is_empty() && triggers.iter().all(|t| t.status == Activation::Witnessed);
    if (policy == Policy::Passed) != (*machine_closed && witnessed) {
        return Err(format!("{key}: policy disagrees with closure or witnesses"));
    }
    counts.passed += usize::from(policy == Policy::Passed);
    if !machine_closed {
        counts.blocked.push(key.to_owned());
    }
    let missing = triggers.iter().any(|t| {
        matches!(t.status, Activation::Unreachable | Activation::Trapped | Activation::EmptyDomain)
    });
    if (policy == Policy::Failed) != (!machine_closed || missing) {
        return Err(format!("{key}: policy disagrees with a blocked prefix or missing witness"));
    }
    if missing {
        counts.missing.push(key.to_owned());
    }
    println!(
        "{key}: fair={}, closed={machine_closed}, coverage={:?}, policy={policy:?}",
        request.fairness,
        analysis.coverage()
    );
    for (name, index) in direct {
        let rows: Vec<_> = triggers.iter().filter(|t| t.property_index == index).collect();
        if rows.iter().any(|t| t.instance.is_some()) {
            counts.temporal_active += 1;
        }
        let statuses: Vec<_> = rows.iter().map(|t| &t.status).collect();
        println!("  {name}: {statuses:?}");
    }
    Ok(())
}

fn main() -> Result<(), String> {
    let mut counts = Counts::default();
    for (key, request) in inventory()? {
        run(key, &request, &mut counts)?;
    }
    println!("294 models, 104 with fairness, 155 temporal requests: {counts:?}");
    // Changes to scope or verdicts need an explanation alongside the inventory update.
    let expected = Counts {
        refused: 7,
        excluded: 28,
        budget: 34,
        violations: 45,
        complete: 180,
        fair_complete: 80,
        temporal_complete: 127,
        temporal_active: 44,
        passed: 20,
        blocked: vec![
            "specs/fair_recovery.spock fair".into(),
            "specs/fair_recovery.spock unfair_parking".into(),
        ],
        missing: vec![
            "specs/bcast_byz.spock no_bcast".into(),
            "specs/elevator.spock liveness_large".into(),
            "specs/elevator.spock liveness_medium".into(),
            "specs/flash_with_mutex.spock live".into(),
        ],
    };
    if counts != expected {
        return Err(format!("non-vacuity inventory changed, expected {expected:?}"));
    }
    Ok(())
}

#[test]
fn inventory_controls() {
    let models = inventory().unwrap();
    let mut counts = Counts::default();
    for key in [
        "examples/escrow_ghost.spock leaked_fee",
        "specs/coffee_can.spock hundred_beans",
        "specs/ddmin.spock ddmin_tight_budget",
        "specs/ddmin.spock ddmin_unbounded",
        "specs/key_value_store.spock medium",
    ] {
        run(key, &models[key], &mut counts).unwrap();
    }
    assert_eq!(counts.refused, 2);
    assert_eq!(counts.fair_complete, 2);
    assert_eq!(counts.temporal_complete, 3);
    assert_eq!(counts.temporal_active, 1);
    assert_eq!(counts.passed, 1);
    assert!(counts.blocked.is_empty() && counts.missing.is_empty());
    assert_eq!(counts.excluded, 1);
}
