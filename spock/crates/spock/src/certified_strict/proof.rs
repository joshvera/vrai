//! Experimental proof-only entry point. Never dispatches an engine or v1 collector.
mod bundle;

use crate::certified_strict::proof::bundle::Bundle;
use crate::certified_strict::{
    Failure, Local, Selection, fail, inventory, malformed, nonce, sha256, text,
};
use crate::{CheckArgs, Cli};
use clap::{CommandFactory, ValueEnum, parser::ValueSource};
use serde::Serialize;
use serde_json::{Value, json};
use spock_report::evidence::{
    CertificationSetup, ClaimKind, EXIT_EVIDENCE, EvidenceError, ExecutionProfile, Name,
    RequestInventory, RunIdentity, ToolIdentity,
    proof_only::{Candidate, Conclusion, Domain, Policy, Process, Report, Schema, Scope, assess},
};
use std::{process::ExitCode, time::Instant};

#[derive(Clone, Copy, PartialEq, Eq, Serialize, ValueEnum)]
#[serde(rename_all = "snake_case")]
pub(crate) enum Strategy {
    Auto,
    Finite,
    Replay,
    Inductive,
    Parametric,
}

impl Strategy {
    fn choose(self, args: &CheckArgs, local: &Local) -> (Self, &'static str) {
        match self {
            Self::Auto if args.witness.is_some() => (Self::Replay, "supplied witness"),
            Self::Auto if args.family.is_some() => (Self::Parametric, "positive atom family"),
            Self::Auto if !local.program.model.inductive.is_empty() => {
                (Self::Inductive, "explicit strengthening")
            }
            Self::Auto => (Self::Finite, "fixed instance"),
            chosen => (chosen, "pinned"),
        }
    }
}

// Inspect the parser's actual argument IDs, including aliases and explicitly
// passed defaults. A new search option must be reviewed before we accept it.
fn unsupported_option() -> Result<Option<String>, Failure> {
    let command = Cli::command();
    let matches = command.clone().try_get_matches().or_else(|e| malformed(e.to_string()))?;
    let args = matches.subcommand_matches("check").unwrap_or(&matches);
    let spec = command.find_subcommand("check").unwrap_or(&command);
    for arg in spec.get_arguments() {
        let id = arg.get_id().as_str();
        if args.value_source(id) == Some(ValueSource::CommandLine)
            && !matches!(
                id,
                "paths"
                    | "model"
                    | "root"
                    | "json"
                    | "no_cache"
                    | "experimental_certify"
                    | "witness"
                    | "family"
                    | "max_distinct"
            )
        {
            return Ok(Some(format!("unsupported setting --{}", arg.get_long().unwrap_or(id))));
        }
    }
    Ok(None)
}

fn refusal(
    args: &CheckArgs,
    strategy: Strategy,
    goals: &RequestInventory,
    local: &Local,
) -> Result<Option<String>, Failure> {
    if let Some(option) = unsupported_option()? {
        return Ok(Some(option));
    }
    let reason = if cfg!(feature = "experimental-compat-profile") {
        "unverified execution profile"
    } else if args.witness.is_some() && strategy != Strategy::Replay {
        "only replay accepts --witness"
    } else if strategy == Strategy::Replay && args.witness.is_none() {
        "replay requires --witness"
    } else if strategy == Strategy::Parametric && args.family.is_none() {
        "parametric requires --family"
    } else if args.family.is_some() && !matches!(strategy, Strategy::Parametric | Strategy::Replay)
    {
        "fixed strategy cannot certify a family"
    } else if args.max_distinct.is_some() && strategy != Strategy::Finite {
        "--max-distinct requires finite"
    } else if args.max_distinct.is_some_and(|n| n == 0 || n > 1024) {
        "finite state cap must be in 1..=1024"
    } else if goals.requests().iter().any(|r| r.key.kind != ClaimKind::Invariant) {
        "only state invariant requests are supported"
    } else if !local.program.model.fairness.is_empty() {
        "fairness is outside the safety fragment"
    } else if strategy == Strategy::Replay && args.family.is_some() {
        "family replay requires a checked instance"
    } else if strategy != Strategy::Inductive && !local.program.model.inductive.is_empty() {
        "explicit strengthening requires induction"
    } else {
        return Ok(None);
    };
    Ok(Some(reason.to_owned()))
}

struct Answer {
    report: Report,
    artifact: Option<Value>,
}

fn decode_error(e: serde_json::Error) -> Failure {
    Failure { error: EvidenceError::Malformed(e.to_string()), detail: e.to_string() }
}

fn execute(args: &CheckArgs, requested: Strategy, out: &mut Value) -> Result<Answer, Failure> {
    let invocation = nonce()?;
    out["invocation"] = json!(invocation);
    let selection =
        Selection::of(&args.suite.paths, args.suite.model.as_deref(), args.suite.root.as_deref())?;
    let local = Local::load(&selection)?;
    let model = selection.model_key()?;
    let expected = inventory(&model, &local.program, &local.names)?;
    // F0029 always proves typing and checks the generated predicate, if present.
    let mut mandatory = expected.mandatory().clone();
    mandatory.insert(spock_report::evidence::Mandatory::TypeChecks);
    let goals = RequestInventory::new(model.clone(), expected.requests().to_vec(), mandatory)
        .map_err(|error| Failure { detail: format!("{error:?}"), error })?;
    let (strategy, reason) = requested.choose(args, &local);
    out["strategy"] = json!(strategy);
    out["selection_reason"] = json!(reason);
    let domain = match &args.family {
        None => Domain::Instance,
        Some(s) => {
            Domain::PositiveAtoms { carrier: Name::parse(s).or_else(|e| malformed(e.to_string()))? }
        }
    };
    let refused = refusal(args, strategy, &goals, &local)?;
    let witness = match (&args.witness, &refused) {
        (Some(path), None) => Some(
            std::fs::read_to_string(path)
                .or_else(|e| fail(EvidenceError::Missing, e.to_string()))?,
        ),
        _ => None,
    };
    let limits = json!({"states": (strategy == Strategy::Finite).then_some(args.max_distinct.unwrap_or(1024)),
        "memory_mib":16384, "threads":1});
    out["limits"] = limits.clone();
    let bundle = if refused.is_none() { Some(Bundle::load(&selection, &local)?) } else { None };
    let tools = match &bundle {
        Some(b) => b.tools.clone(),
        None => ToolIdentity { spock: text("not_run")?, exporter: text("not_run")?, checker: None },
    };
    let program = serde_json::to_value(&local.program).map_err(decode_error)?;
    let surface = bundle.as_ref().map(|b| &b.surface);
    let settings = json!({"policy":Policy::ProofOnly, "requested":requested, "selected":strategy,
        "domain": domain, "limits":limits, "witness":witness.as_ref().map(|w| sha256(w.as_bytes())).transpose()?,
        "program":program, "surface":surface, "requests": goals.requests(), "mandatory":goals.mandatory(),
        "refusal":refused});
    let run = RunIdentity {
        model,
        graph: local.graph.clone(),
        settings: sha256(&serde_json::to_vec(&settings).map_err(decode_error)?)?,
        profile: ExecutionProfile::Standard,
        tools,
        certification: Some(CertificationSetup {
            toolchain: text("leanprover/lean4:v4.37.0")?,
            strategy: text(out["strategy"].as_str().unwrap_or_default())?,
            assumptions: [
                text("stock Lean kernel: propext, Classical.choice, Quot.sound")?,
                text("trusted Surface export and quotation")?,
                text("trusted CLI binding, templates and verifier installation")?,
            ]
            .into(),
        }),
        invocation: text(&invocation)?,
    };
    let assess_result = |conclusion: Conclusion, process: Process<'_>| {
        let candidate = Candidate {
            schema: Schema::V2,
            policy: Policy::ProofOnly,
            scope: Scope::SurfaceAndCore,
            domain: domain.clone(),
            identity: run.clone(),
            conclusion,
        };
        assess(&run, &goals, candidate, process)
            .map_err(|error| Failure { detail: format!("{error:?}"), error })
    };
    let Some(bundle) = &bundle else {
        let conclusion = Conclusion::Unsupported {
            reason: text(refused.as_deref().unwrap_or_default())?,
            affected: vec![],
        };
        return Ok(Answer { report: assess_result(conclusion, Process::NotRun)?, artifact: None });
    };
    let names = |ids: &[spock_ir::FnId]| {
        ids.iter()
            .map(|id| match local.program.fns.get(id.index()) {
                Some(f) => Ok(f.name.clone()),
                None => malformed("missing model function"),
            })
            .collect::<Result<Vec<_>, Failure>>()
    };
    let request = json!({"identity":run,"surface":surface,"domain":domain,"limits":limits,
        "requests":goals.requests(),"mandatory":goals.mandatory(),
        "assumptions":names(&local.program.model.assumptions)?,
        "inductive":names(&local.program.model.inductive)?});
    let proposal = bundle.propose(&request, witness.as_deref())?;
    let (report, artifact) = match proposal.conclusion {
        conclusion @ (Conclusion::Safe { .. }
        | Conclusion::Violation { .. }
        | Conclusion::RequiredViolation { .. }) => {
            let packet =
                serde_json::to_vec(&json!({"request":request,"artifact":proposal.artifact}))
                    .map_err(decode_error)?;
            let checked = bundle.verify(&packet)?;
            out["verification"] = serde_json::from_slice(&checked.stderr).map_err(decode_error)?;
            let process = Process::Finished {
                sent: sha256(&packet)?,
                exit: checked.status.code(),
                stdout: &checked.stdout,
            };
            let report = assess_result(conclusion, process)?;
            (report, Some(proposal.artifact))
        }
        conclusion => (assess_result(conclusion, Process::NotRun)?, None),
    };
    let again = Local::load(&selection)?;
    if again.graph != local.graph
        || serde_json::to_value(&again.program).map_err(decode_error)? != program
        || Bundle::load(&selection, &again)? != *bundle
    {
        return malformed("source, settings, export or tools changed during certification");
    }
    Ok(Answer { report, artifact })
}

pub(crate) fn run(args: &CheckArgs, requested: Strategy) -> ExitCode {
    let start = Instant::now();
    let mut out = json!({"requested_strategy":requested,"policy":Policy::ProofOnly});
    let (code, verdict) = match execute(args, requested, &mut out) {
        Ok(answer) => {
            let code = answer.report.exit_code();
            out["evidence"] = json!(answer.report);
            out["artifact"] = json!(answer.artifact);
            (
                code,
                match code {
                    0 => "certified",
                    1 => "certified_violation",
                    _ => "incomplete",
                },
            )
        }
        Err(e) => {
            out["error"] = json!(format!("{:?}: {}", e.error, e.detail));
            (EXIT_EVIDENCE, "evidence_failure")
        }
    };
    out["exit"] = json!(code);
    out["verdict"] = json!(verdict);
    out["wall_ms"] = json!(start.elapsed().as_millis());
    println!("{out}");
    ExitCode::from(u8::try_from(code).unwrap_or(150))
}
