//! `spock trace drive`: the other side of `spock trace check` (F0022). Check judges a run a
//! system made; drive makes the run, picking each input from those the model enables, and
//! checks it as it goes. Both work in batch or streamed:
//!
//! - **Streamed** (the default): spock runs the loop and a test library runs the system. Spock
//!   writes requests on stdout and reads one answer per request on stdin, JSON lines:
//!   - `{"protocol": 1, "inputs": [..]}` first, no answer: the version of this protocol and
//!     every input the model may give (as `Action::all()` lists them).
//!   - `{"start": {"seed": N}}`: start a fresh system and answer `{"state": S}`, its state.
//!   - `{"apply": {"action": A, "args": [..]}}`: give the system that input and answer
//!     `{"applied": "took" | "refused" | "unsupported", "why": "..", "state": S, "saw": [..]}`:
//!     what it did, its state after, and the states a hook saw during the call, oldest first.
//!     `why` and `saw` may be left out, and `state` after an unsupported input.
//!   - `{"done": REPORT}` last, no answer: what the runs did, or the failure. Spock exits 0,
//!     14 (conformance or a refusal of an input the model enables in every state), 16
//!     (coverage) or 150 (the spec, or a broken answer).
//!
//!   Either side may answer `{"error": "message"}` instead: the system failed.
//! - **Batch** (`--plans`): the inputs of a walk of the model per seed, a JSON line each, for a
//!   deterministic system to run and `spock trace check` to judge afterwards.
//!
//! The picks are `spock_trace::drive`'s: the same seed gives the same inputs in any language.

use std::{
    cell::RefCell,
    io::{BufRead as _, Read as _, Write as _},
    ops::Range,
    process::ExitCode,
    rc::Rc,
};

use serde_json::{Value, json};
use spock_engine::{Options, Outcome};
use spock_trace::{
    Coverage,
    drive::{Adapter, Applied, Drive, DriveReport, DriverError, Failed, Failure, Input, replayed},
};

use crate::trace::{
    Exit,
    package::{self, Capture},
};
use crate::{SPEC_ERROR, load};

/// The version of the streamed protocol, in its first line.
pub const PROTOCOL: u32 = 1;

#[derive(clap::Args)]
pub struct DriveArgs {
    /// The `.spock` file.
    spec: String,
    /// The model to drive, which a file with one model needn't name.
    #[arg(long, value_name = "NAME")]
    model: Option<String>,
    /// The runs, one per seed: `A..B`, or `N` for one.
    /// In streamed drive, SPOCK_DRIVE_SEED selects a replay seed. An empty selection
    /// fails coverage (16). --plans uses the supplied range and can emit zero plans.
    #[arg(long, value_name = "A..B", default_value = "0..20", value_parser = seeds)]
    seeds: Range<u64>,
    /// The most inputs a run gives.
    #[arg(long, value_name = "N", default_value_t = 20)]
    steps: u32,
    /// About once every N steps, give an input the model disables: the system must refuse it.
    #[arg(long, value_name = "N")]
    disabled_every: Option<u32>,
    /// Stop with an error when a run could be in more than N states at once.
    #[arg(long, value_name = "N")]
    max_states: Option<usize>,
    /// Fail unless the runs together exercise every leaf action reachable from `next`.
    #[arg(long)]
    require_all_actions: bool,
    /// Require specific action names (`State::foo` or `foo`, comma-separated or repeatable).
    #[arg(long, value_name = "ACTION", value_delimiter = ',')]
    require_actions: Vec<String>,
    /// Fail unless the runs together observe every `State` field.
    #[arg(long)]
    require_all_fields: bool,
    /// Require specific `State` field names (comma-separated or repeatable).
    #[arg(long, value_name = "FIELD", value_delimiter = ',')]
    require_fields: Vec<String>,
    /// Fail if the model's stutters exceed N (a refusal's doesn't count).
    #[arg(long, value_name = "N")]
    max_stutters: Option<usize>,
    /// Experimental. Capture a sequential took-only failure for DIR. After clean EOF and
    /// both exits, pass the receipt to `spock trace experimental-finalize DIR`.
    #[arg(long, hide = true, value_name = "DIR", conflicts_with = "plans")]
    capture: Option<std::path::PathBuf>,
    /// Batch: print each seed's inputs, from a walk of the model, instead of driving a system.
    #[arg(long, conflicts_with_all = ["disabled_every", "require_all_actions", "require_actions",
        "require_all_fields", "require_fields", "max_stutters"])]
    plans: bool,
}

/// `A..B` or `N`.
fn seeds(text: &str) -> Result<Range<u64>, String> {
    let number = |t: &str| t.trim().parse::<u64>().map_err(|e| format!("{t:?}: {e}"));
    match text.split_once("..") {
        Some((a, b)) => Ok(number(a)?..number(b)?),
        None => number(text).map(|n| n..n + 1),
    }
}

pub fn run(args: DriveArgs) -> ExitCode {
    if args.plans {
        return plans(&args);
    }
    match stream(args) {
        Ok(status) => status,
        Err(error) => {
            eprintln!("spock trace drive: {error}");
            Exit::Error.into()
        }
    }
}

fn stream(mut args: DriveArgs) -> package::Result<ExitCode> {
    let snapshot = if let Some(dir) = &args.capture {
        let snapshot = package::Snapshot::prepare(&args.spec, dir)?;
        args.spec = snapshot.spec()?;
        Some(snapshot)
    } else {
        None
    };
    let coverage = args.gates();
    // `Drive` runs `SEED_ENV`'s seed alone when it is set; the starts must name that seed.
    let seeds = replayed(args.seeds.clone());
    let mut drive = Drive::new(&args.spec, args.model.as_deref())
        .seeds(seeds.clone())
        .steps(args.steps)
        .disabled_every(args.disabled_every.unwrap_or(0));
    if let Some(n) = args.max_states {
        drive = drive.max_states(n);
    }
    if let Some(coverage) = coverage {
        drive = drive.coverage(coverage);
    }
    let program = match load(&args.spec, args.model.as_deref()) {
        Ok((_, program)) => program,
        Err(not) => {
            eprint!("{}", not.text);
            let result = send(&json!({"done": {"failure": "spec", "message": not.message}}));
            if snapshot.is_some() {
                result?;
            }
            return Ok(Exit::Error.into());
        }
    };
    let (inputs, omitted) = crate::inputs::all(&program);
    let capture = if snapshot.is_some() {
        if !omitted.is_empty() || !spock_engine::trace::unchecked(&program).is_empty() {
            return Err(
                "capture requires a complete alphabet and trace-checkable properties".into()
            );
        }
        Some(Box::new(Capture::new(program)))
    } else {
        drop(program);
        // Omission is a property of the input list, before any seed runs. An empty list
        // without omissions is valid, and disabled inputs are still listed for probing.
        if !omitted.is_empty() {
            let reasons = omitted
                .iter()
                .map(|(name, why)| format!("omitted {name}: {why}"))
                .collect::<Vec<_>>()
                .join("; ");
            if inputs.is_empty() {
                let message = format!("no drive inputs could be listed: {reasons}");
                eprintln!("spock trace drive: {message}");
                send(&json!({"done": {"failure": "spec", "message": message}}))?;
                return Ok(Exit::Error.into());
            }
            eprintln!("spock trace drive: warning: {reasons}");
        }
        None
    };
    let io = Rc::new(RefCell::new(Stdio { capture }));
    io.borrow().send(&json!({"protocol": PROTOCOL, "inputs": inputs}))?;
    let listed: Vec<Input> = inputs
        .iter()
        .map(|i| Input {
            action: i["action"].as_str().unwrap_or_default().into(),
            args: i["args"].clone(),
        })
        .collect();
    let mut seed = seeds.start;
    let result = drive.run(|| {
        let state = io.borrow_mut().ask(&json!({"start": {"seed": seed}}))?;
        seed += 1;
        let state = state.get("state").cloned().unwrap_or(Value::Null);
        Ok(Remote { io: io.clone(), inputs: listed.clone(), state, saw: Vec::new() })
    });
    let (done, exit) = match result {
        Ok(report) => (report_json(&report), Exit::Matches),
        Err(failed) => failed_json(&failed),
    };
    let terminal = json!({ "done": done });
    io.borrow().send(&terminal)?;
    // Capture adapters close their reply stream on done, before waiting for
    // checker EOF. Check the same buffered reader used by ask, including any
    // bytes already read ahead with the final answer.
    if snapshot.is_some() && !std::io::stdin().lock().fill_buf()?.is_empty() {
        return Err("trailing adapter output after the last reply".into());
    }
    if let (Some(snapshot), Some(capture)) = (snapshot, &io.borrow().capture)
        && exit == Exit::Diverges
    {
        let max_states =
            args.max_states.unwrap_or_else(|| spock_engine::trace::Options::default().max_states);
        let campaign = json!({
            "seeds": format!("{seeds:?}"), "steps": args.steps,
            "disabled_every": args.disabled_every.unwrap_or(0), "max_states": max_states,
            "all_actions": args.require_all_actions, "require_actions": args.require_actions,
            "all_fields": args.require_all_fields, "require_fields": args.require_fields,
            "max_stutters": args.max_stutters, "unsupported": 0,
        });
        capture.save(snapshot, &inputs, &terminal["done"], campaign)?;
    }
    Ok(exit.into())
}

impl DriveArgs {
    fn gates(&self) -> Option<Coverage> {
        let any = self.require_all_actions
            || !self.require_actions.is_empty()
            || self.require_all_fields
            || !self.require_fields.is_empty()
            || self.max_stutters.is_some();
        any.then(|| {
            let mut c = Coverage::new();
            c.all_actions = self.require_all_actions;
            c.actions = self.require_actions.clone();
            c.all_fields = self.require_all_fields;
            c.fields = self.require_fields.clone();
            c.max_stutters = self.max_stutters;
            c
        })
    }
}

fn report_json(report: &DriveReport) -> Value {
    json!({
        "seeds_run": report.seeds_run,
        "steps": report.steps,
        "refused": report.refused,
        "unsupported": report.unsupported,
        "taken": report.taken,
        "coverage": {
            "actions": report.coverage.actions,
            "leaf_actions": report.coverage.leaf_actions,
            "observed_fields": report.coverage.observed_fields,
            "spec_fields": report.coverage.spec_fields,
            "stutters": report.coverage.stutters,
        },
    })
}

fn failed_json(failed: &Failed) -> (Value, Exit) {
    let (kind, exit) = match &failed.failure {
        Failure::Spec => ("spec", Exit::Error),
        Failure::Runtime(_) => ("runtime", Exit::Error),
        Failure::Conformance => ("conformance", Exit::Diverges),
        Failure::RefusedEnabled => ("refused_enabled", Exit::Diverges),
        Failure::Coverage => ("coverage", Exit::GateFailed),
    };
    let inputs: Vec<Value> =
        failed.inputs.iter().map(|i| json!({"action": i.action, "args": i.args})).collect();
    let done = json!({
        "failure": kind,
        "seed": failed.seed,
        "step": failed.step,
        "inputs": inputs,
        "trace": failed.trace,
        "message": failed.message,
    });
    (done, exit)
}

/// The test library at the other end of stdin and stdout.
struct Stdio {
    capture: Option<Box<Capture>>,
}

fn send(message: &Value) -> std::io::Result<()> {
    let mut out = std::io::stdout().lock();
    writeln!(out, "{message}")?;
    out.flush()
}

impl Stdio {
    fn send(&self, message: &Value) -> std::io::Result<()> {
        let result = send(message);
        // Preserve protocol 1's legacy behavior outside capture.
        if self.capture.is_some() { result } else { Ok(()) }
    }

    /// `request`'s answer: an `{"error": ..}` answer, or none, is the system's failure.
    fn ask(&mut self, request: &Value) -> Result<Value, DriverError> {
        self.send(request).map_err(|e| DriverError::Broken(e.to_string()))?;
        let mut line = String::new();
        let mut input = std::io::stdin().lock();
        if let Some(capture) = &mut self.capture {
            input
                .take(package::LIMIT)
                .read_line(&mut line)
                .map_err(|e| DriverError::Broken(e.to_string()))?;
            return capture.answer(request, &line).map_err(|e| DriverError::Broken(e.to_string()));
        }
        match input.read_line(&mut line) {
            Ok(0) | Err(_) => return Err(DriverError::Broken("the test library hung up".into())),
            Ok(_) => {}
        }
        let answer: Value = serde_json::from_str(&line)
            .map_err(|e| DriverError::Broken(format!("an answer is a JSON object: {e}")))?;
        match answer.get("error") {
            Some(message) => Err(DriverError::Broken(
                message.as_str().map_or_else(|| message.to_string(), str::to_string),
            )),
            None => Ok(answer),
        }
    }
}

/// One run's system, in the test library: `apply` asks it, and keeps what it answered.
struct Remote {
    io: Rc<RefCell<Stdio>>,
    inputs: Vec<Input>,
    state: Value,
    saw: Vec<Value>,
}

impl Adapter for Remote {
    fn inputs(&self) -> Vec<Input> {
        self.inputs.clone()
    }

    fn apply(&mut self, input: &Input) -> Result<Applied, DriverError> {
        let request = json!({"apply": {"action": input.action, "args": input.args}});
        let answer = self.io.borrow_mut().ask(&request)?;
        let why = || answer["why"].as_str().unwrap_or_default().to_string();
        let applied = match answer["applied"].as_str() {
            Some("took") => Applied::Took,
            Some("refused") => Applied::Refused(why()),
            Some("unsupported") => Applied::Unsupported(why()),
            other => {
                let message = format!("applied is took, refused or unsupported, not {other:?}");
                return Err(DriverError::Broken(message));
            }
        };
        if !matches!(applied, Applied::Unsupported(_)) && !answer["state"].is_object() {
            return Err(DriverError::Broken(format!(
                "the answer to {input} must include the post-step state as an object"
            )));
        }
        if let Some(state) = answer.get("state") {
            self.state = state.clone();
        }
        self.saw = answer["saw"].as_array().cloned().unwrap_or_default();
        Ok(applied)
    }

    fn observe(&self) -> Result<Value, DriverError> {
        Ok(self.state.clone())
    }

    fn saw(&mut self) -> Result<Vec<Value>, DriverError> {
        Ok(std::mem::take(&mut self.saw))
    }
}

/// `--plans`: a walk of the model per seed, its inputs a line each.
fn plans(args: &DriveArgs) -> ExitCode {
    let (_, program) = match load(&args.spec, args.model.as_deref()) {
        Ok(loaded) => loaded,
        Err(not) => {
            eprint!("{}", not.text);
            return ExitCode::from(SPEC_ERROR);
        }
    };
    let driven: Vec<&str> =
        crate::inputs::driven(&program).iter().map(|a| a.name.as_str()).collect();
    let options = Options { workers: 1, progress: false, ..Options::default() };
    let mut out = std::io::stdout().lock();
    for seed in args.seeds.clone() {
        let walk = spock_engine::walk::Walk { seed, steps: args.steps, ..Default::default() };
        let report = spock_engine::walk(&program, &options, &walk);
        let walked = walk.found.into_inner().expect("the walk");
        if let Some(why) = walked.refused {
            eprintln!("spock trace drive: {}", why.message("walk"));
            return ExitCode::from(SPEC_ERROR);
        }
        if report.outcome != Outcome::Ok {
            eprintln!("spock trace drive: the walk of seed {seed} stopped: {:?}", report.outcome);
            return ExitCode::from(SPEC_ERROR);
        }
        let inputs: Vec<Value> = walked
            .trace
            .iter()
            .skip(1)
            .filter_map(|state| {
                let name = program.actions[state.action?.index()].name.as_str();
                driven.contains(&name).then(|| {
                    let args: Vec<Value> = state
                        .args
                        .iter()
                        .map(|a| spock_report::json::value_json(&program, a))
                        .collect();
                    json!({"action": name, "args": args})
                })
            })
            .collect();
        if writeln!(out, "{}", json!({"seed": seed, "inputs": inputs})).is_err() {
            break;
        }
    }
    ExitCode::SUCCESS
}
