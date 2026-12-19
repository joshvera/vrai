//! Suite reporting (RFD0021). The reporter sees completions but never changes their grading.
//! Full output shows every actual report, including expected counterexamples. Quiet output
//! shows completion marks, then unexpected details. JSON is one actual report per model, as
//! JSON lines in discovery order.

use std::{
    io::{self, Write},
    sync::Mutex,
};

use spock_report::{Sources, json};

use super::{
    assess::{Actual, Answer, Grading},
    run::{CaseRun, Observer},
    select::Case,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Output {
    Full,
    Quiet,
    JsonLines,
}

#[derive(Clone, Copy)]
pub(crate) struct Presentation {
    pub(crate) output: Output,
    pub(crate) grading: Grading,
    pub(crate) proof: bool,
    #[cfg(feature = "experimental-diagnostics")]
    pub(crate) diagnostics: bool,
}

/// Completion output is serialized as whole blocks. Output errors are kept and returned by
/// `finish`, not swallowed or converted into model evidence.
pub(crate) struct Reporter {
    presentation: Presentation,
    state: Mutex<ReportState>,
    progress: crate::proof_progress::Progress,
}

#[derive(Default)]
struct ReportState {
    error: Option<io::Error>,
    marks: usize,
    #[cfg(feature = "experimental-diagnostics")]
    digests: Vec<Option<String>>,
}

impl Reporter {
    pub(crate) fn new(presentation: Presentation) -> Self {
        Reporter {
            presentation,
            state: Mutex::new(ReportState::default()),
            progress: crate::proof_progress::Progress::new(presentation.output == Output::Full),
        }
    }

    pub(crate) fn watch<R>(&self, run: impl FnOnce() -> R) -> R {
        self.progress.watch(run)
    }

    pub(crate) fn finish(&self, cases: &[Case], runs: &[CaseRun], elapsed: f64) -> io::Result<()> {
        self.progress.suspend(|| self.finish_output(cases, runs, elapsed, io::stdout().lock()))
    }

    fn finish_output(
        &self,
        cases: &[Case],
        runs: &[CaseRun],
        elapsed: f64,
        mut out: impl Write,
    ) -> io::Result<()> {
        let mut state =
            self.state.lock().map_err(|_| io::Error::other("reporter lock poisoned"))?;
        if let Some(error) = state.error.take() {
            return Err(error);
        }
        match self.presentation.output {
            Output::JsonLines => {
                for (case, run) in cases.iter().zip(runs) {
                    let record = actual_json(case, run, self.presentation);
                    writeln!(out, "{record}")?;
                    #[cfg(feature = "experimental-diagnostics")]
                    if self.presentation.diagnostics {
                        // Keep one slot per case. Only hash records with findings.
                        let digest =
                            findings(&run.actual).next().and_then(|_| sha256(record.as_bytes()));
                        state.digests.push(digest);
                    }
                }
            }
            Output::Quiet => {
                if state.marks > 0 {
                    writeln!(out)?;
                }
                for (case, run) in cases.iter().zip(runs) {
                    if !run.actual.assess().passed(self.presentation.grading) {
                        write_case(&mut out, case, run, self.presentation.grading, true)?;
                    }
                }
                if runs.iter().any(vacuity_disabled) {
                    writeln!(out, "note: nonvacuity not checked")?;
                }
                write_summary(&mut out, runs, self.presentation.grading, elapsed)?;
            }
            Output::Full => {
                if self.presentation.grading != Grading::ActualOutcomes {
                    write_summary(&mut out, runs, self.presentation.grading, elapsed)?;
                }
            }
        }
        out.flush()
    }
}

impl Reporter {
    fn emit_finished(&self, case: &Case, run: &CaseRun) {
        let Ok(mut state) = self.state.lock() else { return };
        if state.error.is_some() {
            return;
        }
        let result = match self.presentation.output {
            Output::Full => {
                write_case(&mut io::stdout().lock(), case, run, self.presentation.grading, false)
            }
            Output::Quiet => {
                state.marks += 1;
                let mark =
                    if run.actual.assess().passed(self.presentation.grading) { '.' } else { 'E' };
                let mut out = io::stdout().lock();
                write!(out, "{mark}").and_then(|_| out.flush())
            }
            Output::JsonLines => Ok(()),
        };
        if let Err(error) = result {
            state.error = Some(error);
        }
        // Notes are model-scoped and are emitted under the same lock as the result.
        // Quiet stays quiet; its unexpected reports below carry the authoritative detail.
        // JsonLines emits structured JSON lines on stderr so merged stdout/stderr stays valid JSONL.
        match self.presentation.output {
            Output::Quiet => {}
            Output::Full => {
                let mut err = io::stderr().lock();
                if let Actual::NotRun(not) = &run.actual
                    && let Err(error) = write!(err, "{}", not.problem.detail)
                {
                    state.error = Some(error);
                }
                for note in &run.notes {
                    if let Err(error) = writeln!(err, "{note}") {
                        state.error = Some(error);
                        break;
                    }
                }
            }
            Output::JsonLines => {
                let mut err = io::stderr().lock();
                if let Actual::NotRun(not) = &run.actual {
                    let line = crate::json_stderr_diagnostic(
                        &case.spec,
                        case.model(),
                        &not.problem.message,
                        &not.problem.detail,
                    );
                    if let Err(error) = writeln!(err, "{line}") {
                        state.error = Some(error);
                    }
                }
                for note in &run.notes {
                    let line = crate::json_stderr_note(&case.spec, case.model(), note);
                    if let Err(error) = writeln!(err, "{line}") {
                        state.error = Some(error);
                        break;
                    }
                }
            }
        }
    }
}

impl Observer for Reporter {
    fn started(&self, index: usize, case: &Case, _workers: std::num::NonZeroUsize) {
        if self.presentation.proof && self.presentation.output == Output::Full {
            self.progress.begin(index, &case.label());
        }
    }

    fn finished(&self, index: usize, case: &Case, run: &CaseRun) {
        // Removing bars must happen outside MultiProgress::suspend's draw lock.
        self.progress.finish(index);
        self.progress.suspend(|| self.emit_finished(case, run));
    }

    fn prove_event(&self, index: usize, case: &Case, event: spock_smt::ProveEvent) {
        self.progress.prove_event(index, &case.label(), event);
    }

    fn triage_event(&self, index: usize, case: &Case, event: spock_smt::TriageEvent) {
        self.progress.triage_event(index, &case.label(), event);
    }
}

fn vacuity_disabled(run: &CaseRun) -> bool {
    matches!(
        &run.actual,
        Actual::Answered { answer: Answer::Proved { checked_vacuity: false, .. }, .. }
    )
}

fn write_case(
    out: &mut impl Write,
    case: &Case,
    run: &CaseRun,
    grading: Grading,
    source_detail: bool,
) -> io::Result<()> {
    let assessment = run.actual.assess();
    let passed = assessment.passed(grading);
    let actual = run.actual.describe();
    // Keep the actual report's behavior intact, and put the grading beside it, not inside it.
    if source_detail && let Actual::NotRun(not) = &run.actual {
        write!(out, "{}", not.problem.detail)?;
    }
    write!(out, "{}", actual_text(case, run))?;
    if !source_detail && vacuity_disabled(run) {
        writeln!(out, "note: nonvacuity not checked")?;
    }
    if grading == Grading::ActualOutcomes {
        return Ok(());
    }
    if passed {
        let cached = matches!(
            &run.actual,
            Actual::Answered { answer: Answer::Checked { cached: true, .. }, .. }
        );
        let cache_note = if cached { ", cached" } else { "" };
        writeln!(out, "ok    {} ({actual}{cache_note})", case.label())
    } else {
        match assessment.expected {
            Some(expected) if grading == Grading::Expectations => {
                writeln!(out, "FAIL  {}: expected {expected}, got {actual}", case.label())
            }
            _ => writeln!(out, "FAIL  {}: {actual}", case.label()),
        }
    }
}

fn write_summary(
    out: &mut impl Write,
    runs: &[CaseRun],
    grading: Grading,
    elapsed: f64,
) -> io::Result<()> {
    let passed = runs.iter().filter(|run| run.actual.assess().passed(grading)).count();
    let failed = runs.len() - passed;
    let noun = if runs.len() == 1 { "model" } else { "models" };
    let mark = if failed == 0 { "🖖 " } else { "" };
    writeln!(out, "{mark}{} {noun}: {passed} passed, {failed} failed ({elapsed:.2} s)", runs.len())
}

fn sources<'a>(case: &'a Case, program: &'a spock_ir::Program) -> Sources<'a> {
    Sources {
        spec: &case.spec,
        source: &case.source,
        program,
        files: &spock_report::Disk,
        color: crate::in_color(&io::stdout()),
    }
}

fn actual_text(case: &Case, run: &CaseRun) -> String {
    match &run.actual {
        Actual::NotRun(_) => String::new(),
        Actual::Answered { program, answer, .. } => {
            let sources = sources(case, program);
            match answer {
                Answer::Checked { report, .. } => spock_report::check(&sources, report),
                Answer::Symbolic { report, .. } => spock_report::symbolic(&sources, report),
                Answer::Proved { report, triage, nonvacuity, .. } => {
                    let mut text = spock_report::prove_with_triage(&sources, report, triage);
                    if let Some(result) = nonvacuity {
                        append_nonvacuity(&mut text, result);
                    }
                    text
                }
            }
        }
    }
}

fn append_nonvacuity(text: &mut String, result: &spock_engine::nonvacuity::Analysis) {
    use spock_engine::nonvacuity::{Activation, Analysis};
    use std::fmt::Write as _;
    text.push_str("\nexperimental nonvacuity: ");
    match result {
        Analysis::Unknown { reason } => {
            let _ = writeln!(text, "unknown ({reason})");
        }
        Analysis::Complete { states, fair_states, machine_closed, triggers, .. } => {
            let label = if *machine_closed { "closed" } else { "not closed" };
            let _ = writeln!(
                text,
                "machine {label} ({fair_states}/{states} states have a fair continuation)"
            );
            if triggers.is_empty() {
                text.push_str("  no applicable trigger, antecedent coverage inconclusive\n");
            }
            for t in triggers {
                let label = match t.status {
                    Activation::Witnessed => "antecedent witnessed",
                    Activation::Unreachable => "vacuous antecedent (unreachable)",
                    Activation::Trapped => {
                        "vacuous antecedent (only on prefixes without a fair continuation)"
                    }
                    Activation::EmptyDomain => "empty antecedent domain",
                    Activation::Unsupported => "unsupported antecedent context",
                };
                let _ =
                    write!(text, "  properties[{}] {} {}", t.property_index, t.property, t.path);
                if !t.bindings.is_empty() {
                    let _ = write!(text, " {:?}", t.bindings);
                }
                let _ = writeln!(text, ": {label}");
            }
        }
    }
}

fn actual_json(case: &Case, run: &CaseRun, presentation: Presentation) -> String {
    let mut assessment = run.actual.assess().json(presentation.grading);
    if vacuity_disabled(run) {
        assessment.nonvacuity_checked = Some(false);
    }
    let assessment = Some(&assessment);
    match &run.actual {
        Actual::NotRun(not) => {
            let problem = &not.problem;
            let error = if presentation.proof {
                json::prove_error_assessed
            } else {
                json::spec_error_assessed
            };
            error(&case.spec, case.model(), &problem.message, problem.location.clone(), assessment)
        }
        Actual::Answered { program, answer, .. } => {
            let sources = sources(case, program);
            match answer {
                Answer::Checked { report, warnings, .. } => {
                    let location = match &report.outcome {
                        spock_engine::Outcome::Error { span: Some(span), .. } => {
                            crate::span_location(&sources, *span)
                        }
                        _ => None,
                    };
                    let warnings = crate::warnings_json(&case.spec, &case.source, warnings);
                    json::report_assessed(
                        &case.spec,
                        program,
                        report,
                        location,
                        assessment,
                        Some(&warnings),
                    )
                }
                Answer::Symbolic { report, .. } => {
                    let location = match &report.outcome {
                        spock_smt::SymbolicOutcome::Error { span: Some(span), .. } => {
                            crate::span_location(&sources, *span)
                        }
                        _ => None,
                    };
                    json::symbolic_report_assessed(
                        &case.spec, program, report, location, assessment,
                    )
                }
                Answer::Proved { report, triage, nonvacuity, .. } => {
                    let location = match &report.outcome {
                        spock_smt::ProveOutcome::Error { span: Some(span), .. } => {
                            crate::span_location(&sources, *span)
                        }
                        _ => None,
                    };
                    json::prove_report_with_nonvacuity(
                        &case.spec,
                        program,
                        report,
                        triage,
                        location,
                        assessment,
                        nonvacuity.as_deref(),
                    )
                }
            }
        }
    }
}

// Only hash frozen bytes. A missing platform utility loses provenance, never the verdict.
#[cfg(feature = "experimental-diagnostics")]
fn sha256(bytes: &[u8]) -> Option<String> {
    use std::process::{Command, Stdio};
    let mut child =
        Command::new("sha256sum").stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().ok()?;
    let sent = child.stdin.take()?.write_all(bytes);
    let output = child.wait_with_output().ok()?;
    sent.ok()?;
    let hash = std::str::from_utf8(&output.stdout).ok()?.split_whitespace().next()?;
    (output.status.success() && hash.len() == 64 && hash.bytes().all(|b| b.is_ascii_hexdigit()))
        .then(|| hash.to_owned())
}

#[cfg(feature = "experimental-diagnostics")]
fn findings(actual: &Actual) -> impl Iterator<Item = spock_report::diagnostics::Finding<'_>> {
    use spock_report::diagnostics::Finding;
    let (check, proof) = match actual {
        Actual::Answered { program, answer: Answer::Checked { report, .. }, .. } => {
            (Finding::check(program, &report.outcome), None)
        }
        Actual::Answered { answer: Answer::Proved { report, .. }, .. } => {
            (None, Some(&report.outcome))
        }
        _ => (None, None),
    };
    check.into_iter().chain(proof.into_iter().flat_map(Finding::proof))
}

#[cfg(feature = "experimental-diagnostics")]
impl Reporter {
    pub(crate) fn diagnostics(
        self,
        cases: &[Case],
        runs: &[CaseRun],
        root: Option<&std::path::Path>,
        text: bool,
        path: Option<&std::path::Path>,
    ) -> io::Result<()> {
        let digests = self
            .state
            .into_inner()
            .map_err(|_| io::Error::other("reporter lock poisoned"))?
            .digests;
        let mut file = path.map(std::fs::File::create_new).transpose()?;
        for (index, (case, run)) in cases.iter().zip(runs).enumerate() {
            let Actual::Answered { program, .. } = &run.actual else { continue };
            let mut findings = findings(&run.actual).peekable();
            if findings.peek().is_none() {
                continue;
            }
            let root = root
                .map(spock_syntax::SourceRoot::new)
                .or_else(|| spock_syntax::SourceRoot::infer_on_disk(&case.spec).ok());
            let digest = digests.get(index).and_then(Option::as_deref);
            let entry = sha256(case.source.as_bytes());
            let src = sources(case, program);
            for finding in findings {
                let d = finding.diagnostic(&src, root.as_ref(), entry.as_deref(), digest);
                if text {
                    write!(io::stderr().lock(), "{d}")?;
                }
                if let Some(out) = &mut file {
                    serde_json::to_writer(&mut *out, &d)?;
                    writeln!(out)?;
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
