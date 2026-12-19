//! `raftrs-verdict OUTPUT CODE EXPECTED RECORDING`: judge a replay for `just replay`, apart
//! from the binary that replayed. OUTPUT holds what the replay printed, CODE its exit code,
//! EXPECTED `reproduced`, `passed` or `differs`, and RECORDING the recording it replayed.
//!
//! The output must decode as spock_trace's own [`Verdict`] (no duplicate, missing or unknown
//! field), of the expected kind, with that kind's exit code; a pass must take every recorded
//! input. Exits 0 when it does, 1 when it does not, 3 for a bad command line.

use std::process::ExitCode;

use spock_trace::recording::{Recording, UNREADABLE, Verdict};

fn judge(output: &str, code: &str, expected: &str, recording: &str) -> Result<String, String> {
    let text = std::fs::read_to_string(output).map_err(|e| format!("{output}: {e}"))?;
    let code: u8 = code.parse().map_err(|e| format!("exit code {code:?}: {e}"))?;
    let verdict: Verdict =
        serde_json::from_str(&text).map_err(|e| format!("not a verdict: {e}"))?;
    let kind = match verdict {
        Verdict::Reproduced => "reproduced",
        Verdict::Passed { .. } => "passed",
        Verdict::Differs { .. } => "differs",
    };
    if kind != expected || code != verdict.exit_code() {
        return Err(format!(
            "{kind} with exit {code}, expected {expected} with exit {}",
            verdict.exit_code()
        ));
    }
    if let Verdict::Passed { steps } = verdict {
        let recording = std::fs::read_to_string(recording)
            .map_err(|e| e.to_string())
            .and_then(|text| Recording::from_json(&text).map_err(|e| e.to_string()))
            .map_err(|e| format!("{recording}: {e}"))?;
        let inputs = recording.inputs().len() as u64;
        if steps != inputs {
            return Err(format!("passed {steps} of {inputs} recorded inputs"));
        }
    }
    Ok(kind.to_string())
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [output, code, expected, recording] = args.as_slice() else {
        eprintln!("usage: raftrs-verdict OUTPUT CODE EXPECTED RECORDING");
        return ExitCode::from(UNREADABLE);
    };
    if !matches!(expected.as_str(), "reproduced" | "passed" | "differs") {
        eprintln!("expected is reproduced, passed or differs");
        return ExitCode::from(UNREADABLE);
    }
    match judge(output, code, expected, recording) {
        Ok(kind) => {
            println!("{kind}");
            ExitCode::SUCCESS
        }
        Err(why) => {
            eprintln!("{why}");
            ExitCode::FAILURE
        }
    }
}
