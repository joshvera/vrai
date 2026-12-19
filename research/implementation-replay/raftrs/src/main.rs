//! `raftrs-replay record SCHEDULE OUT`: drive raft-rs with a schedule and save the conformance
//! failure it leads to as a recording.
//!
//! `raftrs-replay build`: print which raft-rs and adapter this binary was built with.
//!
//! `raftrs-replay replay FILE`: replay a recording against fresh raft-rs nodes in this process,
//! print the verdict and exit 0 (reproduced), 1 (passed), 2 (differs) or 3 (unreadable).

use std::process::ExitCode;

use raftrs_replay::{FIXED, MODEL, RaftRsAdapter, SPEC, Schedule, build, replaying};
use spock_trace::recording::{Recording, UNREADABLE, replay_command};

fn record(schedule: &str, out: &str) -> Result<(), String> {
    let text = std::fs::read_to_string(schedule).map_err(|e| format!("{schedule}: {e}"))?;
    let schedule = Schedule::from_json(&text)?;
    let inputs = schedule.inputs()?;
    let recording =
        Recording::capture(SPEC, Some(MODEL), build(), &schedule.source, &inputs, || {
            RaftRsAdapter::start(&inputs)
        })
        .map_err(|e| e.to_string())?;
    let file = std::fs::OpenOptions::new().write(true).create_new(true).open(out);
    let mut file = file.map_err(|e| format!("{out}: {e}"))?;
    let text = recording.to_json().map_err(|e| e.to_string())?;
    std::io::Write::write_all(&mut file, text.as_bytes()).map_err(|e| format!("{out}: {e}"))?;
    println!(
        "recorded {:?} at step {} in {out}",
        recording.failed().failure,
        recording.failed().step
    );
    Ok(())
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("record") => {
            let [_, schedule, out] = args.as_slice() else {
                eprintln!("usage: raftrs-replay record SCHEDULE OUT");
                return ExitCode::from(UNREADABLE);
            };
            match record(schedule, out) {
                Ok(()) => ExitCode::SUCCESS,
                Err(why) => {
                    eprintln!("{why}");
                    ExitCode::FAILURE
                }
            }
        }
        Some("build") => {
            let control = cfg!(feature = "control-double-tick");
            let build = build();
            let line = serde_json::json!({
                "fixed": FIXED,
                "control_double_tick": control,
                "adapter": build.adapter,
                "source": build.source,
            });
            println!("{line}");
            ExitCode::SUCCESS
        }
        _ => replay_command(&args, &replaying(), RaftRsAdapter::start),
    }
}
