//! Closed set of variants of vrai-demo/model/sync.spock
//! at da4931ad03b810457f62f8916c62d5cfbbe9c7b9.
//! Each change applies to one side only, before normal parsing and lowering.
pub const ORIGINAL: &str = include_str!("sync.spock");
pub const BLOB: &str = "19a5ab1eba71877389db8a4285ca335cf4d29753";
pub const LIMIT: usize = 10_000;

pub struct Case {
    pub system: String,
    pub server: String,
    pub limit: usize,
}

pub fn fixture(name: &str) -> Result<Case, String> {
    let mut case = Case { system: ORIGINAL.into(), server: ORIGINAL.into(), limit: LIMIT };
    let submit = "action submit(self, d: Device, c: Count) -> State {";
    match name {
        "original" => {}
        "stale" => {
            case.server = ORIGINAL
                .replace(submit, &format!("{submit}\n        require c >= self.delivered[d];"));
        }
        "drop" | "successor" => {
            let body = |action: &str| {
                ORIGINAL
                    .split_once(&format!("action {action}(self, d: Device, c: Update) -> State {{"))
                    .and_then(|(_, rest)| rest.split_once("\n    }"))
                    .map(|(code, _)| code)
                    .ok_or("missing action in fixture")
            };
            let good = body("drop")?;
            let bad = body("deliver")?;
            let replacement = if name == "drop" {
                bad.to_owned()
            } else {
                format!(
                    "\n        any variant: Device {{ if variant == 0 {{ {good} }} else {{ {bad} }} }}"
                )
            };
            case.system = ORIGINAL.replace(good, &replacement);
        }
        "start" => {
            // A second, well-formed start with A's 1 already delivered.
            case.system = ORIGINAL.replace(
                "Tally { total: 0, counts: [0, 0] }",
                "any { Tally { total: 0, counts: [0, 0] }, Tally { total: 1, counts: [1, 0] } }",
            );
            for field in ["delivered", "local", "sent", "ack"] {
                case.system = case
                    .system
                    .replace(&format!("{field}: [0, 0]"), &format!("{field}: [store.count(0), 0]"));
            }
        }
        "empty" => {
            case.server = ORIGINAL
                .replace("let store = Store::new();", "require false; let store = Store::new();")
        }
        "observation" => case.server = ORIGINAL.replace("counts", "counters"),
        "overflow" => {
            case.server = ORIGINAL.replace(
                "self.submit(d, c)",
                "self.submit(d, c), self.submit(d, 9223372036854775807 + c - 9223372036854775807)",
            )
        }
        "limit" => case.limit = 1,
        "constrained" => {
            case.server =
                ORIGINAL.replace("..protocol;", "..protocol; constraints = [State::exact_tally];")
        }
        "fair" => {
            case.system =
                ORIGINAL.replace("..lossy;", "..lossy; fairness = [weakly_fair(State::next)];")
        }
        _ => return Err(format!("unsupported fixture {name:?}")),
    }
    Ok(case)
}

// Hash exactly the bytes passed to the lowerer. No object is written.
pub fn blob(source: &str) -> Result<String, String> {
    use std::io::Write;
    use std::process::{Command, Stdio};
    let mut git = Command::new("git")
        .args(["hash-object", "--stdin"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|e| e.to_string())?;
    let written = git.stdin.take().ok_or("no git stdin")?.write_all(source.as_bytes());
    let out = git.wait_with_output().map_err(|e| e.to_string())?;
    written.map_err(|e| e.to_string())?;
    if !out.status.success() {
        return Err("git hash-object failed".into());
    }
    Ok(String::from_utf8(out.stdout).map_err(|e| e.to_string())?.trim().to_owned())
}
