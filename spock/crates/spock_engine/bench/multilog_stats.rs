//! How big a search of several logs is, and how much an ideal partial-order reduction could
//! save it (RFD0008 slice 3, F0002). With `--experimental-movers`, measure actual search work
//! instead of the optimistic bound. See redteam/perf/multilog/README.md for the cases and the decision rule.
//!
//! usage: multilog_stats SPEC MODEL [--depth-first|--experimental-movers] NAME=PATH...
//!
//! Prints one JSON object: the outcome's kind, the seconds the measured search took (its
//! time includes the measuring), and the counters of [`spock_engine::trace::Stats`].

use spock_engine::trace::{MoverSearch, Options, Outcome, Search};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let usage =
        "usage: multilog_stats SPEC MODEL [--depth-first|--experimental-movers] NAME=PATH...";
    let [spec, model, rest @ ..] = &args[..] else {
        eprintln!("{usage}");
        std::process::exit(2);
    };
    let search = match (
        rest.iter().any(|a| a == "--depth-first"),
        rest.iter().any(|a| a == "--experimental-movers"),
    ) {
        (true, true) => {
            eprintln!("{usage}");
            std::process::exit(2)
        }
        (true, false) => Search::Depth,
        (false, true) => Search::ExperimentalMovers,
        _ => Search::Breadth,
    };
    let named: Vec<(&str, &str)> = rest
        .iter()
        .filter(|a| *a != "--depth-first" && *a != "--experimental-movers")
        .map(|a| a.split_once('=').unwrap_or_else(|| panic!("{a}: give a log as NAME=PATH")))
        .collect();
    if named.is_empty() {
        eprintln!("{usage}");
        std::process::exit(2);
    }
    let source = std::fs::read_to_string(spec).unwrap_or_else(|e| panic!("{spec}: {e}"));
    let program = spock_types::load_all(spec, &source, Some(model))
        .unwrap_or_else(|d| panic!("{spec}: {}", d[0].message));
    let texts: Vec<String> = named
        .iter()
        .map(|(_, path)| std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{path}: {e}")))
        .collect();
    let files: Vec<spock_types::LogFile> = named
        .iter()
        .zip(&texts)
        .map(|(&(name, path), text)| spock_types::LogFile { name, path, text })
        .collect();
    let (logs, _) = spock_types::logs(&program, &files, spock_types::Sends::Once)
        .unwrap_or_else(|d| panic!("{}", d[0].message));
    let report = spock_engine::validate_logs_stats(&program, &logs, &Options::default(), search);
    let outcome = match &report.report.outcome {
        Outcome::Matches { .. } => "matches",
        Outcome::InvariantViolated { .. } => "invariant",
        Outcome::PropertyViolated { .. } => "step_property",
        Outcome::Diverges { .. } => "diverges",
        Outcome::Error { .. } => "error",
    };
    let stats = report.stats.expect("validate_logs_stats measures");
    let bound = stats.pairs as f64 / stats.reduced_pairs.max(1) as f64;
    let label = match report.movers {
        Some(MoverSearch::Reduced) => "experimental_movers",
        _ if search == Search::Depth => "depth_first",
        _ => "breadth_first",
    };
    let mut output = serde_json::json!({
        "search": label,
        "outcome": outcome,
        "seconds": report.report.elapsed.as_secs_f64(),
        "stats": stats,
        "bound": if search == Search::Breadth { Some(bound) } else { None },
    });
    if let Some(movers) = report.movers {
        output["movers"] = serde_json::json!(movers);
    }
    println!("{output}");
}

/// Four independent workers alternate setting and clearing their own flag.
/// Pin the actual expanded cuts, not the optimistic second pass or a timing.
#[test]
fn experimental_movers_save_cuts_on_independent_logs() {
    let spec = r#"
struct State { a: Bool, b: Bool, c: Bool, d: Bool }
impl State {
    action init() -> State { State { a: false, b: false, c: false, d: false } }
    action set_a(self) -> State { Self { ..self, a: true } }
    action set_b(self) -> State { Self { ..self, b: true } }
    action set_c(self) -> State { Self { ..self, c: true } }
    action set_d(self) -> State { Self { ..self, d: true } }
    action clear_a(self) -> State { Self { ..self, a: false } }
    action clear_b(self) -> State { Self { ..self, b: false } }
    action clear_c(self) -> State { Self { ..self, c: false } }
    action clear_d(self) -> State { Self { ..self, d: false } }
    action next(self) -> State {
        any { self.set_a(), self.set_b(), self.set_c(), self.set_d(),
              self.clear_a(), self.clear_b(), self.clear_c(), self.clear_d() }
    }
}
model workers { init = State::init; next = State::next; deadlock = false; }
"#;
    let program = spock_types::load("workers.spock", spec, Some("workers")).unwrap();
    let names = ["a", "b", "c", "d"];
    let texts = names.map(|id| {
        let mut text = String::from("{\"state\":{}}\n");
        for op in ["set", "clear"].repeat(4) {
            text += &format!("{{\"action\":\"State::{op}_{id}\"}}\n");
        }
        text
    });
    let files: Vec<_> = names
        .into_iter()
        .zip(&texts)
        .map(|(name, text)| spock_types::LogFile { name, path: name, text })
        .collect();
    let (logs, _) = spock_types::logs(&program, &files, spock_types::Sends::Once).unwrap();
    let measure = |search| {
        let result =
            spock_engine::validate_logs_stats(&program, &logs, &Options::default(), search);
        assert!(matches!(result.report.outcome, Outcome::Matches { .. }));
        assert_eq!(result.report.matched, 36);
        assert_eq!(
            result.movers,
            (search == Search::ExperimentalMovers).then_some(MoverSearch::Reduced)
        );
        let stats = result.stats.unwrap();
        (stats.cuts, stats.pairs)
    };
    let full = measure(Search::Breadth);
    let movers = measure(Search::ExperimentalMovers);
    println!("workers (expanded cuts, pairs): full {full:?}, movers {movers:?}");
    assert_eq!(full, (9usize.pow(4) - 1, 9usize.pow(4) - 1));
    assert_eq!(movers, (32, 32));
}
