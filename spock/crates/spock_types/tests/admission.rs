//! P0. Each experimental flag admits only its own syntax, whichever other flags are on.
//!
//! Run under the ordinary, ghost-only, compatibility-only and combined builds, this holds the
//! admitted set to exactly what the enabled flags name.
use spock_types::load;

struct Probe {
    name: &'static str,
    source: String,
    refusal: &'static str,
    admitted: bool,
}

fn model(state: &str, init: &str, next: &str, items: &str, model_entries: &str) -> String {
    format!(
        "{state}
         impl State {{
             action init() -> State {{ {init} }}
             action next(self) -> State {{ {next} }}
             {items}
         }}
         model m {{ init = State::init; next = State::next; {model_entries} }}"
    )
}

fn plain(next: &str, items: &str, entries: &str) -> String {
    model("struct State { x: (Int, Int) }", "State { x: (0, 1) }", next, items, entries)
}

fn ghost() -> bool {
    cfg!(feature = "experimental-ghost-carriers")
}

fn struct_lets() -> bool {
    cfg!(feature = "experimental-struct-lets")
}

fn compat() -> bool {
    cfg!(feature = "experimental-upstream")
}

fn probes() -> Vec<Probe> {
    vec![
        Probe {
            name: "action match guard",
            source: plain("match self.x.0 { n if n == 0 => self, _ => self }", "", ""),
            refusal: "unsupported action match guards",
            admitted: compat(),
        },
        Probe {
            name: "predicate pattern",
            source: plain(
                "self",
                "fn check() -> Temporal { always(fn(State { x: (a, b) }) -> Bool { a + 1 == b }) }",
                "properties = [State::check];",
            ),
            refusal: "unsupported predicate patterns",
            admitted: compat(),
        },
        Probe {
            name: "struct pattern in let",
            source: plain("let State { x: y } = self; self", "", ""),
            refusal: "unsupported struct patterns in let bindings",
            admitted: struct_lets(),
        },
        Probe {
            name: "generic function",
            source: format!("fn id<T>(v: T) -> T {{ v }}\n{}", plain("self", "", "")),
            refusal: "unsupported generic functions",
            admitted: compat(),
        },
        Probe {
            name: "ghost field",
            source: model(
                "struct State { x: (Int, Int), #seen: Int }",
                "State { x: (0, 1), #seen: 0 }",
                "self",
                "",
                "",
            ),
            refusal: "unsupported ghost fields",
            admitted: ghost(),
        },
        Probe {
            name: "covers setting",
            source: plain("self", "", "covers = [];"),
            refusal: "`covers` requires the experimental",
            admitted: ghost(),
        },
    ]
}

#[test]
fn each_flag_admits_exactly_its_own_syntax() {
    let mut wrong = Vec::new();
    for probe in probes() {
        let outcome = load("m.spock", &probe.source, Some("m"));
        let ok = match (&outcome, probe.admitted) {
            (Ok(_), true) => true,
            (Err(d), false) => d.message.contains(probe.refusal),
            _ => false,
        };
        if !ok {
            let got = match &outcome {
                Ok(_) => "loaded".to_owned(),
                Err(d) => format!("failed with {:?}", d.message),
            };
            wrong.push(format!(
                "{}: expected {}, got {got}",
                probe.name,
                if probe.admitted { "a clean load" } else { probe.refusal },
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
