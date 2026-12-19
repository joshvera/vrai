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

fn model(state: &str, next: &str, items: &str, model_entries: &str) -> String {
    format!(
        "{state}
         impl State {{
             action init() -> State {{ State {{ x: (0, 1) }} }}
             action next(self) -> State {{ {next} }}
             {items}
         }}
         model m {{ init = State::init; next = State::next; {model_entries} }}"
    )
}

fn plain(next: &str, items: &str, entries: &str) -> String {
    model("struct State { x: (Int, Int) }", next, items, entries)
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
            source: plain("self", "fn id<T>(v: T) -> T { v }", ""),
            refusal: "unsupported generic functions",
            admitted: compat(),
        },
        Probe {
            name: "ghost field",
            source: model("struct State { x: (Int, Int), #seen: Int }", "self", "", ""),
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
        let refused = match load("m.spock", &probe.source, Some("m")) {
            Ok(_) => false,
            Err(d) => d.message.contains(probe.refusal),
        };
        if refused == probe.admitted {
            wrong.push(format!(
                "{}: expected {}, got {}",
                probe.name,
                if probe.admitted { "admitted" } else { "refused" },
                if refused { "refused" } else { "admitted" },
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
