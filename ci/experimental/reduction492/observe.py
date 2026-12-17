"""Only instrument temporary copies. Observe the actual post-flattening IR and POR choices."""
from pathlib import Path


def insert(file, anchor, extra):
    path = Path("crates/spock_engine/src") / file
    src = path.read_text()
    if src.count(anchor) != 1:
        raise ValueError(anchor)
    path.write_text(src.replace(anchor, anchor + extra))


insert("search.rs", "let search_prog = coi.as_ref().map_or(active, |c| &c.program);", '''
    eprintln!("PROJECTION flat={} coi={:?}", flat.is_some(),
              coi.as_ref().map(|c| (&c.live_fields, &c.dead_fields)));
    eprintln!("IR {:?}", search_prog);''')
insert("compile.rs", "for plan in crate::por::plan(program) {", '''
            eprintln!("AMPLE {:?}", plan);''')

# Observe complete breadth-first levels. Never set max_distinct (it disables POR).
# For large cases stop the process with a dedicated non-verdict status.
insert("search.rs", "self.progress(depth);", '''
            eprintln!("LEVEL {} {} {}", depth, self.distinct, self.generated);
            if self.distinct >= 250_000 && std::env::var_os("PREFIX_ONLY").is_some() {
                std::process::exit(42);
            }''')

# Only the PR has this guard. Tag its actual return, without re-running the check.
guard = "if !flow.commutes_with_projection() {"
if guard in Path("crates/spock_ir/src/coi.rs").read_text():
    insert("../../spock_ir/src/coi.rs", guard, '\n        eprintln!("STATE_FLOW_DECLINED");')
