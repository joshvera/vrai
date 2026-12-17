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
