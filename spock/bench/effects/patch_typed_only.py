# Turn the syntactic checks off: the typed check alone (RQ2 split).
import sys
p = sys.argv[1] + '/crates/spock_types/src/effects/mod.rs'; s = open(p).read()
a = """fn skip_syntactic() -> bool {
    #[cfg(test)]
    return SKIP_SYNTACTIC.with(|s| s.get());
    #[cfg(not(test))]
    false
}"""
assert a in s
s = s.replace(a, "fn skip_syntactic() -> bool {\n    true\n}")
open(p, 'w').write(s)
