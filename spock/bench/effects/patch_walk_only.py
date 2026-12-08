# Turn the typed check off: the syntactic checks alone (RQ2 split).
import sys
p = sys.argv[1] + '/crates/spock_types/src/effects/mod.rs'; s = open(p).read()
a = """pub(crate) fn skip_typed() -> bool {
    #[cfg(test)]
    return SKIP_TYPED.with(|s| s.get());
    #[cfg(not(test))]
    false
}"""
assert a in s
s = s.replace(a, "pub(crate) fn skip_typed() -> bool {\n    true\n}")
open(p, 'w').write(s)
