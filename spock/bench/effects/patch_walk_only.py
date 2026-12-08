# Turn the typed check off: the syntactic checks alone (RQ2 split).
import sys
p = sys.argv[1] + '/crates/spock_types/src/lower.rs'; s = open(p).read()
a = "    crate::effects::typed::check(&lowerer.program).map_err(one)?;\n"
b = "    crate::effects::typed::linear(&lowerer.program, tags).map_err(one)?;\n"
assert a in s and b in s
s = s.replace(a, "").replace(b, "    drop(tags);\n")
open(p, 'w').write(s)
