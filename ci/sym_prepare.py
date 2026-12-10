#!/usr/bin/env python3
"""Prepares a checkout of spock to build tools/spock/sym_walk_dump.rs for ci/symdiff.py:
deletes the engine's refusals to walk a model with a symmetry or with state constraints, so
that the walks run the symmetric evaluator, and adds the dump as an example of spock_engine.
Fails unless each refusal is found exactly once, in `walked`; nothing else in the engine
changes.

usage: sym_prepare.py SPOCK_DIR"""
import os, shutil, sys

spock = sys.argv[1]
path = os.path.join(spock, "crates/spock_engine/src/search.rs")
src = open(path).read()
start = src.index("    fn walked(")
end = src.find("\n    fn ", start + 1)
# A walk ignores state constraints once their refusal is gone: it steps on from a state a
# check would leave out, which the evaluators can still be compared at.
for refusal in ["        if compiled.symmetry.is_some() {\n            return refuse(Refused::Symmetry);\n        }\n",
                "        if !compiled.constraints.is_empty() || !compiled.step_constraints.is_empty() {\n"
                "            return refuse(Refused::Constraints);\n        }\n"]:
    at = src.find(refusal, start)
    if at < 0 or at > end or src.count(refusal, start, end) != 1:
        sys.exit(f"{path}: a refusal in `walked` is not where sym_prepare.py expects it:\n{refusal}")
    src = src[:at] + src[at + len(refusal):]
    end -= len(refusal)
open(path, "w").write(src)

shutil.copy(os.path.join(os.path.dirname(__file__), "../tools/spock/sym_walk_dump.rs"),
            os.path.join(spock, "crates/spock_engine/bench/sym_walk_dump.rs"))
toml = os.path.join(spock, "crates/spock_engine/Cargo.toml")
t = open(toml).read()
if "[dev-dependencies]\n" not in t:
    sys.exit(f"{toml}: no [dev-dependencies]")
if "spock_syntax" not in t.split("[dev-dependencies]", 1)[1]:
    t = t.replace("[dev-dependencies]\n", "[dev-dependencies]\nspock_syntax = { workspace = true }\n", 1)
t += '\n[[example]]\nname = "sym_walk_dump"\npath = "bench/sym_walk_dump.rs"\n'
open(toml, "w").write(t)
print(f"{spock}: walks no longer refuse a symmetry or constraints; example sym_walk_dump added")
