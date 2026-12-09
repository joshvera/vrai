#!/usr/bin/env python3
"""Single-edit mutants of corpus files, for D0's two directions (F0019 S2).

Each mutant changes one occurrence of one textual pattern in an entry file and is written
beside the original (so its `use`s resolve) as `__mut_<n>_<name>.spock`. Most mutants are
ill-typed, and some stay well typed: `lower.rs` decides which, and `surface d0` compares.

usage: mutants.py OUT_LIST SEED FILE...   (writes the mutants, lists their paths in OUT_LIST)
       mutants.py --clean FILE...         (removes the mutants beside FILE...)
"""
import os
import random
import re
import sys

EDITS = [
    (r"\btrue\b", "1"), (r"\bfalse\b", "0"), (r" \+ ", " && "), (r" == ", " + "),
    (r" && ", " + "), (r"\.len\(\)", ".is_empty()"), (r"-> Bool", "-> Int"),
    (r": Nat\b", ": Int"), (r": Int\b", ": Nat"), (r"\bSome\(", "None("), (r"\.\.=", ".."),
    (r"\bself\.(\w+)", r"self.\1_x"), (r"\bNone\b", "Some(0)"), (r" in ", " + "),
    (r"\{\}", "[]"), (r"\[\]", "{}"), (r" < ", " | "), (r"\b0\b", "-1"), (r"\b1\b", "true"),
    (r"require ", "let _z = "), (r"\bany\b", "all"), (r"\ball\b", "any"), (r"\bexists\b", "any"),
    (r": Bool\b", ": Nat"), (r"\.insert\(", ".push("), (r"\bSet<", "Seq<"), (r"\bSeq<", "Set<"),
    (r"\bMap<(\w+), ", "Map<Bool, "), (r"\.head\(\)", ".tail()"), (r"\bmatch\b", "if"),
    (r"\belse\b", ""), (r" - ", " ++ "), (r"\|", "&"), (r"\.\.self", "..0"),
]


def mutate(text, rng):
    for _ in range(50):
        pat, rep = rng.choice(EDITS)
        hits = [m for m in re.finditer(pat, text)]
        # Skip hits inside comments.
        hits = [m for m in hits if "//" not in text[text.rfind("\n", 0, m.start()) + 1:m.start()]]
        if not hits:
            continue
        m = rng.choice(hits)
        return text[:m.start()] + m.expand(rep) + text[m.end():], f"{pat} -> {rep} at {m.start()}"
    return None, None


def main():
    if sys.argv[1] == "--clean":
        for f in sys.argv[2:]:
            d = os.path.dirname(f) or "."
            for g in os.listdir(d):
                if g.startswith("__mut_"):
                    os.remove(os.path.join(d, g))
        return
    out, seed, files = sys.argv[1], int(sys.argv[2]), sys.argv[3:]
    rng = random.Random(seed)
    paths = []
    for n, f in enumerate(files):
        text = open(f).read()
        new, what = mutate(text, rng)
        if new is None:
            continue
        p = os.path.join(os.path.dirname(f), f"__mut_{seed}_{n}_{os.path.basename(f)}")
        with open(p, "w") as w:
            w.write(f"// mutant of {f}: {what}\n" + new)
        paths.append(p)
    with open(out, "w") as w:
        w.write("\n".join(paths) + "\n")


if __name__ == "__main__":
    main()
