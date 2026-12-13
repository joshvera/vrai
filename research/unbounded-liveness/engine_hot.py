#!/usr/bin/env python3
"""L0 of `spock prove --infer`: `engine_hot.txt`, the functions of the engine's level loop and what it calls.

usage: engine_hot.py ENGINE_SRC > engine_hot.txt

`l1-build.md` §3.2 and §7 leg 1 allow L1 to add hunks to `search.rs` and `lib.rs` only outside the
functions this file lists. The list is the level loop (`levels` and `initial` in `search.rs`, the
worker side `crew`, `worker`, `perform`, `run_task`, `find_initial`) and everything they call,
transitively, among the functions defined in `search.rs`, `seen.rs`, `store.rs`, `vm.rs`,
`vm/native.rs` and `compile.rs`. Calls are matched by name, so a name defined twice brings in both
definitions: the list over-approximates, which makes the gate stricter, never looser. A method call
`.f(` is matched to methods (a `fn` inside an `impl`), a bare call `f(` to the free functions of the
same file, and a path call `T::f(` to both. Trait dispatch and closures stored in fields are followed only by name.
One line per function: `file:first-last name`.
"""
import os
import re
import sys

FILES = ["search.rs", "seen.rs", "store.rs", "vm.rs", "vm/native.rs", "compile.rs"]
ROOTS = {"search.rs": ["levels", "initial", "crew", "worker", "perform", "run_task", "find_initial", "keep", "problem"]}
FN = re.compile(r"^\s*(?:pub(?:\([\w:]+\))?\s+)?(?:const\s+)?(?:unsafe\s+)?(?:extern\s+\"C\"\s+)?fn\s+(\w+)", re.M)
CALL = re.compile(r"(\.|::)?\b(\w+)\s*(?:::<[^>]*>)?\s*\(")
KEYWORDS = {"if", "while", "for", "match", "loop", "return", "Some", "Ok", "Err", "fn", "move", "as", "in", "let"}


def body_end(text, start):
    """the offset past the `}` that closes the first `{` at or after start (strings and comments skipped)"""
    i, depth, n = text.index("{", start), 0, len(text)
    while i < n:
        c = text[i]
        if text.startswith("//", i):
            i = text.find("\n", i)
            continue
        if text.startswith("/*", i):
            i = text.find("*/", i) + 2
            continue
        if c == '"':
            i += 1
            while text[i] != '"':
                i += 2 if text[i] == "\\" else 1
        elif c == "'" and re.match(r"'(\\.|[^\\'])'", text[i:i + 4]):
            i = text.index("'", i + 1)
        elif c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
            if depth == 0:
                return i + 1
        i += 1
    return n


def functions(src):
    """(file, name, first line, last line, body, is a method) of every fn with a body"""
    out = []
    for f in FILES:
        text = open(os.path.join(src, f)).read()
        for m in FN.finditer(text):
            semi, brace = text.find(";", m.end()), text.find("{", m.end())
            if brace < 0 or 0 <= semi < brace:
                continue          # a declaration without a body
            end = body_end(text, m.end())
            first = text.count("\n", 0, m.start()) + 1
            line = text[text.rfind("\n", 0, m.start()) + 1:m.start() + 1]
            method = len(line) - len(line.lstrip()) > 0 or text[m.start()] in " \t"
            out.append((f, m.group(1), first, text.count("\n", 0, end) + 1, text[brace:end], method))
    return out


def main():
    fns = functions(sys.argv[1])
    by_name = {}
    for fn in fns:
        by_name.setdefault(fn[1], []).append(fn)
    hot = {fn[:4] for f, names in ROOTS.items() for fn in fns if fn[0] == f and fn[1] in names}
    todo = list(hot)
    bodies = {fn[:4]: fn[4] for fn in fns}
    while todo:
        fn = todo.pop()
        for sep, name in set(CALL.findall(bodies[fn])):
            if name in KEYWORDS:
                continue
            for g in by_name.get(name, []):
                if (sep == "." and not g[5]) or (sep == "" and (g[5] or g[0] != fn[0])):
                    continue
                if g[:4] not in hot:
                    hot.add(g[:4])
                    todo.append(g[:4])
    for f, name, a, b in sorted(hot, key=lambda t: (FILES.index(t[0]), t[2])):
        print(f"{f}:{a}-{b} {name}")


if __name__ == "__main__":
    main()
