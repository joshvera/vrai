"""Bounded syntax traversal for the experimental rule sweep.

Lean: saturated Tm applications in translator definitions reachable from Main.
Rust: direct enum-to-enum match arms in lowering/compilation. Don't mutate
patterns, opcode consumers, helper arithmetic or proofs. No compiler required.
"""
from collections import Counter
from dataclasses import dataclass
import hashlib
from pathlib import Path
import re

PIPELINE = Path("formal/Pipeline")
TR = PIPELINE / "Pipeline/Surface/Tr"
RUST_SUITES = {"spock_types": "ir", "spock_engine": "walk", "spock_gpu": "packed"}
SWAPS = {"Add": "Sub", "Lt": "Le"}
ARITY = {"Tm.lt": 2, "Tm.add": 2, "Tm.not": 1, "Tm.intLit": 1, "Tm.ite": 3, "Tm.and": 2}


@dataclass(frozen=True)
class Mutant:
    id: str
    suite: str
    path: str
    line: int
    offset: int
    before: str
    after: str
    source_sha256: str

    @property
    def op(self) -> str:
        return self.id.split(".")[1]

    def apply(self, source: str) -> str:
        end = self.offset + len(self.before)
        if (hashlib.sha256(source.encode()).hexdigest() != self.source_sha256
                or source[self.offset:end] != self.before):
            raise ValueError(f"{self.id}: source changed since enumeration")
        return source[:self.offset] + self.after + source[end:]


# Keep source spans. Skip trivia, but keep literals opaque so, for example,
# delimiters inside a diagnostic can't terminate a grouped argument.
TOKEN = re.compile(r"""\s+|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\\n])'|[\w][\w'!?]*(?:\.[\w][\w'!?]*)*|::|=>|.""", re.S)
RAW = re.compile(r'(?:b|c)?r(#{0,255})"')
PAIRS = {"(": ")", "[": "]", "{": "}", "⟨": "⟩"}


def tokens(source: str, lean: bool):
    line, start, stop = ("--", "/-", "-/") if lean else ("//", "/*", "*/")
    i = 0
    while i < len(source):
        if source.startswith(line, i):
            i = source.find("\n", i)
            if i < 0:
                return
        elif source.startswith(start, i):
            depth = 1
            i += 2
            while depth:
                if i == len(source):
                    raise ValueError("unclosed block comment")
                if source.startswith((start, stop), i):
                    depth += 1 if source.startswith(start, i) else -1
                    i += 2
                else:
                    i += 1
        elif not lean and (raw := RAW.match(source, i)):
            close = '"' + raw[1]
            end = source.index(close, raw.end()) + len(close)
            yield source[i:end], i, end
            i = end
        else:
            m = TOKEN.match(source, i)
            if not m[0].isspace():
                yield m[0], i, m.end()
            i = m.end()


def groups(words: list[str]) -> dict[int, int]:
    """Map each grouped term to the token after its matching delimiter."""
    stack, ends = [], {}
    for i, word in enumerate(words):
        if word in PAIRS:
            stack.append(i)
        elif word in PAIRS.values():
            if not stack or PAIRS[words[stack[-1]]] != word:
                raise ValueError(f"unmatched {word} at token {i}")
            ends[stack.pop()] = i + 1
    if stack:
        raise ValueError(f"unclosed group at token {stack[-1]}")
    return ends


def lean_edits(name, args):
    if name == "Tm.intLit":
        for op, sign in (("plus-one", "+"), ("minus-one", "-")):
            yield "values", op, f"Tm.intLit ({args[0]} {sign} 1)"
    elif name == "Tm.ite":
        yield "values", "swap-branches", f"Tm.ite {args[0]} {args[2]} {args[1]}"
    elif name == "Tm.and":
        yield "operators", "drop-conjunct", args[0]
    elif name == "Tm.not":
        yield "operators", "negate", args[0]
    else:
        op = name[3:]
        other = SWAPS[op.capitalize()].lower()
        yield "operators", f"{op}-{other}", f"Tm.{other} {args[0]} {args[1]}"


def scan(path: Path, source: str, excluded: list[dict]) -> list[Mutant]:
    lean = path.suffix == ".lean"
    suite = "expr" if lean else RUST_SUITES[path.parent.parent.name]
    spans = list(tokens(source, lean))
    words = [w for w, _, _ in spans]
    ends = groups(words)
    digest = hashlib.sha256(source.encode()).hexdigest()
    decl = None
    seen = Counter()
    outputs = set()
    declarations = ("def", "abbrev", "theorem", "lemma", "example", "instance") if lean else ("fn",)
    rows = []

    def exclude(reason):
        excluded.append(dict(path=str(path), line=source.count("\n", 0, spans[i][1])+1,
                             token=word, reason=reason))

    for i, word in enumerate(words):
        if word in declarations:
            decl = words[i+1] if word in ("def", "abbrev", "fn") else None
            continue
        if lean:
            if word not in ARITY:
                continue
            args = []
            end = i + 1
            for _ in range(ARITY[word]):
                if end in ends:
                    nxt = ends[end]
                elif end < len(words) and re.fullmatch(r"\w[\w'.!?]*", words[end]):
                    nxt = end + 1
                else:
                    break
                args.append(source[spans[end][1]:spans[nxt-1][2]])
                end = nxt
            if len(args) != ARITY[word]:
                exclude("partial application or unsupported argument syntax")
                continue
            node = first = i
            edits = lean_edits(word, args)
        else:
            if i in outputs or word not in SWAPS or i < 2 or words[i-1] != "::":
                continue
            # Bind the output of a direct match arm, never the pattern.
            if words[i+1:i+2] != ["=>"]:
                exclude("outside a direct match arm")
                continue
            node = i - 2
            rhs = i + 2
            limit = ends.get(rhs, rhs + 3)
            while rhs in ends and words[rhs] in ("(", "{"):
                rhs += 1
            first = rhs + 2
            end = first + 1
            if (words[rhs+1:end] != ["::", word] or any(t not in ("}", ")") for t in words[end:limit])
                    or (limit == end and words[end:end+1] not in ([","], ["}"]))):
                exclude("not a direct same-variant mapping")
                continue
            outputs.add(first)
            edits = [(suite, f"{word}-{SWAPS[word]}".lower(), SWAPS[word])]
        if not decl:
            exclude("outside a translator definition")
            continue
        start, finish = spans[first][1], spans[end-1][2]
        before = source[start:finish]
        # A declaration-local syntax address, independent of trivia and lines.
        # Only identical siblings need an occurrence index.
        key = " ".join(words[node:end])
        address = hashlib.sha256(key.encode()).hexdigest()[:12]
        prefix = f"{path.stem}.{decl}.{address}"
        seen[prefix] += 1
        for family, op, after in edits:
            if after == before:
                exclude("identical replacement")
                continue
            name = f"{suite}.{op}.{prefix}.{seen[prefix]}"
            rows.append(Mutant(name, family, str(path), source.count("\n", 0, start)+1,
                               start, before, after, digest))
    return rows


def imported(package: Path) -> set[Path]:
    """Follow local Lean module headers without consulting or building oleans."""
    todo = [package / "Main.lean"]
    found = set()
    while todo:
        path = todo.pop()
        if path not in found:
            found.add(path)
            header = (word for word, _, _ in tokens(path.read_text(), True))
            for word in header:
                if word in ("module", "prelude", "public", "meta"):
                    continue
                if word != "import":
                    break
                module = next(header)
                if module.startswith("Pipeline."):
                    todo.append(package / (module.replace(".", "/") + ".lean"))
    return found


def inventory(root: Path, excluded: list[dict] | None = None) -> list[Mutant]:
    skips = [] if excluded is None else excluded
    modules = imported(root / PIPELINE)
    rows = []
    for path in sorted((root / TR).glob("*.lean")):
        if path not in modules:
            skips.append(dict(path=str(path.relative_to(root)), reason="outside Main import closure"))
        else:
            rows.extend(scan(path.relative_to(root), path.read_text(), skips))
    for file in ("compile.rs", "lower.rs"):
        for path in sorted(root.glob("spock/crates/*/src/" + file)):
            if path.parent.parent.name not in RUST_SUITES:
                skips.append(dict(path=str(path.relative_to(root)), reason="no differential suite"))
            else:
                rows.extend(scan(path.relative_to(root), path.read_text(), skips))
    if len({m.id for m in rows}) != len(rows):
        raise ValueError("duplicate mutation ID")
    return sorted(rows, key=lambda m: m.id)
