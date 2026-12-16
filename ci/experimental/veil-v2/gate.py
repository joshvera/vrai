"""Strict checks for the reviewed InteropVeil pair. No build is run on import."""
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
AUDITOR = HERE.parents[2] / "formal/experimental/veil-v2/AuditV2.lean"
# The subjects are reconstructed Git trees. Neither requires a published commit.
ANCHOR = "a19a7596b2a54ae3261b6ddfd50ce190d364d464"
PARENT = "c0be7be5aca4b640aed2624a73fac73e2ec8ee96"
HEAD = "02116f5922f63904eb4577eff7822422648e077a"
SOURCE = {
    PARENT: "a1a90428b67d505acbe3011791a36af799800bdb0ed1d38b7e6fd6a7cf277ef0",
    HEAD: "bf1bb9a0cc98f6a4b30465fe4747b12d430d4cdee9003a8f9b8b82e2517e31b3",
}
AUDIT = "24eb4335d9c0681e2fbda63677682c58e5c1dc958d55144abd518e3d2c780acd"
LOCK = "742791464d61b87e3c5caa565a648b6e89dcdbdd88a15770de982550a5cf7de7"
NEW = tuple("InteropVeil.Safety." + n for n in
            ("noThrow_iff", "transfer", "Controls.identity_safe", "Controls.omitted_throw"))
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def checked(path, expected):
    data = path.read_bytes()
    require(digest(data) == expected, f"digest mismatch for {path}")
    return data


def check_audit():
    require(AUDITOR.is_file() and AUDITOR.resolve(strict=True) == AUDITOR, "missing or linked audit")
    checked(AUDITOR, AUDIT)


OLD = tuple(checked(HERE / "roots.txt",
    "cb05373704f22cc1a32d1dfbee2d6f084ce38a6886b0d49711987cbbcf2af6f6").decode().splitlines())
PINS = json.loads(checked(HERE / "packages.json",
    "c678f69d0d06facd84a136d1ae46367d6530ff7a03559142cf532f5ca73749ab"))
require(len(set(OLD)) == len(OLD) == 63 and len(set(NEW)) == 4, "inventory")
EQUATIONS = ("InteropVeil.ofTrans.eq_def", "InteropVeil.toTrans.eq_def")
SOURCE_PARENT = OLD + EQUATIONS
require(len(set(SOURCE_PARENT)) == 65 and len(set(SOURCE_PARENT + NEW)) == 69,
        "source-only inventory")


def pins(manifest, observed):
    require(digest(manifest) == LOCK, "wrong manifest")
    rows = json.loads(manifest)["packages"]
    for kind, field in (("git", "rev"), ("path", "dir")):
        entries = [(r["name"], r[field]) for r in rows if r["type"] == kind]
        require(len(entries) == len(PINS[kind]) and dict(entries) == PINS[kind], kind)
    require(len(rows) == 14 and observed == PINS["git"], "checkout pins")


def compiler(line):
    match = re.fullmatch(r"Lean \(version 4\.35\.0, [^,\n]+, commit ([0-9a-f]{40}), Release\)\n", line)
    require(match, "wrong compiler or missing compiler identity")
    return match[1]


DIAGNOSTIC = (r"(?i)sorry|admitted proof|(?:^|\s)(?:error(?:\([^)]*\))?:|"
              r"fatal:|panic|uncaught exception|build failed|failed to build|✖|"
              r"some required targets logged failures|FAIL(?:ED)?\b)")


def clean_output(data, code):
    require(code == 0, f"process exited {code}")
    require(data.endswith(b"\n") and b"\r" not in data and b"\x00" not in data
            and b"\x1b" not in data, "empty, truncated or nonplain log")
    text = data.decode("utf8")
    require(not re.search(DIAGNOSTIC, text), "error or admission in log")
    return text


def build(data, code):
    text = clean_output(data, code)
    require(re.fullmatch(r"Build completed successfully \([1-9]\d* jobs?\)\.",
                         text.splitlines()[-1]), "missing Lake success footer")
    require(text.count("Build completed successfully") == 1, "duplicate Lake footer")
    return text


def axset(raw):
    names = [] if not raw else [s.strip() for s in raw.split(",")]
    require(len(names) == len(set(names)) and set(names) <= ALLOWED, f"unexpected axioms {raw}")
    return sorted(names)


def inventory_digest(rows):
    return digest(json.dumps(rows, sort_keys=True, separators=(",", ":")).encode())


class ParentInventoryError(ValueError):
    """Private, already parsed differences. Never expose failed rows as a baseline."""

    def __init__(self, rows):
        self.missing = set(OLD) - rows.keys()
        self.extra = rows.keys() - set(OLD)
        self.fingerprint = inventory_digest(rows)
        super().__init__(f"wrong parent roots (expected {len(OLD)}, observed {len(rows)}): "
                         f"{sorted(self.missing | self.extra)}")


def _parse_rows(data, code, stage):
    """Require closed log rows. Only Lean's indented line breaks inside arrays may wrap."""
    require(stage in ("parent", "candidate", "audit"), "stage")
    audit = stage == "audit"
    text = clean_output(data, code) if audit else build(data, code)
    rows, passed = {}, {}
    lines = iter(text.split("\n")[:-1])
    for line in lines:
        if audit:
            if not line.strip():
                continue
            # Direct Lean output may be bare. Lake build rows never may.
            line = re.sub(r"^info: (?:[^\n]*?/)?AuditV2\.lean:[0-9]+:[0-9]+: ", "", line)
        else:
            if not re.search(r"axiom|\bPASS\b|['’]InteropVeil\.", line, re.I):
                continue
            origin = re.match(r"^info: InteropVeil\.lean:[1-9][0-9]*:(?:0|[1-9][0-9]*): ", line)
            require(origin, f"malformed build origin {line[:180]}")
            line = line[origin.end():]
        while "[" in line and "]" not in line:
            more = next(lines, "")
            require(more.startswith((" ", "\t")), "truncated axiom list")
            line += " " + more.strip()
        hit = re.fullmatch(r"PASS ([\w.]+) \[([^\[\]]*)\]", line)
        row = re.fullmatch(r"'([\w.]+)' (?:depends on axioms: \[([^\[\]]+)\]|"
                           r"does not depend on any axioms)", line)
        require(row or (audit and hit), f"malformed audit row {line[:180]}")
        result, match = (passed, hit) if hit else (rows, row)
        name = match[1]
        require(name not in result, f"duplicate row {name}")
        result[name] = axset(match[2])
        if not audit and match[2] is not None:
            # Standalone parsing must also refuse changes hidden by axset's normalization.
            require(match[2] == ", ".join(item.strip() for item in match[2].split(",")),
                    "matrix axiom spacing")
    return rows, passed


def source_only_roots(stage):
    require(stage in ("parent", "candidate"), "foreign subject")
    return SOURCE_PARENT if stage == "parent" else SOURCE_PARENT + NEW


def source_only_rows(data, code, stage, previous, *, mode, argv):
    """Accept exact build rows only for the receipt-free source-only experiment.

    The imported kernel and both structural equation types still need checking.
    """
    require(mode == "source-only" and argv == ["lake", "--no-cache", "build"], "wrong build argv")
    roots = source_only_roots(stage)
    require((stage == "parent") == (previous is None), "wrong comparison order")
    rows, _ = _parse_rows(data, code, stage)
    require(set(rows) == set(roots), "comparison identities")
    require(any(rows.values()), "no dependencies reported anywhere")
    if stage == "candidate":
        require({n: rows[n] for n in SOURCE_PARENT} == previous, "shared dependencies changed")
    return rows


def reports(data, code, stage, previous=None):
    """Keep the protected verifier's original 63/67 inventory and four exact audit rows."""
    rows, passed = _parse_rows(data, code, stage)
    if stage != "parent":
        require(isinstance(previous, dict), "missing preceding stage")
    if stage == "audit":
        require(set(previous) == set(OLD + NEW), "wrong candidate inventory")
        require(set(rows) == set(passed) == set(NEW), "missing or extra audit rows")
        require(rows == passed, "PASS and printed axioms disagree")
        require(rows == {n: previous[n] for n in NEW}, "build and exact audit disagree")
    else:
        expected = set(OLD) | (set(NEW) if stage == "candidate" else set())
        if stage == "parent" and set(rows) != expected:
            raise ParentInventoryError(rows)
        require(set(rows) == expected, f"wrong {stage} roots {sorted(set(rows) ^ expected)}")
        require(any(rows.values()), "no dependencies reported anywhere")
        if stage == "candidate":
            require({n: rows[n] for n in OLD} == previous, "parent dependencies changed")
    return rows
