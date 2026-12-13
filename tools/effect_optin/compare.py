"""Compare the F0014 migration by source, model, refusal and action, including Lean consumers."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
import re
import subprocess
import sys

from build import BASE, git

HERE = Path(__file__).resolve().parent
DUAL = "spock/bench/traits/dual_pipeline_traits.spock"
IMPORTED = "formal/Discipline/examples/imported_ring.spock"
LIB = "formal/Discipline/examples/ring_net.spock"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def sources(base, head, out):
    # The base already includes #128. Count its declarations without rewriting
    # them, then check the remaining fixtures against the actual merge base.
    def modified(start, end):
        return set(git("-C", head, "diff", "--no-ext-diff", "--diff-filter=M", "--name-only",
                       start, end, "--", "*.spock").splitlines())

    inherited = modified(BASE + "^", BASE)
    added = modified(BASE, "HEAD")
    require(len(inherited) == 277 and len(added) == 5 and inherited.isdisjoint(added),
            f"unexpected migration scope: {len(inherited)} inherited, {sorted(added)} changed")
    files = sorted(inherited | added)
    inventory = sha256(("\n".join(files) + "\n").encode()).hexdigest()
    require(inventory == "bd30b6714f89ddbf4e91bafd1e2887049177daeee1a9d1854a1b9d88dbba48ac",
            f"changed migration inventory ({len(files)} files, SHA-256 {inventory})")
    counts, changes = Counter(), Counter()
    with (out / "migration.tsv").open("w") as log:
        print("file", "declarations", "from", "base-SHA256", "head-SHA256", sep="\t", file=log)
        for path in files:
            old, new = base / path, head / path
            restored, n = re.subn(rb"\beffect(?=\s+\w+\s*(?:<[^>]*>)?\s*\{)", b"trait", new.read_bytes())
            expected = restored if path in added else new.read_bytes()
            require(n and expected == old.read_bytes(), f"{path}: unexpected source change")
            changes["opt-in" if path in added else "#128"] += n
            counts[n] += 1
            print(path, n, "opt-in" if path in added else "#128", digest(old), digest(new), sep="\t", file=log)
    require(changes == {"#128": 322, "opt-in": 6}, changes)
    print("declarations by change", dict(changes))
    print("migration", len(files), "files", sum(counts.elements()), "declarations", dict(counts))
    plain = sorted(str(p.relative_to(base)) for p in (base / "spock/bench/traits").glob("*.spock"))
    require(len(plain) == 5 and all(digest(base / p) == digest(head / p) for p in plain), "plain controls")
    return files + [IMPORTED], plain


def cases(work):
    path = "spock/crates/spock_types/tests/effect_cases/VERDICTS"
    require(digest(work / "base" / path) == digest(work / "head" / path), "changed case oracle")
    rows = [line.split("\t", 2) for line in (work / "base" / path).read_text().splitlines()]
    for half in ["both", "walk", "typed"]:
        cases = {name: result for name, kind, result in rows if kind == half}
        require(len(cases) == 136 and len(rows) == 408, half)
        print(half, len(cases), "refused on each side", sum(v != "ok" for v in cases.values()))
    twins = []
    for side in ["base", "head"]:
        log = (work / (side + ".log")).read_text()
        tests = re.findall(r"test result: ok\. (\d+) passed;", log)
        require(tests == ["3"], f"{side}: case tests {tests}")
        records = re.findall(r"\b(generic|imported) (\w+): (.+)", log)
        table = {(kind, name): outcome for kind, name, outcome in records}
        require(len(records) == 272 and table.keys() ==
                {(k, n) for k in ("generic", "imported") for n in cases}, f"{side}: twin inventory")
        for kind in ("generic", "imported"):
            print(side, kind, len(cases), "refused", sum(table[kind, n] != "ok" for n in cases))
        twins.append(table)
    require(twins[0] == twins[1], "twin disposition or diagnostic changed")


def read_exports(folder, rows):
    expected = set()
    result = {}
    require(rows, f"{folder}: empty inventory")
    for row in rows:
        spec, model = row["spec"], row.get("model", "")
        key = spec, model
        require(key not in result, f"duplicate report {key}")
        if "error" in row:
            require(type(row["error"]) is str and row["error"], key)
            result[key] = row["error"], []
            continue
        filename = spec.replace("/", "_").removesuffix(".spock") + "__" + model + ".json"
        path = folder / filename
        require(path.is_file(), f"missing export {key} at {path}")
        require(filename not in expected, f"export name collision {filename}")
        expected.add(filename)
        ir = json.loads(path.read_bytes())
        require(model and ir["model"]["name"] == model and len(ir["actions"]) == row["actions"], key)
        marks = []
        for action in ir["actions"]:
            op = action.get("op")
            if op is None:
                continue
            require(all(type(v) is str and v for v in [action["name"], op["interface"], op["op"]])
                    and all(type(op.get(k, False)) is bool for k in ("ctor", "inlined"))
                    and type(op.get("res", 0)) is int and op.get("res", 0) >= 0, (key, action["name"], op))
            marks.append((action["name"], op))
        result[key] = None, marks
    actual = {p.name for p in folder.glob("*.json")}
    require(expected and expected == actual, f"{folder}: unexpected exports {actual ^ expected}")
    return result


def dump(root, folder, files, twin=False):
    folder.mkdir()
    binary = root / "spock/target/gate/examples/ir_dump"
    def export(cwd, paths):
        text = subprocess.check_output([binary, folder, *paths], cwd=cwd, text=True)
        return [json.loads(line) for line in text.splitlines()]

    rows = export(root, [p for p in files if not twin or p != DUAL])
    if twin:
        source = folder / DUAL
        source.parent.mkdir(parents=True)
        source.write_text((root / DUAL).read_text().replace("trait Pipeline {", "effect Pipeline {"))
        rows.extend(export(folder, [DUAL]))
    folder.with_suffix(".json").write_text(json.dumps(rows, indent=1))
    reported = {row["spec"] for row in rows}
    expected = set(files) - {LIB}
    require(reported == expected, f"unreported or extra specs {reported ^ expected}")
    return read_exports(folder, rows)


def compare(out, group, before, after, expected):
    require(before.keys() == after.keys(), f"{group}: changed identities {before.keys() ^ after.keys()}")
    with (out / (group + ".tsv")).open("w") as log:
        print("spec", "model", "base", "head", "base_marks", "head_marks", sep="\t", file=log)
        for k in sorted(before):
            (x, a), (y, b) = before[k], after[k]
            require(x == y, f"{k}: {x} -> {y}")
            require(not b if group == "plain" else a == b, f"{k}: marks {a} -> {b}")
            print(*k, x or "ok", y or "ok", len(a), len(b), sep="\t", file=log)
    for side, rows in [("base", before), ("head", after)]:
        accepted = [marks for error, marks in rows.values() if error is None]
        stats = (len(rows), len(accepted), sum(map(bool, accepted)), sum(map(len, accepted)),
                 sum(op.get("ctor", False) for marks in accepted for _, op in marks))
        print(group, side, "reports/accepted/marked/ops/ctors", stats)
        require(stats == ((14, 12, 0, 0, 0) if side == "head" and group == "plain" else expected), stats)


def discipline(root, folder, mode):
    cwd = root / "formal/Discipline"
    if mode == "effects":
        with folder.with_suffix(".lake.log").open("w") as log:
            subprocess.run(["lake", "build", "Discipline.Translate"], cwd=cwd, check=True,
                           stdout=log, stderr=subprocess.STDOUT)
    result = subprocess.check_output(["lake", "env", "lean", "--run", HERE / "Check.lean",
                                      mode, *sorted(folder.glob("*.json"))], cwd=cwd, text=True)
    stats = json.loads(result)
    print(root.name, mode, "Lean models/marks/actions/calls/reads", stats)
    require(stats == ([12, 0, 0, 0, 0] if mode == "plain" else [43, 148, 304, 446, 12]), stats)


def main(work, out):
    base, head = work / "base", work / "head"
    require(git("-C", base, "rev-parse", "HEAD") == BASE, "wrong base")
    print(BASE, "->", git("-C", head, "rev-parse", "HEAD"))
    out.mkdir()
    files, plain = sources(base, head, out)
    cases(work)
    ci = ["spock/" + p for p in re.search(r"models=\((.*?)\)", (base / "ci/discipline.sh").read_text(),
                                          re.S)[1].split()]
    ci.extend(["formal/Discipline/examples/bounded.spock", "formal/Discipline/examples/generic_log.spock", IMPORTED])
    for group, inputs, stats in [("models", files, (350, 150, 150, 483, 159)),
                                 ("plain", plain, (14, 12, 12, 49, 16)),
                                 ("effects", ci, (43, 43, 43, 148, 47))]:
        left = dump(base, out / ("base-" + group), inputs)
        right = dump(head, out / ("head-" + group), inputs, group == "effects")
        compare(out, group, left, right, stats)
        if group == "models":
            def lowered(rows):
                return {k: v for k, v in rows.items() if k[0] in
                        {IMPORTED, "formal/Discipline/examples/generic_log.spock"}}
            compare(out, "generic-imported", lowered(left), lowered(right), (4, 4, 4, 12, 4))
        if group == "effects":
            for root in [base, head]:
                discipline(root, out / (root.name + "-effects"), group)
            discipline(head, out / "head-plain", "plain")


if __name__ == "__main__":
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
