"""F0014 compatibility and action discipline. Run from spock/ via just discipline-corpus."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

CLI = Path("target/release/spock").resolve()
DUMP = Path("target/release/examples/ast_dump").resolve()
LEAN = Path("../formal/Discipline/.lake/build/bin/discipline").resolve()
LEDGER = Path("../ci/props_expected.txt")
WIRE = "bench/effects/symmetry/two_phase_sym.spock"
SYMMETRY = {(WIRE, "shared_wire_sym"), (WIRE, "shared_wire_order_sym")}
ORDER = ("symmetry over RM, but this sequence lists RM's atoms in spock's order, "
         "which renaming them changes: the reduced search would miss states")


# The two effect models above cannot safely use symmetry. The other refusals are
# unmarked Spock 0.18 examples. A new diagnostic or model needs its own review.
UNBOUND = ("model ddmin_unbounded leaves constant MAX_ATTEMPTS unbound: bind "
           "`const MAX_ATTEMPTS = ..;` for `spock check`, or run `spock prove` / "
           "`spock check --symbolic`")
LOWER = {
    **dict.fromkeys(SYMMETRY, ORDER),
    **{("examples/escrow_ghost.spock", m): "unsupported ghost fields"
       for m in ("conserved_escrow", "leaked_fee")},
    **{("examples/generic_pipeline.spock", m): "unsupported generic functions"
       for m in ("calibrated_batch", "unclipped_gain")},
    **{("examples/order_pipeline.spock", m): "unsupported struct patterns in let bindings"
       for m in ("validated_orders", "unchecked_discount")},
    ("specs/ddmin.spock", "ddmin_unbounded"): UNBOUND,
}
DECODE = {
    **{(f"examples/{f}.spock", m): "unknown Type Rational" for f, models in (
        ("fee_split_rational", ("exact_split", "rounding_dust")),
        ("fp_drift_vs_rational", ("exact_rational_sum", "f16_overflow_nan", "f32_accumulation_drift")),
        ("quorum_rational", ("half_quorum_splits", "supermajority_intersects")),
        ("token_bucket_rational", ("bounded_bucket", "uncapped_burst")),
    ) for m in models},
    **{("examples/protocol_frames.spock", m): "unknown Type String"
       for m in ("bounded_telemetry", "unchecked_drift")},
}


def require(ok: bool, reason: str) -> None:
    if not ok:
        raise ValueError(reason)


def exact(label: str, expected: list[str], actual: list[str]) -> None:
    want, got = Counter(expected), Counter(actual)
    require(want == got and all(n == 1 for n in got.values()),
            f"{label}: missing {want-got}, extra {got-want}, "
            f"duplicates {[k for k, n in got.items() if n > 1]}")


def semantic_ir(value):
    """Formatting moves byte offsets. Keep file indices and every other field."""
    if isinstance(value, list):
        return [semantic_ir(v) for v in value]
    if isinstance(value, dict):
        if set(value) == {"file", "lo", "hi"}:
            return {"file": value["file"]}
        return {k: semantic_ir(v) for k, v in value.items()}
    return value


def assess(effects: bool, marks: list[str], actions: list[str], report: dict) -> str | None:
    require(effects == bool(marks), "source declarations disagree with operation marks")
    if not marks:
        require(report.get("layout") == "no interface operations", f"unexpected layout: {report}")
        return report["layout"]
    require("layout" not in report and actions, f"no actions checked: {report}")
    verdicts = report["verdicts"]
    exact("state actions", actions, list(verdicts))
    require(report["accepted"] == report["actions"] == len(actions) and
            all(v["ok"] is True for v in verdicts.values()), f"refused action: {report}")
    require(any(v["ops"] > 0 for v in verdicts.values()), "no operation in checked actions")
    bridge = report["bridge"]
    require(bridge["verdict"] == "pass" or bridge == {"verdict": "too-big", "cap": 2000},
            f"bridge: {bridge}")
    return None


def render(spec: str, effects: list[dict], dest: Path) -> dict:
    """Exercise conversion even when the whole corpus is already opted in."""
    source = Path(spec).read_bytes()

    def fmt(data: bytes, *args: str) -> bytes:
        p = subprocess.run([CLI, "fmt", *args, "-"], input=data, capture_output=True, timeout=30)
        require(p.returncode == 0, f"fmt {args} exited {p.returncode}: {p.stderr.decode()}")
        return p.stdout

    baseline = fmt(source)
    converted = fmt(source, "--effects")
    require(converted == baseline, f"{spec}: unexpected change under --effects")
    require(fmt(converted, "--effects") == converted, f"{spec}: second formatting changed source")
    if effects:
        plain = source
        for trait in reversed(effects):
            start = trait["span"]["lo"]
            require(plain[start:start+6] == b"effect", f"{spec}: wrong keyword span")
            plain = plain[:start] + b"trait" + plain[start+6:]
        require(fmt(plain) != baseline and fmt(plain, "--effects") == baseline,
                f"{spec}: conversion did not restore the explicit effects")
    path = dest / spec
    path.parent.mkdir(exist_ok=True, parents=True)
    path.write_bytes(converted)
    return {"source": sha256(source).hexdigest(), "formatted": sha256(converted).hexdigest()}


def lower(root: Path, spec: str, model: str, ir: Path, error: str | None) -> dict | None:
    ir.unlink(missing_ok=True)
    p = subprocess.run([CLI, "check", "--model", model, "--ir-json", ir, spec],
                       cwd=root, capture_output=True, text=True, timeout=60)
    if error:
        require(p.returncode == 150 and not p.stdout and not ir.exists() and
                p.stderr.splitlines()[:1] == ["error: " + error], f"expected {error}: {p.stderr}")
        return None
    require(p.returncode == 0, f"lowering exited {p.returncode}: {p.stderr}")
    program = json.loads(ir.read_bytes())
    require(program["model"]["name"] == model, "IR belongs to another model")
    return program


def decoder_refusal(key: tuple[str, str], ir: Path, effects: bool, marks: list[str],
                    p: subprocess.CompletedProcess[str]) -> str:
    reason = DECODE.get(key)
    require(reason is not None and not effects and not marks and
            p.returncode == 1 and not p.stdout and
            p.stderr == f"uncaught exception: {ir}: {reason}\n",
            f"discipline exited {p.returncode}: {p.stderr} {p.stdout}")
    return reason


def discipline(ir: Path, row: dict) -> dict:
    p = subprocess.run([LEAN, str(ir)], capture_output=True, text=True, timeout=120)
    key = row["spec"], row["model"]
    if key in DECODE or p.returncode:
        return {"decode": decoder_refusal(key, ir, row["effects"], row["marks"], p)}
    require(not p.stderr, f"discipline: {p.stderr}")
    report = json.loads(p.stdout)
    require(report.pop("file") == str(ir) and report["model"] == row["model"], "wrong discipline result")
    return report


def state_actions(program: dict) -> list[str]:
    """Mirror Discipline.modelActions, independently of the checker output."""
    model = program["model"]
    return [a["name"] for i, a in enumerate(program["actions"])
            if i in (model["init"], model["next"]) or
            (a["params"] and program["tys"][a["locals"][0]["ty"]] == {"Def": program["state"]})]


def compare(spec: str, model: str, error: str | None, dest: Path, row: dict) -> None:
    expected = LOWER.get((spec, model))
    require(error == expected, f"unexpected baseline: {error}")
    raw, fmt = dest.parent / "raw.json", dest.parent / "fmt.json"
    before = lower(Path.cwd(), spec, model, raw, expected)
    after = lower(dest, spec, model, fmt, expected)
    if expected:
        require(row["effects"] == ((spec, model) in SYMMETRY), "changed effect on refusal")
        row.update(status="refused", reason=expected)
        return
    require(semantic_ir(before) == semantic_ir(after), "formatting changed IR beyond byte offsets")
    row["marks"] = [a["name"] for a in before["actions"] if "op" in a]
    row["ir"] = sha256(raw.read_bytes()).hexdigest()
    row["formatted_ir"] = sha256(fmt.read_bytes()).hexdigest()
    report = discipline(raw, row)
    row["discipline"] = report
    require(report == discipline(fmt, row), "formatter changed the discipline result")
    reason = report.get("decode") or assess(row["effects"], row["marks"], state_actions(before), report)
    if reason:
        row.update(status="refused", reason=reason)
    else:
        row.update(status="passed")


def inventory(files: list[str]) -> dict[str, dict]:
    raw = subprocess.check_output([DUMP, *files], timeout=120)
    entries = list(map(json.loads, raw.splitlines()))
    exact("sources", files, [g["entry"] for g in entries])
    for g in entries:
        f = g["entry"]
        require("error" not in g, f"{f}: {g.get('error')}")
        declared = [i["Model"]["name"]["text"] for i in g["files"][0]["ast"]["items"]
                    if "Model" in i]
        exact(f, declared, sorted({m.partition("[")[0] for m in g["models"]}))
        exact(f, g["models"], list(g["lowered"]))
    return {g["entry"]: g for g in entries}


def main(out: Path) -> None:
    started = time.monotonic()
    out.mkdir(parents=True, exist_ok=True)
    files = sorted(str(p) for d in ("specs", "examples", "bench/effects")
                   for p in Path(d).rglob("*.spock") if p.is_file())
    graphs = inventory(files)
    ledger = [line.split(" | ")[0] for line in LEDGER.read_text().splitlines()
              if not line.startswith("#") and " | model | " in line]
    keys = [f"{f} {m}" for f, g in graphs.items() for m in g["models"]]
    exact("reviewed core", ledger, [k for k in keys if k in ledger])
    require(len(ledger) >= 264 and len(keys) >= 349, "corpus shrank")
    counts = {name: Counter() for name in ("core", "additional core", "effects")}
    reasons, bridge = Counter(), Counter()
    sources = {}
    with tempfile.TemporaryDirectory() as tmp, (out / "models.jsonl").open("w") as log:
        dest = Path(tmp) / "spock"
        for spec, graph in graphs.items():
            items = graph["files"][0]["ast"]["items"]
            effects = [i["Trait"] for i in items if i.get("Trait", {}).get("keyword") == "effect"]
            sources[spec] = {"effects": [t["name"]["text"] for t in effects]}
            try:
                sources[spec].update(render(spec, effects, dest))
            except (ValueError, OSError, subprocess.TimeoutExpired) as e:
                sources[spec]["error"] = str(e)
                print(spec, e, flush=True)
        for spec, graph in graphs.items():
            for model in graph["models"]:
                group = ("effects" if spec.startswith("bench/") else
                         "core" if f"{spec} {model}" in ledger else "additional core")
                row = {"spec": spec, "model": model, "group": group,
                       "effects": bool(sources[spec]["effects"])}
                try:
                    if "error" in sources[spec]:
                        raise ValueError(sources[spec]["error"])
                    compare(spec, model, graph["lowered"][model], dest, row)
                except (ValueError, KeyError, OSError, subprocess.TimeoutExpired) as e:
                    row.update(status="failed", reason=str(e))
                    print(spec, model, e, flush=True)
                c = counts[group]
                c[row["status"]] += 1
                c["effects"] += row["effects"]
                if row["status"] == "refused":
                    reasons[row["reason"]] += 1
                if row["status"] == "passed":
                    bridge[row["discipline"]["bridge"]["verdict"]] += 1
                c["actions"] += row.get("discipline", {}).get("accepted", 0)
                print(json.dumps(row), file=log, flush=True)
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    manifest = {"head": head, "sources": sources,
                "sha256": {p.name: sha256(p.read_bytes()).hexdigest() for p in (CLI, DUMP, LEAN)}}
    (out / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    lines = [f"Effect discipline at `{head}`", "",
             "| Corpus | With effects | Discipline passed | Refused | Failed | Accepted actions |",
             "|---|---:|---:|---:|---:|---:|"]
    for group, c in counts.items():
        lines.append(f"| {group} | {c['effects']} | {c['passed']} | {c['refused']} | "
                     f"{c['failed']} | {c['actions']} |")
    lines.extend(["", f"{len(files)} sources, {len(keys)} models in {time.monotonic()-started:.1f}s."])
    lines.append(f"Separate bridge check for next: {bridge['pass']} passed, "
                 f"{bridge['too-big']} exceeded the state cap.")
    lines.extend(f"- {n} refused: {why}" for why, n in reasons.items())
    print("\n".join(lines))
    (out / "summary.md").write_text("\n".join(lines) + "\n")
    require(sum(counts["effects"][k] for k in ("passed", "refused", "failed")) >= 56,
            "effects inventory shrank")
    require(counts["core"]["passed"] >= 8 and counts["effects"]["passed"] >= 41,
            "lost effect checks")
    for reason, n in Counter([*LOWER.values(), *DECODE.values()]).items():
        require(reasons[reason] == n, f"missing refusal: {reason}")
    require(bridge["too-big"] <= 18, "more models exceeded the bridge cap")
    require(not any(c["failed"] for c in counts.values()), "unexplained results")
    require(all("error" not in s for s in sources.values()), "formatter failure")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
