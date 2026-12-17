"""Experimental arm A. Run via this directory's justfile."""

from fractions import Fraction
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
from dataclasses import dataclass
from completion import completed, same_json

ROOT = Path(__file__).resolve().parents[2] / "spock"
sys.path.insert(0, str(ROOT / "bench/perf"))
import perf  # noqa: E402 (use the repository timer)

EFFECTS = ROOT / "bench/effects"
RING = EFFECTS / "token_ring.spock"
OK = {"kind": "ok"}
FULL = os.getenv("STEP0_PANEL", "small") == "hosted"
OUT = Path(os.environ["STEP0_TARGET"]) / "evidence" / sys.argv[1]
BIN = Path(sys.argv[2]).resolve()
ENV = {k: v for k, v in os.environ.items() if not k.startswith("SPOCK_")}


class Rejected(ValueError):
    """A semantic or coverage mismatch, distinct from an execution error."""


def require(condition: bool, detail: object) -> None:
    if not condition:
        raise Rejected(detail)


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(
    label: str, path: Path, model: str, worker: str = "1", outcome: dict = OK, code: int = 0
) -> tuple[dict, dict]:
    cmd = [
        str(BIN),
        "check",
        "--no-config",
        "--no-gpu",
        "--ignore-expect",
        "--no-cache",
        "--json",
        "--model",
        model,
    ]
    if worker != "default":
        cmd.extend(["--workers", worker])
    cmd.append(str(path))
    result = perf.run(cmd, ENV, 300)
    result.update(cmd=cmd, spec_sha256=sha(path))
    (OUT / f"{label}.json").write_text(json.dumps(result))
    require(completed(result, code), (label, result))
    r = json.loads(result["out"])
    actual = r["outcome"].copy()
    if "location" not in outcome:
        actual.pop("location", None)
    require(r["model"] == model and actual == outcome and r["unchecked"] == [], (label, r))
    for key in ("generated", "distinct", "depth"):
        require(type(r[key]) is int and r[key] > 0, (label, key, r[key]))
    if code == 0:
        levels = r["distinct_by_depth"]
        require(
            r["trace"] == []
            and levels
            and len(levels) == r["depth"]
            and levels[-1] == r["distinct"]
            and all(type(x) is int and x > y for x, y in zip(levels, [0] + levels)),
            (label, r),
        )
    return r, result


def spec(name: str, source: str) -> Path:
    path = OUT / f"{name}.spock"
    path.write_text(source)
    return path


def bits(state: dict) -> int:
    holders = state["has"]
    require(same_json([n for n, _ in holders], [0, 1, 2]) and all(type(v) is bool for _, v in holders), ("holders", holders))
    value = sum(1 << n for n, v in holders if v)
    for n, msg in state.get("net", state)["flight"]:
        require(type(n) is int and 0 <= n < 3 and msg == "Token", state)
        value |= 8 << n
    return value


def sanity() -> None:
    inline = EFFECTS / "token_ring_inline.spock"
    for name, path in [("bag", RING), ("inline", inline)]:
        r, _ = run(name, path, "bag")
        require(
            (r["distinct"], r["generated"], r["distinct_by_depth"]) == (6, 7, list(range(1, 7))),
            (name, r),
        )
    # Catch the last edge before the cycle closes, exposing all six states.
    probe = inline.read_text().replace("holders(self.has) <= H", "!((0, Msg::Token) in self.flight)", 1)
    r, _ = run(
        "probe",
        spec("probe", probe),
        "bag",
        outcome=dict(kind="invariant", name="BagRing::at_most_h"),
        code=12,
    )
    path = [bits(step["state"]) for step in r["trace"]]
    require(path == [1, 16, 2, 32, 4, 8], ("cycle", path))
    print("bag and inline exit 0 distinct 6 generated 7, inline probe exit 12", path)

    source = RING.read_text()
    drop = source.replace("self.flight | {(to, m)}", "self.flight")
    r, _ = run("drop", spec("drop", drop), "bag", outcome=dict(kind="deadlock"), code=11)
    lost = [bits(step["state"]) for step in r["trace"]]
    require(lost == [1, 0], lost)
    print("drop exit 11 deadlock", lost)
    keep = source.replace("self.has.update(n, false)", "self.has")
    r, _ = run(
        "keep",
        spec("keep", keep),
        "bag",
        outcome=dict(kind="invariant", name="State::at_most_h"),
        code=12,
    )
    kept = [bits(step["state"]) for step in r["trace"]]
    require(kept == [1, 17, 3], kept)
    print("keep exit 12 State::at_most_h", kept)

    masks = [a | b for a, b in itertools.combinations(path, 2)]
    rebuilt = {x for x in range(64) if all(x & m in {y & m for y in path} for m in masks)}
    require(rebuilt == set(path) | {0}, ("pairwise", sorted(rebuilt)))
    print("pairwise distinct", len(rebuilt), "added", rebuilt - set(path))

    h3 = source.replace("const H = 1;", "const H = 3;")
    r, _ = run("h3", spec("h3", h3), "bag")
    # Move each occupied position along the alternating holder/flight cycle.
    seen, todo = {7}, [7]
    edges = 0
    while todo:
        x = todo.pop()
        for a, b in zip(path, path[1:] + path[:1]):
            if x & a:
                edges += 1
                y = (x ^ a) | b
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
    exact = {x for x in seen if x.bit_count() == 3}
    require(
        (r["distinct"], r["generated"]) == (len(seen), 1 + edges) and (len(seen), len(exact)) == (41, 20),
        ("h3", r, len(seen), len(exact)),
    )
    print("H=3 exit 0 distinct", len(seen), "forced exactly 3", len(exact))

    tests = ROOT / "crates/spock/tests"
    golden = json.loads((tests / "golden/invariant_two_procs.json").read_text())
    expected = golden["report"]
    r, _ = run(
        "lost",
        ROOT / "specs/lost_update.spock",
        "two_procs",
        outcome=expected["outcome"],
        code=golden["exit"],
    )
    for key in ("distinct", "generated", "depth", "trace"):
        require(same_json(r[key], expected[key]), (key, r[key]))
    print("lost_update exit", golden["exit"], r["outcome"], "depth", r["depth"])

    # The invariant errors on the first successor. A later yield
    # must neither hide that error nor contribute to the generated prefix.
    fixture = (tests / "fixtures/causes.spock").read_text()
    first = "Self { ..self, n: self.n + 1 }"
    require(fixture.count(first) == 1, "expected one next yield in causes.spock")
    fixture = fixture.replace(first, "any { " + first + ", self }")
    error_path = spec("prefix", fixture)
    golden = json.loads((tests / "golden/error_undefined.json").read_text())
    expected = golden["report"]
    expected["outcome"]["location"]["file"] = str(error_path)
    r, _ = run("prefix", error_path, "undefined", outcome=expected["outcome"], code=golden["exit"])
    for key in ("distinct", "generated", "depth", "trace"):
        require(same_json(r[key], expected[key]), (key, r[key]))
    print("undefined exit", golden["exit"], "prefix generated", r["generated"])

    # Two equal yields count twice even when the state was already seen.
    loops = spec("loops", fixture.replace("any { " + first + ", self }", "any { self, self }"))
    r, _ = run("loops", loops, "undefined")
    require((r["distinct"], r["generated"]) == (1, 3), ("loops", r))
    print("duplicate loops exit 0 distinct 1 generated 3")
    commits()


def commits() -> None:
    path = ROOT / "crates/spock_engine/tests/effect_reduce/commit.spock"
    run("ok", path, "ok")
    # Both nodes buffered, only node 1 already delivered. Node 0's
    # successful continuation cannot discharge node 1's obligation.
    mixed = (
        path.read_text()
        .replace(
            "let net = Net::new();",
            "let empty = Net::new(); let one = empty.send(0); let net = one.send(1);",
        )
        .replace("n -> false", "n -> n == 1")
        .replace("next = State::next_once;", "next = State::deliver_once;")
    )
    for label, model, source in [
        ("gap", "gap", path),
        ("once", "once", path),
        ("mixed", "once", spec("mixed", mixed)),
    ]:
        message = (
            f"computing the successors of a state: State::deliver_{model} did Net.recv "
            "and then took no step: an action that has done an operation must finish "
            "(F0014's commit rule)"
        )
        r, _ = run(
            label, source, model, outcome=dict(kind="error", cause="undefined", message=message), code=150
        )
        check_prefix(label, r)
        print(label, "exit 150", r["outcome"]["message"], "generated", r["generated"])


def check_prefix(label: str, report: dict) -> None:
    # The reported error cuts the level after any earlier successful results.
    # The trace ends at the parent, even when depth includes a new child.
    def step(action, got, buf, sends):
        state = dict(got=[[0, got[0]], [1, got[1]]], clock=0, net=dict(buf=buf, sends=sends))
        return dict(action=action, args=[0] if action == "State::post" else [], state=state)

    initial = step(None, (False, False), [], 0)
    post = step("State::post", (False, False), [0], 1)
    deliver = step("State::deliver_once", (True, False), [], 1)
    repost = step("State::post", (True, False), [0], 2)
    mixed = step(None, (False, True), [0, 1], 2)
    expected = {
        "gap": (6, 6, 3, [1, 4], [initial, post]),
        "once": (42, 75, 5, [1, 4, 12, 28], [initial, post, deliver, repost]),
        "mixed": (2, 2, 2, [1], [mixed]),
    }[label]
    actual = [report[k] for k in ("distinct", "generated", "depth", "distinct_by_depth", "trace")]
    # Canonical JSON keeps booleans distinct from integers, unlike Python equality.
    require(same_json(actual, expected), (label, actual))


@dataclass(frozen=True)
class Case:
    family: str
    n: int
    path: Path
    model: str
    distinct: int
    successors: int | None
    initial: int = 1

    def width(self, workers: int) -> int:
        # pack.rs Codec::of, native store IDs and one escape bit.
        ids = 36 + workers.bit_length()
        bits = {
            "dual": 2 * self.n.bit_length() + 4,
            "phase": 3 * self.n + ids + 1 + 2 * ids,
            "bag": 2 * self.n + ids,
            "fifo": 2 * self.n + ids,
            "life": 2 * self.n**2,
        }[self.family]
        return 8 * ((1 + bits + 63) // 64)


def cases() -> list[Case]:
    panel = []
    dual = (ROOT / "bench/traits/dual_pipeline_traits.spock").read_text()
    for n in [8, 20, 50, 200, 400, 800, 1200] if FULL else [8, 20]:
        path = spec(f"dual{n}", dual.replace("STAGES = 8;", f"STAGES = {n};"))
        # Every combination of round and flags, two local moves plus sync.
        panel.append(Case("dual", n, path, "dual_8", 12 * (n + 1) ** 2, 26 * (n + 1) ** 2))
    phase = (EFFECTS / "two_phase.spock").read_text()
    for n in range(3, 10 if FULL else 5):
        rms = ", ".join(f"r{i + 1}" for i in range(n))
        path = spec(f"phase{n}", phase.replace("{r1, r2, r3}", "{" + rms + "}"))
        # Init/abort/commit have 4/6/2 local configurations per RM.
        # Init also permits abort everywhere and commit in one state.
        d = 4**n + 6**n + 2**n
        g = (n + 1) * 4**n + 1 + n * 8 * 6 ** (n - 1) + n * 2**n
        panel.append(Case("phase", n, path, "three_rms", d, g))
    if FULL:
        from math import comb

        for n in range(3, 11):
            src = RING.read_text().replace("= 10;", f"= {n};")
            counts = [comb(2 * n, k) for k in range(1, n + 1)]
            panel.append(
                Case(
                    "bag",
                    n,
                    spec(f"bag{n}", src),
                    "bag_big",
                    sum(counts),
                    sum(k * c for k, c in enumerate(counts, 1)),
                )
            )
        panel.extend(
            [
                Case("fifo", 7, RING, "fifo_big", 2446655, None),
                Case("life", 4, ROOT / "specs/game_of_life.spock", "four_by_four", 65536, 65536, 65536),
            ]
        )
    return panel


def l3_bytes() -> int | None:
    for folder in Path("/sys/devices/system/cpu/cpu0/cache").glob("index*"):
        if (folder / "level").read_text().strip() == "3":
            size = (folder / "size").read_text().strip()
            return int(size[:-1]) * {"K": 1024, "M": 1048576}[size[-1]]
    return None


# Independent of the generated workloads. The local smoke panel is a fixed subset.
REGISTERED = {
    "dual": ("dual_8", (8, 20, 50, 200, 400, 800, 1200)),
    "phase": ("three_rms", (3, 4, 5, 6, 7, 8, 9)),
    "bag": ("bag_big", (3, 4, 5, 6, 7, 8, 9, 10)),
    "fifo": ("fifo_big", (7,)),
    "life": ("four_by_four", (4,)),
}


def checked_points(points: list[tuple[Case, str]]) -> list[tuple[Case, str]]:
    sizes = {f: ns for f, (_, ns) in REGISTERED.items()} if FULL else {"dual": (8, 20), "phase": (3, 4)}
    expected = {
        (f, n, w) for f, ns in sizes.items() for n in ns for w in (("1", "default") if FULL else ("1",))
    }
    indexed = {}
    for case, worker in points:
        key = (case.family, case.n, worker)
        require(type(case.n) is int and key in expected, ("unregistered point", key))
        require(key not in indexed, ("duplicate artifact label", key))
        require(case.model == REGISTERED[case.family][0], ("wrong model", key, case.model))
        indexed[key] = (case, worker)
    require(not expected.difference(indexed), ("missing points", sorted(expected.difference(indexed))))
    return [indexed[key] for key in sorted(indexed)]


def measure() -> None:
    panel = cases()
    workers = ["1", "default"] if FULL else ["1"]
    repetitions = 7 if FULL else 2
    points = [(case, w) for case in panel for w in workers]
    points = checked_points(points)
    answers, rows = {}, {}
    for i in range(repetitions + 1):
        for case, worker in reversed(points) if i % 2 else points:
            label = f"{case.family}-{case.n}-{worker}"
            r, stats = run(f"{label}-{i}", case.path, case.model, worker)
            d, g = r["distinct"], r["generated"] - case.initial
            require(
                d == case.distinct
                and r["seen_set"] == "packed"
                and r["distinct_by_depth"][0] == case.initial
                and g > 0
                and (case.successors is None or g == case.successors),
                (label, d, g, case.distinct, case.successors, r["seen_set"]),
            )
            answer = (d, g, r["depth"], r["distinct_by_depth"])
            require(answers.setdefault(case, answer) == answer, (label, "unstable answer"))
            if i:
                rows.setdefault((case, worker), []).append((stats["wall"], stats["rss_mb"]))
    require(len(rows) == len(points), "incomplete measurements")
    cache = l3_bytes()
    lines = [
        f"Arm A, SHA-256 {sha(BIN)}, L3 bytes {cache}, exit 0 for all panel samples",
        "",
        "|family|size|workers|distinct|succ|succ/state|wall s|ns/state|ns/succ|RSS MiB|floor ×|packed B|slots|grows|slot MiB|",
        "|---|" + "---:|" * 14,
    ]
    values = {}
    floors = {
        (c.family, w): statistics.median(rss for _, rss in samples)
        for (c, w), samples in rows.items()
        if c.n == min(REGISTERED[c.family][1])
    }
    for case, w in points:
        samples = rows[case, w]
        require(len(samples) == repetitions, "missing repetitions")
        wall, rss = map(statistics.median, zip(*samples))
        d, g, _, _ = answers[case]
        slots = max(1 << 20, 1 << (2 * d - 1).bit_length())
        width = case.width(1 if w == "1" else len(os.sched_getaffinity(0)))
        floor = floors[case.family, w]
        values[case.family, case.n, w] = (slots, rss, Fraction(wall) / d, Fraction(wall) / g)
        lines.append(
            f"|{case.family}|{case.n}|{w}|{d}|{g}|{g / d:.3f}|{wall:.6f}|"
            f"{1e9 * wall / d:.2f}|{1e9 * wall / g:.2f}|{rss:.2f}|{rss / floor:.2f}|"
            f"{width}|{slots}|{slots.bit_length() - 21}|{slots >> 17}|"
        )
    lines.append("")
    decision = "local smoke only, hosted decision pending"
    if FULL:
        decision = "stop S"
        for family in ("dual", "phase"):
            sizes = REGISTERED[family][1]
            reference = max(n for n in sizes if values[family, n, "1"][0] == 1 << 20)
            _, _, state0, succ0 = values[family, reference, "1"]
            slots, rss, state, succ = values[family, max(sizes), "1"]
            lines.append(
                f"* {family} {max(sizes)}/{reference} ratios, state {float(state / state0):.4f}, "
                f"successor {float(succ / succ0):.4f}"
            )
            if rss >= 4 * floors[family, "1"] and 4 * state >= 5 * state0 and 4 * succ >= 5 * succ0:
                if not cache:
                    decision = "inconclusive, L3 unavailable"
                elif slots * 8 > cache:
                    decision = "continue to S experiment"
    lines.extend(["", decision + ". Cache attribution is provisional. No exactness win."])
    summary = "\n".join(lines) + "\n"
    if not FULL:
        print(summary)
    (OUT / "summary.md").write_text(summary)


if __name__ == "__main__":
    require(os.getenv("STEP0_PANEL", "small") in ("small", "hosted"), "unknown panel")
    if FULL:
        require(
            sys.platform == "linux" and os.getenv("STEP0_RUNNER") == "github-hosted",
            "full panel requires GitHub-hosted Linux",
        )
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "summary.md").unlink(missing_ok=True)
    (OUT / "rejection.json").unlink(missing_ok=True)
    metadata = dict(
        head=subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
        platform=platform.platform(),
        python=sys.version,
        binary_sha256=sha(BIN),
        python_sha256=sha(Path(sys.executable)),
        harness_sha256=sha(Path(__file__)),
        perf_sha256=sha(Path(perf.__file__)),
    )
    (OUT / "metadata.json").write_text(json.dumps(metadata, indent=2))
    print(metadata, flush=True)
    try:
        {"panel": measure, "sanity": sanity}[sys.argv[1]]()
    except Rejected as error:
        (OUT / "rejection.json").write_text(json.dumps(error.args[0]))
        raise
