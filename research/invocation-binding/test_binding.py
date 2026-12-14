"""Real CLI controls for the experimental #273 collector and verifier."""

import argparse
import json
import subprocess
import sys
import unittest
from dataclasses import replace
from pathlib import Path

import binding as b


@unittest.skipUnless(__name__ == "__main__", "use the experimental test recipe with pinned tools")
class BindingTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.out = scratch / "run"
        cls.receipt = scratch / "receipt"
        cls.other = scratch / "other"
        b.capture(inputs, cls.out, cls.receipt)
        b.capture(inputs, cls.other, scratch / "other-receipt")
        cls.run_id = b.decode(cls.receipt.read_bytes())["run_id"]
        cls.files = {name: (cls.out / name).read_bytes() for name in b.FILES}
        cls.request = b.decode(cls.files["request.json"])
        cls.report = b.decode(cls.files["report.json"])
        cls.evidence = b.decode(cls.files["evidence.json"])

    def reseal(self, case: str, changes: dict[str, bytes], missing: str = "") -> Path:
        """Give the substitution a valid new public manifest, including nested hashes."""
        path = scratch / case
        (path / "specs").mkdir(parents=True)
        files = {**self.files, **changes}
        if "evidence.json" not in changes:
            evidence = dict(self.evidence, request=b.sha(files["request.json"]),
                            stdout=b.sha(files["report.json"]), ir=b.sha(files["ir.json"]))
            files["evidence.json"] = b.encode(evidence)
        if missing:
            del files[missing]
        for name, data in files.items():
            (path / name).write_bytes(data)
        (path / "manifest.bin").write_bytes(b.manifest(self.run_id, files))
        return path

    def reject(self, case: str, changes: dict[str, bytes], reason: str) -> None:
        path = self.reseal(case, changes)
        with self.assertRaisesRegex(ValueError, reason):
            b.verify(inputs, path, self.receipt)

    def test_binding_only(self) -> None:
        b.verify(inputs, self.out, self.receipt)
        self.assertEqual(self.evidence["kind"], "process-observation-v1")
        self.assertNotIn("verdict", self.evidence)
        self.assertEqual(self.evidence["stdout"], b.sha(self.files["report.json"]))
        self.assertEqual(self.files["exit"], b"0\n")
        with self.assertRaises(FileExistsError):
            b.capture(inputs, self.out, scratch / "another-receipt")
        with self.assertRaisesRegex(ValueError, "fresh separate receipt"):
            b.capture(inputs, scratch / "unused", self.receipt)

    def test_independent_graph_and_request(self) -> None:
        module = b.HERE.parents[1] / "formal/Pipeline/Pipeline/Surface/GenG/LostUpdate.lean"
        embedded = json.loads(module.read_text().split("def lostUpdate : String :=")[1].splitlines()[1])
        graph = b.decode(self.files["graph.json"])
        self.assertEqual(b.encode({**graph, "root": ""}), b.encode(b.decode(embedded.encode())))
        self.assertEqual(graph["root"], self.request["root"])
        file, = graph["files"]
        claim, = self.request["claims"]
        self.assertEqual(file["module"], claim["module"])
        model = file["ast"]["items"][-1]["Model"]
        self.assertEqual(model["name"]["text"], self.request["model"])
        span = model["entries"][0]["Atoms"]["span"]
        source = self.files[b.ENTRY]
        self.assertEqual(b.sha(source[span["lo"]:span["hi"]]), self.request["bindings_sha256"])
        ir = b.decode(self.files["ir.json"])
        # Independent tools/spock/ir_dump.rs output from the translation inventory.
        self.assertEqual(b.sha(b.encode(ir)),
                         "221f8c23be297c9067c5d844bf74791d480c94a9320ce9943271f4e3454ae5de")
        self.assertEqual(ir["model"]["name"], self.request["model"])
        self.assertEqual([model["span"]["lo"], model["span"]["hi"]], self.request["declaration_span"])
        self.assertEqual(ir["types"][0]["kind"]["Atoms"], self.request["bindings"]["Proc"])
        index, = ir["model"]["invariants"]
        fn = ir["fns"][index]
        self.assertEqual(fn["name"], claim["name"])
        lo, hi = claim["body_span"]
        self.assertEqual(fn["body"]["span"], dict(file=0, lo=lo, hi=hi))
        self.assertEqual(source[lo:hi].decode(), claim["body"])

    def test_resealed_request(self) -> None:
        r = self.request
        claim, = r["claims"]
        cases = {
            "model": dict(model="two_procs"),
            "binding": dict(bindings={"Proc": ["a", "b"]}),
            "edge": dict(imports=[[b.ENTRY, "other.spock"]]),
            "claim": dict(claims=[dict(claim, name="Other::no_lost_update")]),
            "body": dict(claims=[dict(claim, body="true")]),
            "extra": dict(claims=[claim, claim]),
            "dropped": dict(claims=[]),
            "fair": dict(fairness=["State::next"]),
            "backend": dict(settings=dict(r["settings"], backend="JIT")),
            "reduced": dict(settings=dict(r["settings"], por=True)),
            "boolean": dict(settings=dict(r["settings"], workers=True)),
            "unknown": dict(settings=dict(r["settings"], pack="unknown")),
            "override": dict(environment=dict(r["environment"], SPOCK_FLAT="1")),
            "mode": dict(check=[*r["check"], "--symbolic"]),
        }
        for name, delta in cases.items():
            with self.subTest(name=name):
                altered = b.encode({**r, **delta})
                self.reject(name, {"request.json": altered}, "unexpected request.json")
                # Even as independently supplied input this mode must be refused.
                candidate = replace(inputs, request=scratch / name / "request.json")
                with self.assertRaisesRegex(ValueError, "unsupported request"):
                    b.capture(candidate, scratch / (name + "-out"), scratch / (name + "-receipt"))

    def test_resealed_artifacts_and_actual_executables(self) -> None:
        altered = self.files[b.ENTRY].replace(b"== Done", b"!= Done")
        self.reject("guard", {b.ENTRY: altered}, "unexpected specs/")
        self.reject("graph", {"graph.json": self.files["graph.json"] + b" "}, "graph drift")
        self.reject("ir", {"ir.json": self.files["ir.json"] + b" "}, "ir drift")
        build = b.decode(self.files["build.json"])
        for key in ("executable_sha256", "release_sha256", "ast_sha256", "revision"):
            with self.subTest(key=key):
                updated = b.encode({**build, key: "0" * len(build[key])})
                self.reject(key, {"build.json": updated}, "unexpected build.json")
                with self.assertRaises(ValueError):
                    b.verify(replace(inputs, build=scratch / key / "build.json"), self.out, self.receipt)
        for candidate in (replace(inputs, spock=inputs.ast), replace(inputs, ast=inputs.spock)):
            with self.assertRaisesRegex(ValueError, "digest"):
                b.verify(candidate, self.out, self.receipt)

    def test_external_receipt_and_pins(self) -> None:
        candidate = replace(inputs, build=self.out / "build.json")
        with self.assertRaisesRegex(ValueError, "independent expectations"):
            b.verify(candidate, self.out, self.receipt)
        with self.assertRaisesRegex(ValueError, "missing or indirect"):
            b.verify(inputs, self.out, scratch / "never-issued")
        with self.assertRaisesRegex(ValueError, "fresh separate receipt"):
            b.capture(inputs, scratch / "nested", scratch / "nested/receipt")
        # Swap both the executable and its recorded hashes. The caller's
        # independently supplied pin must still win.
        pins = b.decode(self.files["build.json"])
        digest = pins["ast_sha256"]
        swapped = b.encode(dict(pins, executable_sha256=digest, release_sha256=digest))
        path = self.reseal("swapped", {"build.json": swapped})
        with self.assertRaisesRegex(ValueError, "executable digest"):
            b.verify(replace(inputs, spock=inputs.ast), path, self.receipt)

    def test_experimental_cli(self) -> None:
        args = ["verify", inputs.request, inputs.build, inputs.spock, inputs.ast,
                self.out, self.receipt]
        command = [sys.executable, "-B", b.HERE / "binding.py"]
        disabled = subprocess.run([*command, *args], capture_output=True)
        self.assertEqual(disabled.returncode, 2)
        self.assertIn(b"--experimental", disabled.stderr)
        self.assertFalse(disabled.stdout)
        enabled = subprocess.run([*command, "--experimental", *args], capture_output=True)
        self.assertEqual(enabled.returncode, 0, enabled.stderr)
        self.assertEqual(enabled.stdout, b"bound only (no verdict)\n")

    def test_freshness_and_mixing(self) -> None:
        other = (self.other / "evidence.json").read_bytes()
        self.assertNotEqual(self.run_id, b.decode(other)["run_id"])
        with self.assertRaisesRegex(ValueError, "mixed evidence"):
            b.verify(inputs, self.other, self.receipt)
        self.reject("mixed", {"evidence.json": other}, "mixed evidence")
        # An otherwise valid, fully rehashed observation with this run ID must
        # still fail against the privately retained commitment to the raw bytes.
        prior = (self.other / "report.json").read_bytes()
        if prior == self.files["report.json"]:
            prior += b" "
        self.reject("stale", {"report.json": prior}, "collector receipt mismatch")

    def test_resealed_results(self) -> None:
        cases = {
            "duplicate": self.files["report.json"] * 2,
            "duplicate-key": b'{"version":1,' + self.files["report.json"][1:],
            "empty": b"",
            "no-result": b"{}",
            "no-outcome": b.encode({k: v for k, v in self.report.items() if k != "outcome"}),
            "incomplete": b.encode(dict(self.report, unchecked=["State::no_lost_update"])),
            "partial": b.encode(dict(self.report, depth=2, distinct_by_depth=[1, 2])),
            "untrusted-grade": b.encode(dict(self.report, outcome={"kind": "error"})),
            "wrong-schema": b.encode(dict(self.report, version=True)),
            "unexpected": b.encode(dict(self.report, cancelled=True)),
            "nonfinite": b'{"seconds":1e999}',
        }
        for name, raw in cases.items():
            with self.subTest(name=name):
                self.reject(name, {"report.json": raw},
                            "result|duplicate|Extra data|Expecting value|elapsed time")
        self.reject("conflict", {"exit": b"1\n"}, "exit or diagnostics")
        self.reject("cancelled", {"exit": b"-9\n"}, "exit or diagnostics")
        self.reject("diagnostic", {"stderr": b"incomplete"}, "exit or diagnostics")

    def test_inventory_and_seal(self) -> None:
        for missing in ("evidence.json", "report.json", "ir.json", "exit", b.ENTRY):
            path = self.reseal("missing-" + Path(missing).name, {}, missing)
            with self.assertRaisesRegex(ValueError, "inventory|source closure"):
                b.verify(inputs, path, self.receipt)
        self.reject("extra-report", {"other.json": self.files["report.json"]}, "inventory")
        self.reject("extra-source", {"specs/extra.spock": b""}, "source closure")
        path = self.reseal("truncated", {})
        manifest = path / "manifest.bin"
        manifest.write_bytes(manifest.read_bytes()[:-1])
        with self.assertRaisesRegex(ValueError, "manifest mismatch"):
            b.verify(inputs, path, self.receipt)

    def test_real_cross_model_and_budget(self) -> None:
        work = scratch / "controls"
        (work / "specs").mkdir(parents=True)
        (work / b.ENTRY).write_bytes(self.files[b.ENTRY])

        def run(name: str, args: list[str], code: int) -> bytes:
            result = subprocess.run([inputs.spock.absolute(), *args], cwd=work, capture_output=True,
                                    env=self.request["environment"], timeout=10)
            (work / (name + ".stdout")).write_bytes(result.stdout)
            (work / (name + ".exit")).write_text(str(result.returncode))
            self.assertEqual(result.returncode, code, result.stderr)
            self.assertEqual(result.stderr, b"")
            return result.stdout

        def two(args: list[str]) -> list[str]:
            return ["two_procs" if arg == "one_proc" else arg for arg in args]

        run("export", two(self.request["export"]), 0)
        ir = (work / "ir.json").read_bytes()
        self.assertEqual(b.decode(ir)["model"]["name"], "two_procs")
        self.reject("cross-ir", {"ir.json": ir}, "ir drift")
        raw = run("two_procs", two(self.request["check"]), 1)
        self.assertEqual(b.decode(raw)["outcome"], dict(kind="invariant", name="State::no_lost_update"))
        self.reject("cross-report", {"report.json": raw}, "unsupported or incomplete")
        budget = run("budget", [*self.request["check"], "--max-distinct", "1"], 150)
        self.assertEqual(b.decode(budget)["outcome"]["cause"], "budget")
        self.reject("budget", {"report.json": budget, "exit": b"150\n"}, "exit or diagnostics")
        self.reject("budget-zero", {"report.json": budget}, "unsupported or incomplete")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--experimental", action="store_true", required=True)
    for argument in ("build", "spock", "ast", "scratch"):
        parser.add_argument(argument, type=Path)
    args = parser.parse_args()
    inputs = b.Inputs(b.HERE / "request.json", args.build, args.spock, args.ast)
    scratch = args.scratch
    scratch.mkdir(mode=0o700)
    unittest.main(argv=["test_binding"], verbosity=2)
