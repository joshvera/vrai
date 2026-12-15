"""Offline controls for the experimental parent inventory replay."""
import contextlib
import io
import json
import os
import subprocess
import tempfile
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gate
import hosted
import inventory
import limits
import replay

PAIR = ("InteropVeil.ofTrans.eq_def", "InteropVeil.toTrans.eq_def")
LAST = gate.OLD[-1]


def build(names):
    rows = "".join(f"info: InteropVeil.lean:489:0: '{n}' depends on axioms: [propext]\n"
                   for n in names)
    return (rows + "Build completed successfully (1 job).\n").encode()


class Parser(unittest.TestCase):
    def test_parent_failure_distinguishes_cardinality_and_identity(self):
        self.assertEqual(set(gate.reports(build(gate.OLD), 0, "parent")), set(gate.OLD))
        for names, count in ((gate.OLD + PAIR, 65), (gate.OLD[:-1], 62),
                             (gate.OLD[:-1] + PAIR[:1], 63)):
            with self.subTest(count=count), self.assertRaises(ValueError) as error:
                gate.reports(build(names), 0, "parent")
            self.assertIn(f"expected 63, observed {count}", str(error.exception))
            self.assertEqual(error.exception.missing, set(gate.OLD) - set(names))
            self.assertEqual(error.exception.extra, set(names) - set(gate.OLD))


def snapshot(binding, names, definition=False):
    def row(name, kind):
        parts = name.split(".")
        return dict(query=parts, present=kind is not None, found=parts if kind else None,
                    kind=kind, rendered=name, internal=False)

    kinds = {name: "thmInfo" for name in names}
    if definition:
        kinds[LAST] = "defnInfo"
    members = [dict(kernel=row(n, k), lookup=row(n, k), deps=["propext"])
               for n, k in kinds.items()]
    return dict(case="parent", inputs=binding, version="4.35.0", revision=inventory.REVISION,
                literals=[row(n, kinds.get(n)) for n in gate.OLD], members=members)


def environment():
    return dict(limits.EXPECTED, GITHUB_RUN_ID="1", GITHUB_RUN_ATTEMPT="1",
                GITHUB_REF="refs/heads/codex/veil-recovery", GITHUB_REF_PROTECTED="false",
                VEIL_MODE="source-only", RECOVERY_HEAD="a"*40, GITHUB_SHA="a"*40)


class Inventory(unittest.TestCase):
    def test_replay_cannot_verify_or_relabel_a_dispatch(self):
        env = environment()
        limits.replay_dispatch(env)
        self.assertRaises(RuntimeError, limits.dispatch, env)
        for key, bad in [("GITHUB_REF", "refs/heads/main"), ("VEIL_MODE", "stock"),
                         ("GITHUB_SHA", "b"*40), ("RECOVERY_HEAD", ""),
                         ("GITHUB_REPOSITORY", "other/repo"), ("GITHUB_EVENT_NAME", "push")]:
            with self.subTest(key=key):
                self.assertRaises(RuntimeError, limits.replay_dispatch, {**env, key: bad})

    def test_freshness_identity_and_dependency_refusals(self):
        data = build(gate.OLD)
        inputs = dict(mode="source-only", argv=["lake", "--no-cache", "build"],
                      build=gate.digest(data))
        for case in ("stale", "literal", "kind", "dotted", "duplicate", "vc", "lookup",
                     "digest", "stock", "invented"):
            with self.subTest(case=case):
                doc = snapshot(gate.inventory_digest(inputs), gate.OLD)
                record = inputs.copy()
                if case == "stale":
                    doc["inputs"] = "0"*64
                if case == "literal":
                    doc["literals"].pop()
                if case == "kind":
                    doc["literals"][-1]["kind"] = "defnInfo"
                if case == "dotted":
                    for key in ("kernel", "lookup"):
                        doc["members"][-1][key].update(query=[LAST], found=[LAST])
                if case == "duplicate":
                    doc["members"].append(doc["members"][0])
                if case == "vc":
                    doc["members"][-1]["deps"] = ["solverVC"]
                if case == "lookup":
                    doc["members"][0]["lookup"]["kind"] = "defnInfo"
                if case == "digest":
                    record["build"] = "0"*64
                if case == "stock":
                    record["argv"] = ["lake", "build"]
                    doc["inputs"] = gate.inventory_digest(record)
                if case == "invented":
                    doc["literals"][-1]["present"] = False
                self.assertRaises(ValueError, inventory.compare, data, json.dumps(doc).encode(), record)

    def test_early_parse_refusals_take_precedence(self):
        for raw, reason in [(build(gate.OLD + PAIR + PAIR), "duplicate row"),
                            (build(gate.OLD + PAIR).replace(b"propext", b"solverVC"), "unexpected axioms"),
                            (build(gate.OLD + PAIR).replace(b"info: ", b"info: dep/"), "origin")]:
            with self.subTest(reason=reason):
                self.assertRaisesRegex(ValueError, reason, replay.shape, raw)

    def test_storage_refuses_reused_linked_and_oversized_snapshots(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td).resolve()
            observer = root/"observer"
            observer.mkdir()
            original = observer.lstat()
            path = observer/"observer.json"
            path.write_bytes(b"{}")
            path.chmod(0o600)
            os.link(path, root/"alias")
            self.assertRaises(ValueError, replay.snapshot, observer, original)
            observer.rename(root/"old")
            observer.mkdir()
            path.write_bytes(b"x"*1048577)
            path.chmod(0o600)
            self.assertRaises(ValueError, replay.snapshot, observer, original)
            self.assertRaises(ValueError, replay.snapshot, observer, observer.lstat())

    def test_private_outputs_are_not_summary_text(self):
        with tempfile.TemporaryDirectory() as td:
            work = Path(td)/"veil-v2-1-1"
            work.mkdir()
            hosted.save(work/"shape.json", "other")
            hosted.save(work/"observation.json", "DO_NOT_EMIT")
            out = io.StringIO()
            with patch.dict(os.environ, dict(environment(), RUNNER_TEMP=td, REPLAY_OUTCOME="failure")), \
                    contextlib.redirect_stdout(out):
                self.assertEqual(replay.explain(), 1)
            self.assertNotIn("DO_NOT_EMIT", out.getvalue())
            self.assertIn("::error::", out.getvalue())

    def test_parent_replay(self):
        for case, names, expected in [
            ("direct", gate.OLD, "exact"),
            ("pair", gate.OLD + PAIR, "pair"),
            ("absent", gate.OLD[:-1], "absent"),
            ("definition", gate.OLD[:-1], "non-theorem"),
            ("extra", gate.OLD + ("InteropVeil.extraProbe",), "extra"),
            ("other-two", gate.OLD + ("InteropVeil.a", "InteropVeil.b"), "extra"),
            ("substitute", gate.OLD[:-1] + ("InteropVeil.Nested.lentil_strong_fairness_eq",),
             "substitution"),
            ("different", gate.OLD + PAIR, "disagreement"),
            ("stock", gate.OLD, "argv"),
            ("failed-import", gate.OLD + PAIR, "import failed"),
            ("admission", gate.OLD + PAIR, "error or admission"),
        ]:
            with self.subTest(case=case), tempfile.TemporaryDirectory() as td:
                self.exercise(Path(td).resolve()/"veil-v2-1-1", case, names, expected)

    def exercise(self, work, case, names, expected):
        # Replace the unavailable release and remote subject only. Exercise real
        # capture files, Bash matrix, strict parser, classifier and explanation.
        cwd = work/"parent"/hosted.PROJECT
        cwd.mkdir(parents=True)
        tools = work/"tool/bin"
        tools.mkdir(parents=True)
        for name in ("lean", "lake"):
            (tools/name).write_bytes(name.encode())
        run = subprocess.run
        version = f"Lean (version 4.35.0, test, commit {inventory.REVISION}, Release)\n".encode()

        def external(args, **kw):
            if args[0] == "bash":
                return run(args, **kw)
            self.assertEqual(kw["cwd"], cwd)
            if args[-1] == "--version":
                return subprocess.CompletedProcess(args, 0, version)
            self.assertEqual(list(args[:2]), ["lake", "--no-cache"])
            if args[-1] == "build":
                module = cwd/".lake/build/lib/lean/InteropVeil.olean"
                module.parent.mkdir(parents=True)
                module.write_bytes(b"fixture")
                kw["stdout"].write(build(names))
                actual = ["lake", "build"] if case == "stock" else args
                return subprocess.CompletedProcess(actual, 0)
            if case == "failed-import":
                raise ValueError("import failed")
            env = kw["env"]
            directory = Path(env["VEIL_PRIVATE_DIR"])
            self.assertFalse(directory.is_relative_to(work/"parent"))
            source = Path(args[-1]).read_text()
            self.assertIn("import InteropVeil", source)
            self.assertNotIn("[ROOTS]", source)
            for n in gate.OLD:
                self.assertIn("`" + n, source)
            doc = snapshot(env["VEIL_INPUT_SHA256"], gate.OLD if case == "different" else names,
                           case == "definition")
            path = directory/"observer.json"
            hosted.save(path, doc)
            path.chmod(0o600)
            output = b"declaration uses sorry\n" if case == "admission" else b""
            return subprocess.CompletedProcess(args, 0, output)

        env = environment()
        with patch.object(hosted, "verify", return_value=gate.PINS["git"]), \
                patch.object(subprocess, "run", external):
            if case in ("failed-import", "admission"):
                self.assertRaisesRegex(ValueError, expected, replay.replay, work, env)
                self.assertEqual(replay.read_code(work/"shape.json", replay.SHAPES), "pair")
                return
            code = replay.replay(work, env)
        self.assertEqual(code, expected)
        self.assertFalse(list(work.rglob("verified.json")))
        self.assertFalse(list(work.rglob("complete.json")))
        self.assertFalse((work/"candidate").exists())
        status = replay.conclude(work, code)
        self.assertEqual(status, 0 if expected == "exact" else 1)
        out = io.StringIO()
        outcome = "failure" if status else "success"
        with patch.dict(os.environ, dict(env, RUNNER_TEMP=str(work.parent), REPLAY_OUTCOME=outcome)), \
                contextlib.redirect_stdout(out):
            self.assertEqual(replay.explain(), status)
        self.assertIn(inventory.MESSAGES[expected], out.getvalue())
        self.assertEqual("::error::" in out.getvalue(), bool(status))
        self.assertNotIn("InteropVeil", out.getvalue())
        if case == "stock":
            self.assertFalse((work/"shape.json").exists())
            self.assertFalse((work/"diagnostic/finding.json").exists())
            return
        result = json.loads((work/"diagnostic/finding.json").read_text())
        self.assertEqual(result["observation"], expected)
        self.assertEqual(result["snapshot"], gate.digest(next(work.rglob("observer.json")).read_bytes()))


if __name__ == "__main__":
    unittest.main()
