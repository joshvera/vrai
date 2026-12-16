"""Offline controls for the experimental rule mutation job."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import rule_mutation as rules
import rule_sites as sites


class RuleMutation(unittest.TestCase):
    def test_all_direct_mappings_and_reversed_operands(self):
        rows = rules.inventory(rules.ROOT)
        for suite in ("walk", "packed", "ir"):
            with self.subTest(suite=suite):
                self.assertEqual({m.op for m in rows if m.suite == suite}, {"add-sub", "lt-le"})
        self.assertTrue(any(m.before.split() == ["Tm.lt", "b", "a"] and m.after == "Tm.le b a"
                            for m in rows))

    def test_extra_production_is_enumerated(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            path = root / sites.TR / "Expr.lean"
            path.parent.mkdir(parents=True)
            (root / sites.PIPELINE / "Main.lean").write_text("import Pipeline.Surface.Tr.Expr\n")
            path.write_text("def first a b := Tm.add a b\n")
            ids = {m.id for m in rules.inventory(root)}
            self.assertEqual(len(ids), 1)
            path.write_text(path.read_text() + "private def extra a b := Tm.add a b\n")
            new_ids = {m.id for m in rules.inventory(root)}
            self.assertTrue(ids < new_ids)
            self.assertEqual(len(new_ids), 2)

    def test_packed_build_confined_and_classified(self):
        with tempfile.TemporaryDirectory() as d:
            base = Path(d).resolve()
            scratch = base / "scratch"
            spock = scratch / "spock"
            tests = spock / "crates/spock_gpu/tests"
            tests.mkdir(parents=True)
            (tests / "parity.rs").write_text((rules.ROOT / tests.relative_to(scratch) / "parity.rs").read_text())
            m = next(m for m in rules.inventory(rules.ROOT) if m.suite == "packed")
            file = scratch / m.path
            file.parent.mkdir()
            source = (rules.ROOT / m.path).read_text()
            file.write_text(source)
            # Exercise the real packed build path up to the external compiler.
            cargo = base / "cargo"
            cargo.write_text(f"#!{sys.executable}\nimport json, os, sys\n"
                             "with open('seen', 'w') as f: json.dump([sys.argv, dict(os.environ)], f)\n"
                             "sys.exit(17)\n")
            cargo.chmod(0o700)
            poison = {k: str(base / "outside") for k in
                      ("CARGO_TARGET_DIR", "CARGO_BUILD_TARGET_DIR", "CARGO_BUILD_BUILD_DIR",
                       "CARGO_BUILD_DIR", "RUSTC_WRAPPER", "LAKE_BUILD_DIR", "LEAN_PATH")}
            with patch.dict(os.environ, PATH=str(base), **poison):
                compare = rules.packed(scratch, {})
                status, detail = rules.trial(scratch, m, lambda: compare(scratch))
            args, env = json.loads((spock / "seen").read_text())
            self.assertEqual(file.read_text(), source)
            with self.subTest("destination"):
                self.assertEqual(env["CARGO_TARGET_DIR"], str(spock / "target"))
                self.assertEqual(args[args.index("--target-dir")+1], str(spock / "target"))
                self.assertFalse(any(env.get(k) == v for k, v in poison.items()))
            with self.subTest("status"):
                self.assertEqual(status, "build-error", detail)
                self.assertIn("17", detail)

    def test_cargo_rejects_redirected_target_before_launch(self):
        with tempfile.TemporaryDirectory() as d:
            scratch = Path(d) / "scratch"
            scratch.mkdir()
            (scratch / "target").symlink_to(Path(d))
            with patch.dict(os.environ, PATH=""), self.assertRaisesRegex(ValueError, "output link"):
                rules.build(scratch, ["cargo", "build"])

    def test_checkout_rejects_escaping_lake_links(self):
        with tempfile.TemporaryDirectory() as d:
            base = Path(d)
            src = base / "source"
            subprocess.run(["git", "init", "-q", src], check=True)
            subprocess.run(["git", "-c", "user.name=Fixture", "-c", "user.email=a@example.org",
                            "commit", "-qm", "fixture", "--allow-empty"], cwd=src, check=True)
            cache = src / "formal/Pipeline/.lake"
            cache.mkdir(parents=True)
            link = cache / "build"
            for i, target in enumerate([src, "../../../../../../source"]):
                work = base / str(i)
                work.mkdir()
                link.symlink_to(target)
                with self.subTest(target=target), patch.object(rules, "ROOT", src):
                    with self.assertRaisesRegex(ValueError, "link"):
                        rules.checkout(work, "HEAD")
                link.unlink()

    def test_real_rules_and_unique_ids(self):
        rows = rules.inventory(rules.ROOT)
        self.assertEqual(rows, rules.inventory(rules.ROOT))
        self.assertEqual(len(rows), len({m.id for m in rows}))
        self.assertEqual({m.suite for m in rows}, set(rules.SUITES))
        self.assertTrue({"lt-le", "add-sub", "negate", "plus-one", "minus-one",
                         "swap-branches", "drop-conjunct"} <= {m.op for m in rows})
        for m in rows:
            src = (rules.ROOT / m.path).read_text()
            self.assertNotEqual(m.before, m.after)
            self.assertEqual(m.line, src.count("\n", 0, m.offset) + 1)
            self.assertEqual(m.apply(src), src[:m.offset] + m.after + src[m.offset+len(m.before):])
        jobs = rules.plan(rows)
        self.assertEqual(jobs, rules.plan(rows[::-1]))
        self.assertCountEqual(rows, [m for group in jobs.values() for m in group])
        for group in jobs.values():
            self.assertLessEqual(len(group), 5)
            self.assertEqual(len({m.suite for m in group}), 1)

    def test_ignore_prose_preserve_id_fail_on_drift(self):
        path = Path("Expr.lean")
        src = "def sum a b := Tm.add a b"
        [original] = sites.scan(path, src, [])
        changed = ('/- /- Tm.add x y -/ foo -/\ndef other := "Tm.add a b"\n'
                   'def sum a b := Tm.add -- Tm.add x y\n  a b')
        [m] = sites.scan(path, changed, [])
        self.assertEqual(original.id, m.id)
        self.assertEqual(m.after, "Tm.sub a b")
        with self.assertRaises(ValueError):
            original.apply(changed)

    def test_nested_terms_and_repeated_operands_have_independent_spans(self):
        src = "def f := Tm.ite (Tm.lt b a) (Tm.add x y) (Tm.not z)"
        rows = sites.scan(Path("Expr.lean"), src, [])
        self.assertEqual([m.op for m in rows], ["swap-branches", "lt-le", "add-sub", "negate"])
        self.assertEqual(rows[0].apply(src), "def f := Tm.ite (Tm.lt b a) (Tm.not z) (Tm.add x y)")
        src = "def f := (Tm.add a b, Tm.add a b)"
        a, b = sites.scan(Path("Expr.lean"), src, [])
        self.assertNotEqual(a.id, b.id)
        self.assertEqual(b.apply(src), "def f := (Tm.add a b, Tm.sub a b)")
        skipped = []
        self.assertFalse(sites.scan(Path("Expr.lean"), "def req := Tm.and", skipped))
        self.assertIn("partial", skipped[0]["reason"])

    def test_rust_match_arms_ignore_literals_comments_and_patterns(self):
        path = Path("spock_engine/src/compile.rs")
        src = ('fn lower(op: BinOp) { let _ = r#"BinOp::Lt => Op2::Lt,"#; '
               '/* /* BinOp::Lt => Op2::Lt, */ */ match op { '
               'BinOp::Lt => Op2::Lt, BinOp::Add => other(), } }')
        skips = []
        [m] = sites.scan(path, src, skips)
        self.assertEqual(m.apply(src), src.replace("=> Op2::Lt, BinOp", "=> Op2::Le, BinOp"))
        self.assertIn("mapping", skips[-1]["reason"])
        extra = src.replace("other()", "{ /* emit */ Op2::Add }")
        self.assertEqual([r.op for r in sites.scan(path, extra, [])], ["lt-le", "add-sub"])

    def test_packed_compilation_requires_unique_scratch_artifact(self):
        with tempfile.TemporaryDirectory() as d:
            spock = Path(d)
            artifact = spock / "target/gate/deps/rule_cpu-abc"
            artifact.parent.mkdir(parents=True)
            artifact.touch()
            row = json.dumps(dict(reason="compiler-artifact", target=dict(name="rule_cpu"),
                                  executable=str(artifact))) + "\n"
            self.assertEqual(rules.packed_binary(row, spock), artifact.resolve())
            for log in ["", row+row, row.replace(str(artifact), str(spock))]:
                with self.assertRaises(ValueError):
                    rules.packed_binary(log, spock)

    def test_executable_does_not_precompile_proof_library(self):
        # Lake otherwise runs native_decide proofs on the mutant before diff.
        import tomllib
        with tempfile.TemporaryDirectory() as d:
            package = Path(d)
            config = package / "lakefile.toml"
            original = (rules.ROOT / rules.PIPELINE / config.name).read_text()
            config.write_text(original)
            rules.executable_only(package)
            before = tomllib.loads(original)
            before["lean_lib"][0]["precompileModules"] = False
            self.assertEqual(tomllib.loads(config.read_text()), before)
            with self.assertRaises(ValueError):
                rules.executable_only(package)

    def test_only_evidenced_diff_counts(self):
        good = dict(agree=3, mismatched=0, mismatches=[], states=1, sampled=0,
                    truncated=False, inconclusive=0, skipped=[])
        self.assertIsNone(rules.pointwise(good, 0))
        bad = dict(good, mismatched=1, mismatches=["state 1"])
        self.assertEqual(rules.pointwise(bad, 1), "state 1")
        for report, rc in [(dict(bad, mismatches=[""]), 1), (dict(good, agree=True), 0),
                           (dict(good, states=-1), 0), (good, 1), (bad, 0), ({"rejected": "bad"}, 2),
                           (dict(bad, mismatches=[]), 1), (dict(good, agree=0), 0),
                           (dict(good, inconclusive=1), 0), ({}, 0)]:
            with self.assertRaises(ValueError):
                rules.pointwise(report, rc)

    def test_only_minus_one_can_witness_the_nat_boundary(self):
        self.assertIn(rules.NEGATIVE_NAT, {m.id for m in rules.inventory(rules.ROOT)})
        clean = "Nat(-2) = false\nNat(-1) = false\nNat(0) = true\n"
        changed = clean.replace("(-1) = false", "(-1) = true")
        self.assertIsNone(rules.nat_witness(clean))
        self.assertIn("-1", rules.nat_witness(changed))
        for bad in ["", changed * 2, changed.splitlines()[1], changed.replace("true", "false"),
                    changed.replace("false", "true"), changed + "unexpected\n"]:
            with self.subTest(output=bad), self.assertRaises(ValueError):
                rules.nat_witness(bad)

    def test_survivor_ledger_is_exact(self):
        ids = {"expr.add-sub", "walk.add-sub"}
        text = "expr.add-sub missing boundary in the corpus\n"
        expected = rules.ledger(text, ids)
        for bad in [text+text, "expr.add-sub", "absent reason", "expr.add-sub # comment"]:
            with self.assertRaises(ValueError):
                rules.ledger(bad, ids)
        self.assertTrue(rules.passes("expr.add-sub", "survived", expected))
        self.assertTrue(rules.passes("walk.add-sub", "killed", expected))
        self.assertFalse(rules.passes("expr.add-sub", "killed", expected))
        self.assertFalse(rules.passes("walk.add-sub", "survived", expected))
        for status in ["timeout", "error", "build-error"]:
            for name in ids:
                self.assertFalse(rules.passes(name, status, expected))

    def test_restore_after_comparison_errors_or_timeout(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)
            m = rules.inventory(rules.ROOT)[0]
            file = path / m.path
            file.parent.mkdir(parents=True)
            original = (rules.ROOT / m.path).read_text()
            file.write_text(original)
            def attempt():
                self.assertEqual(file.read_text(), m.apply(original))
                subprocess.run([sys.executable, "-c", "raise SystemExit(1)"], check=True)
            status, _ = rules.trial(path, m, attempt)
            self.assertEqual(status, "error")
            self.assertEqual(file.read_text(), original)
            for evidence, want in [("state mismatch", "killed"), (None, "survived")]:
                self.assertEqual(rules.trial(path, m, lambda: evidence)[0], want)
                self.assertEqual(file.read_text(), original)
            def hang():
                rules.command(path, [sys.executable, "-c", "import time;time.sleep(60)"], 0.1)
            self.assertEqual(rules.trial(path, m, hang)[0], "timeout")
            self.assertEqual(file.read_text(), original)

    def test_packed_replay_is_bound_to_each_fixture(self):
        labels = ["inline/lost_update_viol", "inline/int_auto_widen_300", "inline/deadlock",
                  "inline/bitset64_step_prop", "inline/slab_84bit"]
        def marker(label, flag):
            return f"rule-replay {label} {flag}\n"
        flags = [True, False, True, True, False]
        output = "".join(marker(label, str(flag).lower()) for label, flag in zip(labels, flags))
        self.assertEqual(rules.replay_flags(output, None), dict(zip(labels, flags)))
        changed = output.replace("widen_300 false", "widen_300 true")
        self.assertTrue(rules.replay_flags(changed, None)[labels[1]])
        prefix = output.splitlines(keepends=True)[0]
        self.assertEqual(rules.replay_flags(prefix, "inline/lost_update_viol: counts mismatch"),
                         {labels[0]: True})
        for malformed in ["", prefix, output + prefix, output.replace("false", "0"),
                          output.replace(labels[1], labels[2]), output.replace("inline/", "")]:
            with self.assertRaises(ValueError):
                rules.replay_flags(malformed, None)
        with self.assertRaises(ValueError):
            rules.replay_flags(prefix, "inline/int_auto_widen_300: counts mismatch")

    def test_packed_assertion_ends_replay_at_failing_fixture(self):
        flags = {"inline/lost_update_viol": True, "inline/int_auto_widen_300": False,
                 "inline/deadlock": True, "inline/bitset64_step_prop": False,
                 "inline/slab_84bit": False}
        for last, kind, count in [("inline/slab_84bit", "counts", 5), ("inline/int_auto_widen_300", "outcome", 2)]:
            with self.subTest(last=last):
                expected = dict(list(flags.items())[:count])
                raw = "".join(f"rule-replay {k} {str(v).lower()}\n" for k, v in expected.items())
                raw += ("test parity_inline_violations_and_features ... FAILED\n"
                        f"assertion `left == right` failed: {last}: {kind} mismatch (CPU vs PackedCpu)\n"
                        "test result: FAILED. 0 passed; 1 failed; 0 ignored;")
                witness = rules.parity(raw, 101)
                self.assertEqual(rules.replay_flags(raw, witness), expected)
                with self.assertRaises(ValueError):
                    rules.replay_flags(raw.replace(f"rule-replay {last}", "missing"), witness)

    def test_packed_parity_requires_named_comparison(self):
        name = "parity_inline_violations_and_features"
        ok = f"test {name} ... ok\ntest result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 8 filtered out"
        self.assertIsNone(rules.parity(ok, 0))
        failed = f"test {name} ... FAILED\nassertion `left == right` failed: inline/int_auto_widen_300: counts mismatch (CPU vs PackedCpu)\ntest result: FAILED. 0 passed; 1 failed; 0 ignored;"
        self.assertIn("counts mismatch", rules.parity(failed, 101))
        for text, code in [(ok+"\n"+failed, 0), (ok.replace("1 passed", "0 passed"), 0), (ok, 101),
                           (failed.replace("counts mismatch", "compiler panic"), 101)]:
            with self.assertRaises(ValueError):
                rules.parity(text, code)


if __name__ == "__main__":
    unittest.main()
