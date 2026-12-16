"""Offline checks for fail-closed resource and publication boundaries."""
from contextlib import nullcontext
import io
import json
import os
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gate
import hosted
import limits
import report


class Limits(unittest.TestCase):
    def test_dispatch(self):
        env = dict(limits.EXPECTED, GITHUB_RUN_ID="1", GITHUB_RUN_ATTEMPT="1")
        self.assertEqual(limits.dispatch(dict(env, EXTRA="discard")), env)
        for key in env:
            with self.subTest(key=key):
                self.assertRaises(RuntimeError, limits.dispatch, {**env, key: "wrong"})

    def test_membership_and_resources(self):
        proc, root = Path("process"), Path("hierarchy")
        group = root/"system.slice/veil-v2-1-1.service"
        status = "NoNewPrivs: 1\nCapEff: 0\nCapAmb: 0\nCapBnd: 0\nCapPrm: 0\n"
        data = {proc/"status": status, proc/"cgroup": "0::/system.slice/veil-v2-1-1.service\n",
                group/"cgroup.type": "domain\n", group/"cgroup.procs": "17\n",
                group/"memory.max": "12884901888\n", group/"memory.swap.max": "0\n"}

        def inspect():
            limits.inspect_group(proc, root, 17, group.name)

        with patch.object(Path, "read_text", lambda p: data[p]), \
             patch.object(Path, "resolve", lambda p, strict: p), \
             patch.object(Path, "is_file", return_value=True):
            inspect()
            with patch.dict(data, {group/"memory.max": "5368709120\n"}):
                self.assertRaises(RuntimeError, inspect)
                limits.inspect_group(proc, root, 17, group.name, limits.REPLAY_BYTES)
            self.assertRaises(RuntimeError, limits.inspect_group, proc, root, 17, group.name,
                              limits.REPLAY_BYTES)
            for path, bad in [
                (proc/"status", status.replace("CapEff: 0", "CapEff: 1")),
                (proc/"status", status.replace("Privs: 1", "Privs: 0")),
                (proc/"cgroup", "0::/system.slice/veil-v2-1-2.service\n"),
                (proc/"cgroup", "0::/\n"), (proc/"cgroup", "1:memory:/other\n"),
                (group/"cgroup.procs", "117\n"), (group/"cgroup.type", "threaded\n"),
                (group/"memory.max", "max\n"), (group/"memory.max", "12884901889\n"),
                (group/"memory.swap.max", "1\n"), (group/"memory.swap.max", "max\n")
            ]:
                with self.subTest(path=path, bad=bad), patch.dict(data, {path: bad}):
                    self.assertRaises(RuntimeError, inspect)
            with patch.object(Path, "is_file", return_value=False):
                self.assertRaises(RuntimeError, inspect)


class LakeMode(unittest.TestCase):
    def test_only_explicit_source_mode_inserts_global_flag(self):
        stock = {
            "parent": ("lake", "build"),
            "candidate": ("lake", "build"),
            "parent-lake-lean": ("lake", "env", "lean", "--version"),
            "candidate-lake-lean": ("lake", "env", "lean", "--version"),
            "prerequisites": ("lake", "build", "+Composed.System", "+Composed.VeilSafety"),
            "exact": ("lake", "env", "lean", "-j1", "-M", "1536", "-DElab.async=false", str(gate.AUDITOR)),
        }
        self.assertEqual(hosted.lake_commands("stock"), stock)
        self.assertEqual(hosted.lake_commands("source-only"),
                         {k: ("lake", "--no-cache", *v[1:]) for k, v in stock.items()})
        for bad in (None, "", "Stock", "source-only ", "--try-cache", "stock\nsource-only"):
            self.assertRaises(ValueError, hosted.lake_commands, bad)

    def test_early_failure_only_reports_allowed_modes(self):
        for mode in ("stock", "source-only", "DO_NOT_EMIT", ""):
            out = io.StringIO()
            env = dict(RUNNER_TEMP="work", GITHUB_RUN_ID="1", GITHUB_RUN_ATTEMPT="1",
                       OUTCOME="failure", VEIL_MODE=mode)
            with patch.dict(os.environ, env), patch.object(Path, "open", return_value=nullcontext(out)), \
                 patch.object(Path, "resolve", lambda p, strict: p), patch.object(Path, "exists", return_value=False), \
                 patch.object(Path, "is_file", return_value=False), self.assertRaises(SystemExit) as caught:
                report.main()
            self.assertEqual(caught.exception.code, 1)
            data = json.loads(out.getvalue())
            if mode in ("stock", "source-only"):
                self.assertEqual((data["mode"], data["status"], data["rows"]), (mode, "failed", {}))
            else:
                self.assertEqual(data, {"mode": "invalid", "status": "invalid evidence"})


class Evidence(unittest.TestCase):
    def test_failure_does_not_publish_free_text(self):
        files = {"parent-preflight.json": {
            "mode": "stock", "subject": gate.PARENT, "stage": "parent",
            "manifest": gate.LOCK, "git": gate.PINS["git"],
            "source": gate.SOURCE[gate.PARENT], "audit": gate.AUDIT, "compiler": "d"*40,
            "root": "DO_NOT_EMIT"},
            "prerequisites.json": {"exit": 41, "sha256": "e"*64,
                                   "command": list(hosted.lake_commands("stock")["prerequisites"])}}

        def read(path):
            return files[path.name], "a"*64

        with patch.object(report, "record", read), patch.object(Path, "exists", lambda p: p.name in files):
            data = report.summary(Path("empty"), False, "stock")
            self.assertEqual(data["status"], "failed")
            self.assertEqual(data["commands"]["prerequisites"]["exit"], 41)
            self.assertEqual(data["preflight"]["parent"]["tree"], gate.PARENT)
            self.assertNotIn("DO_NOT_EMIT", json.dumps(data))
            self.assertRaises(ValueError, report.summary, Path("empty"), True, "stock")
            # Even a failed attempt cannot be relabelled. Both the preflight
            # and the command that actually exited must match the selection.
            self.assertRaises(ValueError, report.summary, Path("empty"), False, "source-only")
            with patch.dict(files["parent-preflight.json"], mode="source-only"):
                self.assertRaises(ValueError, report.summary, Path("empty"), False, "source-only")
                argv = list(hosted.lake_commands("source-only")["prerequisites"])
                with patch.dict(files["prerequisites.json"], command=argv):
                    changed = report.summary(Path("empty"), False, "source-only")
                    self.assertEqual(changed, dict(data, mode="source-only"))
            files["prerequisites.json"]["sha256"] = "DO_NOT_EMIT"
            self.assertRaises(ValueError, report.summary, Path("empty"), False, "stock")

    def test_diagnostic_categories_preserve_refusals(self):
        for line, category in (
            ("Built Example.SorryExample", "embedded"),
            ("xSorry\nSorryName", "embedded"),
            ("sorry\nadmitted proof", "admission"),
            ("FAIL Controls\nfailed", "fail-status"),
            ("error(foo): bad\nFatal: bad", "other"),
            ("error(SorryName): bad", "mixed"),
            ("error(\nSorryName\n): bad", "mixed"),
            ("SorryName\nerror: bad", "mixed"),
            ("error: bad\nSorryName", "mixed"),
            ("FAIL Controls\nsorry", "mixed"),
            ("sorry SorryName", "mixed"),
        ):
            with self.subTest(line=line):
                raw = (line + "\n").encode()
                with self.assertRaisesRegex(ValueError, "^error or admission in log$"):
                    gate.clean_output(raw, 0)
                self.assertEqual(hosted.diagnostic_stop(raw), "diagnostic-" + category)
        plain = b"InteropVeil.demonFail_eq\n"
        self.assertEqual(gate.clean_output(plain, 0), plain.decode())
        self.assertEqual(hosted.diagnostic_stop(plain), "diagnostic")
        self.assertRaises(ValueError, gate.clean_output, b"SorryName\r\n", 0)
        self.assertRaises(UnicodeDecodeError, gate.clean_output, b"SorryName\xff\n", 0)

    def test_fail_context_is_lexical_and_line_local(self):
        for line, category in (
            ("FAIL", "fail-status"),
            ("prefix\nFAILED", "fail-status"),
            (" \tfail: bad\n\tFAILED", "fail-status"),
            ("warning: FAIL FAILED\n \twarning:\tprobe failed", "fail-warning"),
            ("warning: \u2003FAIL", "fail-warning"),
            ("Warning: FAIL\nwarning:\u00a0FAILED", "fail-other"),
            ("note warning: FAIL\nwarning:x FAILED", "fail-other"),
            ("\u2003FAIL\n\vFAILED\n\u00a0warning: FAIL", "fail-other"),
            ("prefix\u2028FAIL\u0085failed", "fail-other"),
            ("FAIL FAIL", "fail-context-mixed"),
            ("warning: FAIL\nFAILED", "fail-context-mixed"),
            ("FAILED\nwarning: FAIL", "fail-context-mixed"),
            ("warning: FAIL\nnote failed", "fail-context-mixed"),
            ("note failed\nwarning: FAIL", "fail-context-mixed"),
            ("FAIL FAIL\nerror(SorryName): bad", "mixed"),
            ("error: bad\nFAIL FAIL", "mixed"),
            ("Build failed\nfailed to build", "other"),
            ("FAIL\nfailed to build", "mixed"),
            ("warning: " + "FAIL " * 4096, "fail-warning"),
            ("FAIL " * 4096 + "\nfatal: bad", "mixed"),
        ):
            with self.subTest(sample=line[:48], category=category):
                raw = (line + "\n").encode()
                with self.assertRaisesRegex(ValueError, "^error or admission in log$"):
                    gate.clean_output(raw, 0)
                self.assertEqual(hosted.diagnostic_stop(raw), "diagnostic-" + category)
        clean = b"preFAIL failure failed_again warning:FAIL\n"
        self.assertEqual(gate.clean_output(clean, 0), clean.decode())
        self.assertEqual(hosted.diagnostic_stop(clean), "diagnostic")

    def test_failed_parent_interval_exposes_only_a_bound_code(self):
        build = {"exit": 0, "sha256": "a"*64, "command": ["DO_NOT_EMIT"]}
        stop = {"check": "origin", "build": build["sha256"]}
        files = {stage+".json": build for stage in report.STAGES[:3]}
        files["parent.json"] = dict(build, command=["lake", "build"])
        files["parent-stop.json"] = stop
        files["parent-preflight.json"] = {
            "mode": "stock", "subject": gate.PARENT, "stage": "parent",
            "manifest": gate.LOCK, "git": gate.PINS["git"],
            "source": gate.SOURCE[gate.PARENT], "audit": gate.AUDIT, "compiler": "d"*40}

        def read(path):
            return files[path.name], "b"*64

        with patch.object(report, "record", read), patch.object(Path, "exists", lambda p: p.name in files):
            data = report.summary(Path("empty"), False, "stock")
            self.assertEqual(data.get("parent_stop"), "origin")
            self.assertEqual(data["status"], "failed")
            self.assertEqual(data["rows"], {})
            self.assertNotIn("DO_NOT_EMIT", json.dumps(data))
            self.assertRaises(ValueError, report.summary, Path("empty"), True, "stock")
            for code in ("diagnostic", "diagnostic-embedded", "diagnostic-admission",
                         "diagnostic-fail", "diagnostic-other", "diagnostic-mixed",
                         "diagnostic-fail-status", "diagnostic-fail-warning",
                         "diagnostic-fail-other", "diagnostic-fail-context-mixed"):
                with self.subTest(code=code), patch.dict(stop, check=code):
                    self.assertEqual(report.summary(Path("empty"), False, "stock"), dict(data, parent_stop=code))
                    self.assertRaises(ValueError, report.summary, Path("empty"), True, "stock")
                    with patch.dict(stop, build="f"*64):
                        self.assertRaises(ValueError, report.summary, Path("empty"), False, "stock")
            for changed in ({"check": "diagnostic-fail-warning: DO_NOT_EMIT"},
                            {"check": "diagnostic-DO_NOT_EMIT"}, {"check": ["diagnostic-mixed"]},
                            {"check": "DO_NOT_EMIT"}, {"check": []}, {"build": "f"*64},
                            {"extra": "DO_NOT_EMIT"}):
                with self.subTest(changed=changed), patch.dict(stop, changed):
                    self.assertRaises(ValueError, report.summary, Path("empty"), False, "stock")
            later = dict(build, command=["lake", "env", "lean", "--version"])
            with patch.dict(files, {"parent-lake-lean.json": later}):
                self.assertRaises(ValueError, report.summary, Path("empty"), False, "stock")
            with patch.dict(build, exit=1):
                self.assertRaises(ValueError, report.summary, Path("empty"), False, "stock")

    def test_report_binds_original_rows(self):
        for mode in ("stock", "source-only"):
            with self.subTest(mode=mode):
                self.check_report(mode)

    def check_report(self, mode):
        lake = hosted.lake_commands(mode)
        # Keep simulated receipts and reports entirely in memory.
        files = {}
        stages = {"compiler": "d"*40}

        def put(name, obj):
            files[name] = json.dumps(obj).encode()
            return gate.digest(files[name])

        for tag, tree in (("parent", gate.PARENT), ("candidate", gate.HEAD)):
            stages[tag+"-pins"] = gate.PINS["git"]
            stages[tag+"-preflight"] = put(tag+"-preflight.json", dict(
                subject=tree, mode=mode, stage=tag, manifest=gate.LOCK, git=gate.PINS["git"],
                source=gate.SOURCE[tree], audit=gate.AUDIT, compiler=stages["compiler"]))
        for tag in report.STAGES:
            stages[tag] = dict(exit=0, sha256="e"*64)
            if tag in lake:
                stages[tag]["command"] = list(lake[tag])
            put(tag+".json", stages[tag])
        for tag, names in report.ROOTS.items():
            stages[tag+"-rows"] = put(tag+"-rows.json", {n: sorted(gate.ALLOWED) for n in names})
        receipt = put("verified.json", dict(parent=gate.PARENT, candidate=gate.HEAD,
                                            mode=mode, audit=gate.AUDIT, stages=stages))
        put("complete.json", dict(mode=mode, receipt=receipt, release=report.RELEASE))

        def publish(code, requested=mode):
            out = io.StringIO()

            def access(path, mode):
                if mode == "x":
                    self.assertEqual(path.name, "veil-v2-1-1.json")
                    return nullcontext(out)
                self.assertEqual(mode, "rb")
                return io.BytesIO(files[path.name])

            env = dict(RUNNER_TEMP="work", GITHUB_RUN_ID="1", GITHUB_RUN_ATTEMPT="1",
                       OUTCOME="success", VEIL_MODE=requested)
            with patch.dict(os.environ, env), patch.object(Path, "open", access), \
                 patch.object(Path, "resolve", lambda p, strict: p), \
                 patch.object(Path, "exists", lambda p: p.name in files), patch.object(Path, "is_file", return_value=True):
                if code:
                    with self.assertRaises(SystemExit) as exit_status:
                        report.main()
                    self.assertEqual(exit_status.exception.code, code)
                else:
                    report.main()
            return json.loads(out.getvalue())

        positive = publish(0)
        self.assertEqual(positive["status"], "verified")
        name = "InteropVeil.Safety.noThrow_iff"
        self.assertEqual(positive["rows"]["exact"][name], sorted(gate.ALLOWED))
        self.assertEqual(positive["mode"], mode)
        refused = {"status": "invalid evidence", "mode": mode}
        other = "stock" if mode == "source-only" else "source-only"
        self.assertEqual(publish(1, other), dict(refused, mode=other))
        for key in ("parent-preflight.json", "candidate-preflight.json", "complete.json", "verified.json"):
            with self.subTest(key=key), patch.dict(files):
                updated = put(key, dict(json.loads(files[key]), mode=other))
                if key == "verified.json":
                    put("complete.json", dict(mode=mode, receipt=updated, release=report.RELEASE))
                self.assertEqual(publish(1), refused)
        for tag, argv in hosted.lake_commands(other).items():
            with self.subTest(tag=tag), patch.dict(files):
                put(tag+".json", dict(stages[tag], command=list(argv)))
                self.assertEqual(publish(1), refused)
            with self.subTest(receipt=tag), patch.dict(files):
                altered = json.loads(files["verified.json"])
                altered["stages"][tag]["command"] = list(argv)
                updated = put("verified.json", altered)
                put("complete.json", dict(mode=mode, receipt=updated, release=report.RELEASE))
                self.assertEqual(publish(1), refused)
        with patch.dict(files):
            for tag in ("candidate", "exact"):
                key = tag+"-rows.json"
                put(key, {**json.loads(files[key]), name: []})
            self.assertEqual(publish(1), refused)
        for tag, names in report.ROOTS.items():
            key = tag+"-rows.json"
            for raw in (files[key]+b" ", json.dumps(list(names)).encode()):
                with self.subTest(tag=tag, shape=type(json.loads(raw))), patch.dict(files, {key: raw}):
                    self.assertEqual(publish(1), refused)

    def test_unknown_names_or_axioms(self):
        deps = {key: ["propext"] for key in gate.NEW}
        self.assertEqual(report.rows(deps, gate.NEW), deps)
        self.assertRaises(ValueError, report.rows, list(gate.NEW), gate.NEW)
        self.assertRaises(ValueError, report.rows, dict(deps, other=[]), gate.NEW)
        self.assertRaises(ValueError, report.rows, {**deps, gate.NEW[0]: ["extra"]}, gate.NEW)


if __name__ == "__main__":
    unittest.main()
