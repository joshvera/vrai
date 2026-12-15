"""Offline checks for fail-closed resource and publication boundaries."""
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gate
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


class Evidence(unittest.TestCase):
    def test_failure_does_not_publish_free_text(self):
        files = {"parent-preflight.json": {
            "subject": gate.PARENT, "stage": "parent", "manifest": gate.LOCK, "git": gate.PINS["git"],
            "source": gate.SOURCE[gate.PARENT], "audit": gate.AUDIT, "compiler": "d"*40,
            "root": "DO_NOT_EMIT"},
            "prerequisites.json": {"exit": 41, "sha256": "e"*64, "command": ["DO_NOT_EMIT"]}}

        def read(path):
            return files[path.name], "a"*64

        with patch.object(report, "record", read), patch.object(Path, "exists", lambda p: p.name in files):
            data = report.summary(Path("empty"), False)
            self.assertEqual(data["status"], "failed")
            self.assertEqual(data["commands"]["prerequisites"]["exit"], 41)
            self.assertEqual(data["preflight"]["parent"]["tree"], gate.PARENT)
            self.assertNotIn("DO_NOT_EMIT", json.dumps(data))
            self.assertRaises(ValueError, report.summary, Path("empty"), True)
            files["prerequisites.json"]["sha256"] = "DO_NOT_EMIT"
            self.assertRaises(ValueError, report.summary, Path("empty"), False)

    def test_unknown_names_or_axioms(self):
        deps = {key: ["propext"] for key in gate.NEW}
        self.assertEqual(report.rows(deps, gate.NEW), deps)
        self.assertRaises(ValueError, report.rows, dict(deps, other=[]), gate.NEW)
        self.assertRaises(ValueError, report.rows, {**deps, gate.NEW[0]: ["extra"]}, gate.NEW)


if __name__ == "__main__":
    unittest.main()
