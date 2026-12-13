"""Lightweight tests at the diagnostic's process and JSON boundaries."""
import contextlib
import io
import json
import tempfile
import unittest
from pathlib import Path

from diagnose import ARMS, collect, compare, digest, scaled_input


class Diagnosis(unittest.TestCase):
    def test_one_replica_mapping_for_all_steps(self):
        a, b = {"Atom": [0, 0]}, {"Atom": [0, 1]}
        write = {"Atom": [1, 0]}
        left = [{"Map": [[a, write], [b, a]]}, {"Set": [a, b]}, a]
        right = [{"Map": [[a, b], [b, write]]}, {"Set": [a, b]}, b]
        self.assertEqual(compare(left, right), {"right_to_left": (1, 0, 2)})
        right[-1] = a
        self.assertEqual(compare(left, right), {"first_unmatched_state": 2})

    def test_identical_action_and_arguments_do_not_hide_different_commands(self):
        step = dict(action=5, args=[{"Atom": [0, 0]}])
        put = dict(**step, fields=[{"Seq": [{"Ctor": [3, 0, []]}]}])
        get = dict(**step, fields=[{"Seq": [{"Ctor": [3, 1, []]}]}])
        self.assertEqual(compare([put], [get]), {"first_unmatched_state": 0})

    def test_partial_failure_keeps_all_raw_outputs_and_hashes(self):
        model = scaled_input()
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            out = root / "evidence"
            out.mkdir()
            stub = root / "child"
            stub.write_text("""#!/bin/sh
printf '%s' "$2" >&2
printf '{"partial":'
cat
exit 1
""")
            stub.chmod(0o700)
            with contextlib.redirect_stdout(io.StringIO()), self.assertRaises(SystemExit):
                collect(stub, out, model.source)
            summary = json.loads((out / "summary.json").read_text())
            self.assertEqual(summary["comparison"], "unresolved")
            for arm in ARMS:
                self.assertEqual(summary["runs"][arm]["exit"], 1)
                self.assertEqual((out / f"{arm}.stderr").read_text(), arm)
                self.assertEqual((out / f"{arm}.json").read_bytes(), b'{"partial":' + model.source)
            manifest = out / "SHA256SUMS"
            self.assertEqual(set(manifest.read_text().splitlines()),
                             {f"{digest(p)}  {p.name}" for p in out.iterdir() if p != manifest})
