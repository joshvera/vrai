"""Exercise the optimized checker with a deliberately unsound R16 result."""
import contextlib
import io
import json
import runpy
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from replay import ENTRIES, check_result, check_surface

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "spock/redteam"))
import rewrite


class CaptureTest(unittest.TestCase):
    def test_accepted_capture_fails_without_success_message(self):
        rename = rewrite._alpha_rename

        def unsafe_rename(closure, rng, items):
            if "bad.spock" in closure.files:
                return object()  # Any non-None result accepts the forbidden edit.
            return rename(closure, rng, items)

        output = io.StringIO()
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(output):
            with patch.object(rewrite, "_alpha_rename", unsafe_rename), patch.object(
                sys, "argv", ["cases.py", str(Path(tmp) / "cases")]
            ):
                with self.assertRaisesRegex(SystemExit, "accepted capturing rename"):
                    runpy.run_path("cases.py")
        self.assertNotIn("capturing edit refused", output.getvalue())


class ReplayTest(unittest.TestCase):
    def test_optimized_generation_and_surface_coverage(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp) / "cases"
            with patch.object(sys, "argv", ["cases.py", str(folder)]):
                runpy.run_path("cases.py")
            entries = {str(p.relative_to(folder)) for p in folder.glob("*/*.spock")}
            entries.remove("imported/wire.spock")
            self.assertEqual(entries, ENTRIES)
            self.assertEqual(len(entries), 12)
            for entry in entries:
                accepted = entry.startswith(("local/base", "local/as_", "keyed/"))
                verdict = "ok" if accepted else f"{entry}:10-13: rejected"
                check_surface(entry, f"{entry} m: {verdict}\n")

    def test_missing_duplicate_or_mismatched_surface_verdict_fails(self):
        entry = "local/base.spock"
        line = f"{entry} m: ok\n"
        for output in ("", line * 2, "keyed/base.spock m: ok", f"{entry} other: ok"):
            with self.subTest(output=output), self.assertRaisesRegex(SystemExit, "exactly one"):
                check_surface(entry, output)

    def test_only_expected_strict_layout_refusals_count(self):
        ir = Path("case.json")
        row = {"file": str(ir), "model": "m", "layout": "no interface operations"}
        check_result(ir, True, 1, json.dumps(row))
        for outside, status, reason in [
            (False, 1, "no interface operations"),
            (True, 0, "no interface operations"),
            (True, 1, "unexpected layout"),
        ]:
            with self.subTest(outside=outside, status=status, reason=reason), self.assertRaises(SystemExit):
                check_result(ir, outside, status, json.dumps({**row, "layout": reason}))
