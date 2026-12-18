"""Exercise the release comparison on small archives before signing real ones."""

import gzip
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import bundle
from provenance import canonical

COMMIT = "a" * 40


class ReleaseComparison(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.tools = self.root / "tools"
        self.tools.mkdir()
        for name in ("spock", "ast_dump", "certified-check"):
            (self.tools / name).write_bytes(b"\x7fELF" + name.encode())
        (self.tools / "build.txt").write_bytes(canonical(bundle.identity(COMMIT)))
        self.first = self.root / "first"
        self.second = self.root / "second"
        bundle.pack(self.tools, self.first)

    def compare(self, expected: int, message: str, commit: str = COMMIT) -> None:
        result = subprocess.run(
            [sys.executable, "-EsB", bundle.__file__, "compare", commit, self.first, self.second],
            capture_output=True, text=True,
        )
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        self.assertIn(message, result.stdout + result.stderr)

    def test_different_source_modes_and_mtimes_produce_identical_bytes(self) -> None:
        (self.tools / "spock").chmod(0o755)
        (self.tools / "ast_dump").touch()
        bundle.pack(self.tools, self.second)
        self.compare(0, "reproduced")

    def test_changed_spock_with_fresh_checksums_fails(self) -> None:
        with (self.tools / "spock").open("ab") as out:
            out.write(b"nondeterministic build stamp")
        bundle.pack(self.tools, self.second)
        self.compare(1, f"not reproducible: spock, {bundle.ARCHIVE}")

    def test_same_members_different_gzip_timestamp_fails(self) -> None:
        bundle.pack(self.tools, self.second)
        archive = self.second / bundle.ARCHIVE
        archive.write_bytes(gzip.compress(gzip.decompress(archive.read_bytes()), mtime=42))
        (self.second / "SHA256SUMS").write_bytes(bundle.checksums(self.tools, archive))
        self.compare(1, f"not reproducible: {bundle.ARCHIVE}")

    def test_identical_archives_from_another_commit_fail(self) -> None:
        bundle.pack(self.tools, self.second)
        self.compare(2, "source identity", "b" * 40)

    def test_identical_stale_checksums_fail(self) -> None:
        bundle.pack(self.tools, self.second)
        for path in (self.first, self.second):
            (path / "SHA256SUMS").write_bytes(b"")
        self.compare(2, "SHA256SUMS")
