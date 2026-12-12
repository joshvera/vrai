"""Exercise the CLI against disposable vrai and testbed histories."""
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
import tomllib
import unittest
from pathlib import Path

TITLE = "## C1. Safety\n\n**Claim.** All runs\nare safe."
LOCAL = """<!-- item: safe -->
```lean
def safe := True
```
<!-- /item -->"""
PINNED = """<!-- item: spec -->
```rust
spec main {}
```
<!-- /item -->"""
SECOND = """## C2. Progress

**Claim.** Progress.

<!-- item: live -->
```lean
def live := True
```
<!-- /item -->"""
PACKET = "\n\n".join((TITLE, LOCAL, PINNED, SECOND))
TABLE = """## Sign-offs

| Claim | Commit | Reviewer | Date | Verdict | Notes | Hash |
|---|---|---|---|---|---|---|
| C1 Safety | {} | {} | {} | {} | {} | {} |
| C2 Progress | | | | | |
"""


def git(root: Path, *args: str) -> str:
    return subprocess.check_output(
        ["git", "-C", str(root), "-c", "user.name=Fixture", "-c", "user.email=ci@example.org",
         "-c", "commit.gpgsign=false", *args], text=True).strip()


def commit(root: Path) -> str:
    git(root, "add", "-f", ".")
    git(root, "commit", "-qm", "fixture", "--allow-empty")
    return git(root, "rev-parse", "--short=7", "HEAD")


class ReviewTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "vrai"
        self.testbed = Path(tmp.name) / "testbed"
        for repo in (self.root, self.testbed):
            repo.mkdir()
            git(repo, "init", "-q")
        (self.testbed / "model.spock").write_text("spec main {}\n")
        self.pin = commit(self.testbed)
        self.cli = self.root / "tools/review/review.py"
        self.cli.parent.mkdir(parents=True)
        shutil.copyfile(Path(__file__).with_name("review.py"), self.cli)
        self.source = self.root / "Model.lean"
        self.source.write_text("def safe := True\n\ndef live := True\n")
        self.packet = self.root / "docs/review/headline-claims.md"
        self.packet.parent.mkdir(parents=True)
        self.packet.write_text(PACKET)
        self.items = self.packet.with_name("items.toml")
        self.items.write_text(f"""[[claim]]
id = "C1"
title = "Safety"
items = ["safe", "spec"]
[[claim]]
id = "C2"
title = "Progress"
items = ["live"]
[[item]]
id = "safe"
repo = "vrai"
file = "Model.lean"
decl = "safe"
[[item]]
id = "spec"
repo = "testbed"
file = "model.spock"
rev = "{self.pin}"
[[item]]
id = "live"
repo = "vrai"
file = "Model.lean"
decl = "live"
""")
        self.review = self.root / "REVIEW.md"
        self.review.write_text(TABLE.format(*([""] * 6)))
        self.commit = commit(self.root)

    def digest(self, wording: str = TITLE) -> str:
        # Independent signed fixture, also usable before the hash command existed.
        data = tomllib.loads(self.items.read_text())
        claim = data["claim"][0]
        sources = [item for item in data["item"] if item["id"] in claim["items"]]
        signed = {"claim": claim, "wording": wording, "sources": sources}
        return hashlib.sha256(json.dumps(signed, sort_keys=True).encode()).hexdigest()

    def sign(self, **changes):
        fields = dict(commit=self.commit, reviewer="Reader", date="2024-02-29",
                      verdict="holds", notes="", digest=self.digest())
        fields.update(changes)
        self.review.write_text(TABLE.format(*fields.values()))

    def check(self, *errors: str, testbed: bool = True):
        args = ["--testbed", self.testbed] if testbed else []
        result = subprocess.run([sys.executable, self.cli, "check", *args],
                                capture_output=True, text=True)
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, int(bool(errors)), output)
        self.assertNotIn("Traceback", output)
        for error in errors:
            self.assertIn(error, output)

    def test_delete_one(self):
        self.packet.write_text(PACKET.replace(LOCAL, ""))
        self.check("C1", "missing item safe")

    def test_delete_all(self):
        self.packet.write_text(TITLE + "\n\n" + SECOND.partition("<!--")[0])
        self.check("missing item safe", "missing item spec", "missing item live")

    def test_unknown_items_reported_together_with_omissions(self):
        self.packet.write_text(PACKET.replace("item: safe", "item: x").replace("item: live", "item: y"))
        self.check("missing item safe", "missing item live", "extra item x", "extra item y")

    def test_added_unknown_block(self):
        self.packet.write_text(PACKET + "\n" + LOCAL.replace("item: safe", "item: unknown"))
        self.check("C2", "extra item unknown")

    def test_duplicate(self):
        self.packet.write_text(PACKET.replace(LOCAL, LOCAL + "\n" + LOCAL))
        self.check("duplicate item safe")

    def test_wrong_claim(self):
        self.packet.write_text(PACKET.replace(LOCAL, "") + "\n" + LOCAL)
        self.check("C1", "missing item safe", "C2", "extra item safe")

    def test_nested_block(self):
        self.packet.write_text(PACKET.replace(LOCAL, "<!-- item: safe -->\n" + LOCAL))
        self.check("C1", "malformed item block")

    def test_missing_checkout(self):
        self.check("--testbed", "spec", testbed=False)

    def test_unpinned_external(self):
        self.items.write_text(self.items.read_text().replace(f'rev = "{self.pin}"', ""))
        self.check("spec", "rev")

    def test_missing_revision(self):
        self.items.write_text(self.items.read_text().replace(self.pin, "0" * 40))
        self.check("spec", "0000000")

    def test_missing_file(self):
        self.source.unlink()
        self.check("safe", "Model.lean", "live")

    def test_missing_declaration(self):
        self.source.write_text("def live := True\n")
        self.check("safe", "0 declarations")

    def test_signoff_fields(self):
        for field, value in [
            ("commit", ""), ("commit", "abcd12"), ("commit", "z" * 7),
            ("commit", "a" * 41), ("reviewer", " "),
            ("date", "2023-02-29"), ("date", "20240229"), ("date", ""),
            ("verdict", ""), ("verdict", "maybe"), ("digest", ""), ("digest", "0" * 64),
        ]:
            with self.subTest(field=field, value=value):
                self.sign(**{field: value})
                self.check("C1", "hash" if field == "digest" else field)

    def test_pinned_only_claim_still_needs_a_vrai_commit(self):
        self.items.write_text(self.items.read_text().replace('"safe", "spec"', '"spec"')
                              .replace('["live"]', '["safe", "live"]'))
        self.packet.write_text(PACKET.replace(LOCAL, "") + "\n" + LOCAL)
        self.commit = commit(self.root)
        self.sign()
        self.check()
        self.sign(commit="0" * 40)
        self.check("C1", "commit")

    def test_partial_row(self):
        self.review.write_text(TABLE.format("", "Reader", "", "", "", ""))
        self.check("C1")

    def test_notes_required(self):
        for verdict in ("holds, narrower", "does not hold"):
            with self.subTest(verdict=verdict):
                self.sign(verdict=verdict, notes=" ")
                self.check("C1", "notes")

    def test_signed_and_unsigned(self):
        self.check()
        for verdict in ("holds", "holds, narrower", "does not hold"):
            self.sign(verdict=verdict, notes="See issue", commit=self.commit.upper())
            self.check()
        self.sign()
        self.check()

    def test_hash_to_paste(self):
        value = subprocess.check_output([sys.executable, self.cli, "hash", "C1"], text=True)
        self.assertEqual(value.strip(), self.digest())

    def test_wording_changed(self):
        self.sign()
        self.packet.write_text(PACKET.replace("are safe.", "are unsafe."))
        self.check("C1", "STALE", "wording")

    def test_new_hash_cannot_reuse_old_commit(self):
        self.packet.write_text(PACKET.replace("are safe.", "are unsafe."))
        self.sign(digest=self.digest(TITLE.replace("are safe.", "are unsafe.")))
        self.check("C1", "STALE", "wording")

    def test_title_changed(self):
        self.sign()
        self.items.write_text(self.items.read_text().replace("Safety", "Always safe"))
        self.check("C1", "STALE", "title")

    def test_list_changed(self):
        self.sign()
        self.items.write_text(self.items.read_text().replace('"safe", "spec"', '"spec", "safe"'))
        self.check("C1", "STALE", "items")

    def test_repo_changed_with_identical_text(self):
        (self.root / "model.spock").write_text("spec main {}\n")
        pin = commit(self.root)
        self.items.write_text(self.items.read_text().replace('repo = "testbed"', 'repo = "vrai"')
                              .replace(self.pin, pin))
        self.commit = commit(self.root)
        self.sign()
        self.check()
        self.items.write_text(self.items.read_text().replace('repo = "vrai"\nfile = "model.spock"',
                                                              'repo = "testbed"\nfile = "model.spock"')
                              .replace(pin, self.pin))
        self.check("C1", "STALE", "spec repo")

    def test_repin_identical_text(self):
        self.sign()
        new_pin = commit(self.testbed)
        self.items.write_text(self.items.read_text().replace(self.pin, new_pin))
        self.check("C1", "STALE", "spec", "rev")

    def sign_historical_packet(self, packet: str):
        self.packet.write_text(packet)
        self.commit = commit(self.root)
        self.sign()
        self.packet.write_text(PACKET)

    def test_signed_commit_missing_excerpt(self):
        self.sign_historical_packet(PACKET.replace(PINNED, ""))
        self.check("C1", "missing item spec", "STALE")

    def test_signed_commit_duplicate_excerpt(self):
        self.sign_historical_packet(PACKET.replace(LOCAL, LOCAL + "\n" + LOCAL))
        self.check("C1", "duplicate item safe", "STALE")

    def test_signed_commit_inaccurate_excerpts(self):
        wrong = PACKET.replace("safe := True", "safe := False").replace("spec main", "spec wrong")
        self.sign_historical_packet(wrong)
        self.check("C1", "packet safe", "packet spec", "STALE")

    def test_unrelated_historical_omission_does_not_invalidate_signoff(self):
        self.sign_historical_packet(PACKET.replace(SECOND, SECOND.partition("<!--")[0]))
        self.check()

    def test_pinned_directory_is_not_a_spec(self):
        directory = self.testbed / "specs"
        directory.mkdir()
        (directory / "model.spock").write_text("spec main {}\n")
        pin = commit(self.testbed)
        self.items.write_text(self.items.read_text().replace(self.pin, pin)
                              .replace('file = "model.spock"', 'file = "specs"'))
        subprocess.run([sys.executable, self.cli, "render", "--testbed", self.testbed], check=True)
        self.check("spec", "specs", pin, "blob")

    def test_conflicting_excerpts(self):
        bad = "```lean\ndef safe := False\n```\n"
        self.packet.write_text(PACKET.replace("```lean", bad + "```lean", 1))
        self.check("safe")

    def test_signed_commit_conflicting_excerpts(self):
        bad = "```rust\nspec wrong {}\n```\n"
        conflicting = PINNED.replace("<!-- /item -->", bad + "<!-- /item -->")
        self.sign_historical_packet(PACKET.replace(PINNED, conflicting))
        self.check("C1", "spec", "STALE")

    def test_signed_rendered_packet_reads_pinned_blob(self):
        subprocess.run([sys.executable, self.cli, "render", "--testbed", self.testbed], check=True)
        self.assertIn(f"/blob/{self.pin}/model.spock#L1-L1", self.packet.read_text())
        self.commit = commit(self.root)
        self.sign()
        (self.testbed / "model.spock").write_text("spec later {}\n")
        commit(self.testbed)
        self.check()

    def test_changed_declaration_even_if_packet_refreshed(self):
        self.sign()
        self.source.write_text(self.source.read_text().replace("safe := True", "safe := False"))
        self.packet.write_text(PACKET.replace("safe := True", "safe := False"))
        self.check("C1", "safe", "STALE")
