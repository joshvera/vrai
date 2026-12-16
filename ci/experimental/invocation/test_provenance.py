"""Synthetic host responses for the transport boundary. No calls to GitHub."""

from dataclasses import replace
from io import BytesIO
import unittest
from zipfile import ZIP_DEFLATED, ZipFile

from provenance import FILES, LIMIT, Pins, canonical, check_archive, check_host, sha


def bundle(files: dict[str, bytes]) -> bytes:
    buffer = BytesIO()
    with ZipFile(buffer, "w", compression=ZIP_DEFLATED) as z:
        for name, data in files.items():
            z.writestr(name, data)
    return buffer.getvalue()


def seal(files: dict[str, bytes]) -> bytes:
    return canonical(
        dict(
            exit=0,
            files={
                name: dict(bytes=len(data), sha256=sha(data))
                for name, data in files.items()
                if name != "manifest.json"
            },
        )
    )


def host(p: Pins, size: int) -> tuple[dict, dict, dict, bytes]:
    repo = "vrai-lang/vrai"
    base = f"https://api.github.com/repos/{repo}/actions"
    title = "Experimental translator verification"
    branch = "codex/execution-binding"
    identity = dict(id=1488061895, full_name=repo)
    common = dict(
        head_sha=p.head,
        head_branch=branch,
        run_attempt=p.attempt,
        status="completed",
        conclusion="success",
    )
    run = dict(
        **common,
        id=p.run,
        url=f"{base}/runs/{p.run}",
        repository=identity,
        head_repository=identity,
        event="workflow_dispatch",
        name=title,
        path=".github/workflows/experimental-translator.yml",
    )
    job = dict(
        **common,
        id=p.job,
        name="invocation",
        workflow_name=title,
        url=f"{base}/jobs/{p.job}",
        run_id=p.run,
        run_url=run["url"],
    )
    name = f"invocation-273-{p.run}-{p.attempt}"
    artifact = dict(
        id=p.artifact,
        url=f"{base}/artifacts/{p.artifact}",
        name=name,
        expired=False,
        size_in_bytes=size,
        digest="sha256:" + p.archive,
        workflow_run=dict(
            id=p.run,
            head_sha=p.head,
            head_branch=branch,
            repository_id=1488061895,
            head_repository_id=1488061895,
        ),
    )
    log = (
        "\n".join(
            "2026-12-15T10:00:00.0000000Z " + line
            for line in [
                f"One observed check. Request matches baseline only. Manifest SHA256 {p.manifest}",
                f"SHA256 digest of uploaded artifact zip is {p.archive}",
                f"Artifact {name}.zip successfully finalized. Artifact ID {p.artifact}",
                f"Artifact download URL: https://github.com/{repo}/actions/runs/{p.run}/artifacts/{p.artifact}",
            ]
        )
        + "\n"
    )
    return run, job, artifact, log.encode()


def packet(run: int, attempt: int) -> dict[str, bytes]:
    # The bytes are opaque at this boundary except for the manifest and plan identity.
    files = {name: b"opaque" for name in sorted(FILES)}
    files["plan.json"] = canonical(
        dict(
            run=dict(
                REPOSITORY="vrai-lang/vrai",
                REF="refs/heads/codex/execution-binding",
                SHA="a" * 40,
                WORKFLOW_SHA="a" * 40,
                RUN_ID=str(run),
                RUN_ATTEMPT=str(attempt),
                JOB="invocation",
            )
        )
    )
    files["manifest.json"] = seal(files)
    return files


class ProvenanceTest(unittest.TestCase):
    def setUp(self) -> None:
        self.files = packet(41, 1)
        self.archive = bundle(self.files)
        self.p = Pins("a" * 40, 41, 1, 77, 85, sha(self.archive), sha(self.files["manifest.json"]))

    def test_distinct_runs_and_attempts(self) -> None:
        for run, attempt in ((41, 1), (41, 2), (57, 3)):
            files = packet(run, attempt)
            archive = bundle(files)
            p = Pins(
                "a" * 40,
                run,
                attempt,
                run + attempt,
                100 + run + attempt,
                sha(archive),
                sha(files["manifest.json"]),
            )
            check_host(p, *host(p, len(archive)), len(archive))
            check_archive(p, archive)

    def test_other_attempt_passes_host_but_fails_packet_identity(self) -> None:
        other = replace(self.p, attempt=2, job=78, artifact=86)
        check_host(other, *host(other, len(self.archive)), len(self.archive))
        with self.assertRaisesRegex(ValueError, "mismatched run"):
            check_archive(other, self.archive)

    def test_resealed_packet_requires_independent_manifest(self) -> None:
        self.files["result.json"] = b"other"
        self.files["manifest.json"] = seal(self.files)
        archive = bundle(self.files)
        swapped = replace(self.p, archive=sha(archive), manifest=sha(self.files["manifest.json"]))
        check_archive(swapped, archive)
        with self.assertRaisesRegex(ValueError, "reviewed manifest"):
            check_archive(replace(self.p, archive=swapped.archive), archive)

    def test_replaced_payload_with_original_manifest(self) -> None:
        archive = bundle(dict(self.files, **{"ir.json": b"stale"}))
        with self.assertRaisesRegex(ValueError, "packet contents"):
            check_archive(replace(self.p, archive=sha(archive)), archive)

    def test_rejects_crossed_and_incomplete_host_records(self) -> None:
        size = len(self.archive)
        for field, value in (
            ("job", 91),
            ("run", 99),
            ("artifact", 1),
            ("attempt", 2),
            ("head", "b" * 40),
        ):
            other = replace(self.p, **{field: value})
            with self.subTest(field=field), self.assertRaises(ValueError):
                check_host(self.p, *host(other, size), size)
        run, job, artifact, log = host(self.p, size)
        for changed in (dict(job, conclusion="cancelled"), dict(job, run_attempt=True)):
            with self.assertRaises(ValueError):
                check_host(self.p, run, changed, artifact, log, size)
        for bad in (
            b"",
            log + log,
            log.replace(self.p.manifest.encode(), b"0" * 64),
            log.replace(b"Artifact ID 85", b"Artifact ID 86"),
        ):
            with self.assertRaisesRegex(ValueError, "upload evidence"):
                check_host(self.p, run, job, artifact, bad, size)

    def test_missing_extra_and_oversized_members(self) -> None:
        for files in (
            {k: v for k, v in self.files.items() if k != "ir.json"},
            dict(self.files, extra=b"unexpected"),
            dict(self.files, **{"ir.json": b"x" * LIMIT}),
        ):
            archive = bundle(files)
            with self.assertRaisesRegex(ValueError, "inventory|budget"):
                check_archive(replace(self.p, archive=sha(archive)), archive)

    def test_changed_raw_archive(self) -> None:
        with self.assertRaisesRegex(ValueError, "archive digest"):
            check_archive(self.p, self.archive + b"extra")

    def test_missing_upload_or_cancellation_cannot_pass_on_digest_alone(self) -> None:
        size = len(self.archive)
        run, job, artifact, log = host(self.p, size)
        with self.assertRaisesRegex(ValueError, "conclusion"):
            check_host(self.p, dict(run, conclusion="cancelled"), job, artifact, log, size)
        with self.assertRaisesRegex(ValueError, "upload evidence"):
            check_host(self.p, run, job, artifact, b"\n".join(log.splitlines()[1:]), size)
        with self.assertRaisesRegex(ValueError, "upload evidence"):
            check_host(self.p, run, job, artifact, b"\n".join(reversed(log.splitlines())), size)
        with self.assertRaisesRegex(ValueError, "digest"):
            check_host(self.p, run, job, dict(artifact, digest="sha256:" + "0" * 64), log, size)

    def test_duplicate_plan_run_rejected_despite_resealing(self) -> None:
        self.files["plan.json"] = b'{"run":{},' + self.files["plan.json"][1:]
        self.files["manifest.json"] = seal(self.files)
        archive = bundle(self.files)
        p = replace(self.p, archive=sha(archive), manifest=sha(self.files["manifest.json"]))
        with self.assertRaisesRegex(ValueError, "duplicate field"):
            check_archive(p, archive)
