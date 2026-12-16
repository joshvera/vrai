"""Offline transport check for reviewed invocation packets.

Delivery supplies the run, job and artifact API records and the raw job log
independently of the archive. The review supplies the manifest digest.
No GitHub authentication, binary attestation, or verdict check happens here.
"""

import argparse
from dataclasses import dataclass
import hashlib
from io import BytesIO
import json
from pathlib import Path
import re
import stat
from zipfile import BadZipFile, ZIP_DEFLATED, ZIP_STORED, ZipFile

REPO = "vrai-lang/vrai"
REPO_ID = 1488061895
BRANCH = "codex/execution-binding"
WORKFLOW = "Experimental translator verification"
FILES = frozenset(
    """manifest.json plan.json toolchain.txt input.json graph.json ir.json
    result.json property.json stderr.txt stdout.json comparisons.json changed-body.spock
    baseline.request.json changed-body.request.json missing-edge.request.json""".split()
)
LIMIT = 1 << 20


@dataclass(frozen=True)
class Pins:
    head: str
    run: int
    attempt: int
    job: int
    artifact: int
    archive: str
    manifest: str


def require(condition: bool, why: str) -> None:
    if not condition:
        raise ValueError(why)


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def canonical(obj: object) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def unique(pairs: list[tuple[str, object]]) -> dict:
    fields = dict(pairs)
    require(len(fields) == len(pairs), "duplicate field")
    return fields


def fields(record: dict, **expected: object) -> None:
    for key, value in expected.items():
        require(canonical(record[key]) == canonical(value), f"mismatched {key}")


def check_host(p: Pins, run: dict, job: dict, artifact: dict, log: bytes, size: int) -> None:
    check_upload(
        p,
        run,
        job,
        artifact,
        log,
        size,
        "invocation",
        "One observed check. Request matches baseline only. Manifest SHA256 ",
    )


def check_upload(
    p: Pins, run: dict, job: dict, artifact: dict, log: bytes, size: int, job_name: str, marker: str
) -> None:
    """Bind an upload to a specific job. The caller fixes the job and digest marker."""
    require(all(type(n) is int and n > 0 for n in (p.run, p.attempt, p.job, p.artifact)), "identity")
    require(re.fullmatch("[a-f0-9]{40}", p.head) is not None, "head")
    require(all(re.fullmatch("[a-f0-9]{64}", h) for h in (p.archive, p.manifest)), "digest")
    api = f"https://api.github.com/repos/{REPO}/actions"
    name = f"{job_name}-273-{p.run}-{p.attempt}"
    for key in ("repository", "head_repository"):
        fields(run[key], full_name=REPO, id=REPO_ID)
    for record in (run, job):
        fields(
            record,
            status="completed",
            conclusion="success",
            head_sha=p.head,
            head_branch=BRANCH,
            run_attempt=p.attempt,
        )
    fields(
        run,
        id=p.run,
        name=WORKFLOW,
        event="workflow_dispatch",
        path=".github/workflows/experimental-translator.yml",
        url=f"{api}/runs/{p.run}",
    )
    fields(
        job,
        id=p.job,
        name=job_name,
        workflow_name=WORKFLOW,
        run_id=p.run,
        run_url=run["url"],
        url=f"{api}/jobs/{p.job}",
    )
    fields(
        artifact,
        id=p.artifact,
        name=name,
        expired=False,
        size_in_bytes=size,
        digest="sha256:" + p.archive,
        url=f"{api}/artifacts/{p.artifact}",
    )
    fields(
        artifact["workflow_run"],
        id=p.run,
        repository_id=REPO_ID,
        head_repository_id=REPO_ID,
        head_sha=p.head,
        head_branch=BRANCH,
    )
    # The artifact API has no attempt field. Require this exact job to record
    # both the payload digest and the upload of this archive, in order.
    markers = (
        marker,
        "SHA256 digest of uploaded artifact zip is ",
        "Artifact " + name + ".zip successfully finalized. Artifact ID ",
        "Artifact download URL: ",
    )
    timestamp = re.compile(r"^\d{4}-\d{2}-\d{2}T[0-9:.]+Z ")
    lines = [timestamp.sub("", line) for line in log.decode("utf-8-sig").splitlines()]
    observed = [line for line in lines if line.startswith(markers)]
    require(
        observed
        == [
            markers[0] + p.manifest,
            markers[1] + p.archive,
            markers[2] + str(p.artifact),
            markers[3] + f"https://github.com/{REPO}/actions/runs/{p.run}/artifacts/{p.artifact}",
        ],
        "job upload evidence",
    )


def check_archive(p: Pins, archive: bytes) -> dict[str, bytes]:
    require(len(archive) <= LIMIT and sha(archive) == p.archive, "archive digest")
    with ZipFile(BytesIO(archive)) as z:
        members = z.infolist()
        require(
            len(members) == len(FILES) and {m.orig_filename for m in members} == FILES,
            "archive inventory",
        )
        require(sum(m.file_size for m in members) <= LIMIT, "packet budget")
        for m in members:
            require(
                m.filename == m.orig_filename
                and stat.S_IFMT(m.external_attr >> 16) in (0, stat.S_IFREG)
                and m.compress_type in (ZIP_STORED, ZIP_DEFLATED)
                and not m.flag_bits & 1,
                "archive member",
            )
        data = {m.filename: z.read(m) for m in members}
        require(all(len(data[m.filename]) == m.file_size for m in members), "member length")
    manifest = data.pop("manifest.json")
    require(sha(manifest) == p.manifest, "reviewed manifest")
    actual = {k: dict(bytes=len(v), sha256=sha(v)) for k, v in data.items()}
    require(manifest == canonical(dict(exit=0, files=actual)), "packet contents")
    plan = json.loads(data["plan.json"], object_pairs_hook=unique)
    fields(
        plan,
        run=dict(
            REPOSITORY=REPO,
            REF="refs/heads/" + BRANCH,
            SHA=p.head,
            WORKFLOW_SHA=p.head,
            RUN_ID=str(p.run),
            RUN_ATTEMPT=str(p.attempt),
            JOB="invocation",
        ),
    )
    return data


def verify(p: Pins, directory: Path) -> dict[str, bytes]:
    """Return the verified payloads so downstream checks never reopen the archive."""

    def read(name: str) -> bytes:
        path = directory / name
        require(not path.is_symlink() and path.is_file(), name)
        with path.open("rb") as handle:
            raw = handle.read(LIMIT + 1)
        require(0 < len(raw) <= LIMIT, name)
        return raw

    run, job, artifact = (
        json.loads(read(k + ".json"), object_pairs_hook=unique) for k in ("run", "job", "artifact")
    )
    archive = read("artifact.zip")
    check_host(p, run, job, artifact, read("job.log"), len(archive))
    return check_archive(p, archive)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("head")
    for field in ("run", "attempt", "job", "artifact"):
        parser.add_argument(field, type=int)
    parser.add_argument("archive")
    parser.add_argument("manifest")
    args = vars(parser.parse_args())
    directory = args.pop("directory")
    try:
        verify(Pins(**args), directory)
    except (OSError, ValueError, KeyError, TypeError, RuntimeError, BadZipFile) as exc:
        raise SystemExit(f"Provenance incomplete: {exc}") from exc
    print("Reviewed packet matches supplied job and artifact evidence", args["manifest"])
