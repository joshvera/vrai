"""Select the fast verdict set and keep its agreement floor independent of rotation."""

import hashlib
import json
from pathlib import Path
import sys

import elabdiff


def quick_models() -> set[str]:
    return {line for line in map(str.strip, Path("ci/verdicts_quick.txt").read_text().splitlines())
            if line and not line.startswith("#")}


def rotate(sha: str, accepted: set[str], quick: set[str]) -> list[str]:
    # Rank identities, so neither census order nor Python's random seed matters.
    def rank(model: str) -> bytes:
        return hashlib.sha256(f"{sha} {model}".encode()).digest()

    return sorted(accepted - quick, key=rank)[:8]


def select(sha: str, pipeline: str, ast: str, output: str) -> None:
    quick = quick_models()
    floor = int(Path("ci/verdicts_quick_floor.txt").read_text())
    if not quick:
        sys.exit("verdicts_quick.txt is empty (no models)")
    # Keep additions pinned too, so a later deletion cannot spend spare capacity.
    if floor != len(quick):
        sys.exit(f"{len(quick)} distinct quick models, invalid pinned floor {floor}")

    specs = elabdiff.specs_by_ast("spock", ast)
    accepted = {f"{specs.get(row['spec'], row['spec'])} {row['model']}"
                for row in elabdiff.census_lines(pipeline, ast, "spock") if row["ok"]}
    if quick - accepted:
        sys.exit(f"quick models absent from accepted census: {sorted(quick - accepted)}")
    extras = rotate(sha, accepted, quick)
    print(f"Rotation for {sha}: {extras}", file=sys.stderr)
    Path(output).write_text("".join(f"{model}\n" for model in sorted(quick) + extras))
    print(floor)


def check(report: str) -> None:
    # Rotating models may time out. Their successes cannot replace a quick agreement.
    quick = quick_models()
    rows = json.loads(Path(report).read_text())["models"]
    agreed = {f"{row['spec']} {row['model']}" for row in rows if row["class"] == "agree"}
    if quick - agreed:
        sys.exit(f"quick models without agreement: {sorted(quick - agreed)}")


if __name__ == "__main__":
    if sys.argv[1] == "select":
        select(*sys.argv[2:])
    elif sys.argv[1] == "check":
        check(*sys.argv[2:])
    else:
        sys.exit("expected select or check")
