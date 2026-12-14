"""Challenge the scalar replay with newly sealed, internally consistent copies."""
import json
from pathlib import Path
import shutil
import subprocess
import sys

from demo import digest, require
from scalar import manifest


def challenge(out: Path, tools: list[str], name: str, mismatch: str) -> None:
    folder = out / name
    shutil.copytree(out / "run", folder)
    if name == "swap":
        a, b = folder / "one/verdict", folder / "two/verdict"
        safe, unsafe = a.read_bytes(), b.read_bytes()
        require(safe != unsafe, "identical verdicts")
        a.write_bytes(unsafe)
        b.write_bytes(safe)
    else:
        # Substitute the genuine invariant violation for both wrong-step reports.
        for label in ("fault", "reset"):
            shutil.copyfile(folder / "two/drive", folder / "two" / label)

    record = folder / "manifest.json"
    _, nonce, _ = json.loads(record.read_bytes())
    record.write_bytes(manifest(folder, nonce))
    command = ["just", "experimental-scalar-check", digest(record), str(folder), *tools]
    result = subprocess.run(command, capture_output=True, timeout=300)
    (out / f"{name}.log").write_bytes(result.stdout + result.stderr)
    (out / f"{name}.exit").write_text(f"{result.returncode}\n")
    reason = f"ValueError: independent replay differs at {mismatch}".encode()
    require(result.returncode == 1 and result.stderr.splitlines().count(reason) == 1,
            f"{name} did not reject at {mismatch}")
    print(f"rejected {mismatch}", flush=True)


if __name__ == "__main__":
    root = Path(sys.argv[1])
    challenge(root, sys.argv[2:], "swap", "one/verdict")
    challenge(root, sys.argv[2:], "divergence", "two/fault")
