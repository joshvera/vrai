"""Exercise the observer against corrupted Spock output without changing the model."""
import json
import runpy
import subprocess
from unittest.mock import patch


real_output = subprocess.check_output


def check_rejection(seed: int, extra: str) -> None:
    def corrupt(command, **options):
        output = real_output(command, **options)
        if "--walk-brief" not in command or "both" not in command:
            return output
        lines = output.splitlines()
        report = json.loads(lines[seed])
        report["reached"].append(extra)
        lines[seed] = json.dumps(report)
        return "\n".join(lines)

    with patch.object(subprocess, "check_output", corrupt):
        try:
            runpy.run_path("observe.py")
        except ValueError as error:
            if not str(error).startswith(f"both seed {seed}: brief reached mismatch"):
                raise
            print(error)
            return
    raise SystemExit(f"both seed {seed}: accepted extra ID {extra}")


check_rejection(2, "ffffffffffff")
check_rejection(0, "7d6861fde178")
