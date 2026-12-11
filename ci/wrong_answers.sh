#!/usr/bin/env bash
# The theater review's wrong answers, answered by spock itself (not only by the Lean pipeline):
#   ci/vacuous/phantom.spock stuck: fairness that is not machine closed is an error (cause
#     `fairness`); toggles and avoids stay ok.
#   ci/range/range_len.spock: `len` counts a range-typed set's values outside the range, and
#     the invariant fails (RFD0001, Ranges; the model expects it).
# Usage: ci/wrong_answers.sh SPOCK_BIN
set -euo pipefail
spock=$(realpath "$1")
cd "$(dirname "$0")/.."
"$spock" check ci/range/range_len.spock
# stuck's error makes spock exit 150; the outcomes below decide.
out=$("$spock" check ci/vacuous/phantom.spock --json --ignore-expect --no-cache || true)
python3 -c '
import json, sys
got = {j["model"]: j["outcome"] for j in map(json.loads, (l for l in sys.argv[1].splitlines() if l.startswith("{")))}
want = {"stuck": ("error", "fairness"), "toggles": ("ok", None), "avoids": ("ok", None)}
bad = [m for m, w in want.items() if (got[m]["kind"], got[m].get("cause")) != w]
for m in want:
    print(m, got[m]["kind"], got[m].get("cause") or "")
sys.exit(1 if bad else 0)
' "$out"
