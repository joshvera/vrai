# leap-kernel on vrai's checks

leap a2de301 (github.com/zksecurity/leap), kernel built with `cargo build --release` in kernel/.
lean4export 26cd00e (github.com/leanprover/lean4export) built with Lean 4.37.0 (toolchain file
set to v4.37.0). For each claim `theorem t : X = true := by decide +kernel`:

    lean with `set_option debug.skipKernelTC true` -> X.olean
    LEAN_PATH=...:LEAN/lib/lean lean4export MODULE -- t > t.ndjson
    leap-kernel < t.ndjson            # exit 0 accepts, 1 rejects

vrai's verifyK claims: /tmp/work/bsrc/Bench.lean (imports Pipeline.Paxos, Verify, Search; LEAN_PATH
from `lake env` in formal/Pipeline). Paxos proxy: research/antt-kernel/lean. Coverability:
../reflect/lean. Timing and memory cap: research/antt-kernel/tm.py with `sh -c "exec leap-kernel < f"`.
