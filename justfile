review-render:
    python3 tools/review/review.py render

review-check testbed=(home_directory() / "github/conformance-testbed"):
    python3 tools/review/review.py check --testbed "{{testbed}}"

# Compare the ordinary CLI with a clean base worktree, in both feature configurations.
[private]
diagnostics-m0 base:
    #!/usr/bin/env bash
    set -eo pipefail
    base=$(cd {{quote(base)}} && pwd)
    [[ ! "$base" -ef . ]] || { echo "Supply a separate base worktree" >&2; exit 1; }
    git -C "$base" diff --no-ext-diff --quiet HEAD -- spock
    echo "Comparing against $(git -C "$base" rev-parse HEAD)"
    (cd "$base/spock" && cargo build --locked -p spock-cli --target-dir target)
    cd spock
    tmp=$(mktemp -d)
    trap 'rm -rf "$tmp"' EXIT
    cat > "$tmp/overflow.spock" <<'SPOCK'
    struct State { x: Int }
    impl State {
        action init() -> State { State { x: 0 } }
        action inc(self) -> State { Self { ..self, x: self.x + 1 } }
        fn ok(self) -> Bool { self.x >= 0 }
    }
    model m { init = State::init; next = State::inc; invariants = [State::ok]; }
    SPOCK

    compare() {
        local expected=$1 binary status
        shift
        for binary in "$base/spock/target/debug/spock" target/debug/spock; do
            status=0
            "$binary" "$@" --workers 1 --no-cache >"$tmp/raw" 2>"$tmp/err" || status=$?
            if [[ $status != "$expected" ]]; then
                cat "$tmp/raw" "$tmp/err"
                echo "$binary $* exited $status, expected $expected" >&2
                exit 1
            fi
            # Keep whitespace, key order, values, and the final newline intact.
            sed -E 's/"seconds":[0-9.eE+-]+/"seconds":TIME/g; s/[0-9]+\.[0-9]+ s\)/TIME s)/g' "$tmp/raw" >"$tmp/out"
            if [[ $binary == target/debug/spock ]]; then
                diff -u "$tmp/base.out" "$tmp/out"
                diff -u "$tmp/base.err" "$tmp/err"
            else
                mv "$tmp/out" "$tmp/base.out"
                mv "$tmp/err" "$tmp/base.err"
            fi
        done
        echo "match ($expected) $*"
    }

    # Exercise the public import from a downstream crate in both builds.
    echo 'pub use spock_report::diagnostics::Finding;' > "$tmp/probe.rs"
    for feature in experimental-diagnostics default; do
        echo "$feature"
        flags=()
        if [[ $feature != default ]]; then flags=(--features "$feature"); fi
        cargo build --locked --target-dir target -p spock-cli -p spock_report "${flags[@]}"
        if rustc --edition 2024 --crate-type lib --emit metadata --out-dir "$tmp" \
            -L dependency=target/debug/deps --extern spock_report=target/debug/libspock_report.rlib \
            "$tmp/probe.rs" 2>"$tmp/compiler"; then
            [[ $feature != default ]] || { echo "Default API leaked" >&2; exit 1; }
        else
            [[ $feature == default ]] && grep -q 'error\[E0432\]' "$tmp/compiler" || { cat "$tmp/compiler"; exit 1; }
        fi
        for format in text json; do
            args=()
            if [[ $format == json ]]; then args=(--json); fi
            compare 0 check --model one_proc specs/lost_update.spock "${args[@]}"
            compare 1 check --model two_procs specs/lost_update.spock "${args[@]}"
            compare 12 check --ignore-expect --model two_procs specs/lost_update.spock "${args[@]}"
            compare 15 prove "$tmp/overflow.spock" "${args[@]}"
            compare 150 check "$tmp/missing.spock" "${args[@]}"
        done
    done

# F0024 M1. Runs the cache adapter and checker as separate processes.
replay-m1:
    cd spock && cargo +1.97 test --locked -p spock-cli --test replay

# Check the two crates involved in failure capture.
replay-m1-check:
    cd spock && rustfmt --edition 2024 --check --config skip_children=true crates/spock/build.rs crates/spock/src/trace.rs crates/spock/src/trace/drive.rs crates/spock/src/trace/package.rs crates/spock/tests/replay.rs crates/spock_types/src/files.rs crates/spock_types/src/lib.rs
    cd spock && cargo +1.97 clippy --locked -p spock-cli -p spock_types --all-targets
    cd spock && cargo +1.97 test --locked -p spock-cli -p spock_types

# Verify the published layout outside this workspace, with local versions of sibling crates.
replay-m1-package:
    #!/usr/bin/env bash
    set -eu
    cd spock
    tmp=$(mktemp -d)
    trap 'rm -rf "$tmp"' EXIT
    target=${CARGO_TARGET_DIR:-"$PWD/target"}
    config="$tmp/local.toml"
    echo '[patch.crates-io]' > "$config"
    for crate in crates/spock_*; do
        name=${crate##*/}
        if grep -q "^$name " crates/spock/Cargo.toml; then
            printf '%s = { path = "%s" }\n' "$name" "$PWD/$crate" >> "$config"
        fi
    done
    cargo +1.97 package -p spock-cli --config "$config" --allow-dirty --no-verify --offline --target-dir "$tmp/dist"
    # Cargo archives normalize mtimes. Always rebuild extracted sources when reusing a target.
    tar -xmzf "$tmp"/dist/package/spock-cli-*.crate -C "$tmp"
    pkg=$(echo "$tmp"/spock-cli-*)
    cargo +1.97 build --offline --locked --config "$config" --manifest-path "$pkg/Cargo.toml" --target-dir "$target/standalone"
    REPLAY_TEST_CLI="$target/standalone/debug/spock" REPLAY_TEST_LOCK="$pkg/Cargo.lock" \
        cargo +1.97 test --offline --locked -p spock-cli --test replay relocated_flush_failure_agrees_with_batch

replay-m1-tally model=(home_directory() / "github/vrai-demo/model/sync.spock"):
    cd spock && REPLAY_TALLY_MODEL={{quote(model)}} cargo +1.97 test --locked -p spock-cli --test replay tally_

# F0024 EXPERIMENTAL. Supply the same private directory to both recipes.
replay-m2 target:
    #!/usr/bin/env bash
    set -euo pipefail
    target={{quote(target)}}
    [[ "$target" == /private/tmp/* && ! -L "$target" && -O "$target" && -d "$target" ]]
    cd spock
    rustfmt --edition 2024 --check --config skip_children=true crates/spock/src/trace.rs crates/spock/src/trace/package.rs crates/spock/src/trace/package/{replay.rs,replay/*.rs} crates/spock/tests/replay.rs crates/spock_types/src/{lib,trace}.rs
    cargo +1.97 test --offline --locked -p spock-cli --bin spock --test replay --no-run --target-dir "$target" --message-format=json-render-diagnostics >"$target/build.jsonl"
    for name in spock replay; do
        exe=$(jq -ser --arg name "$name" '[.[] | select(.target.name == $name and .profile.test and .executable) | .executable] | if length == 1 then .[0] else error("expected one test executable") end' "$target/build.jsonl")
        cp "$exe" "$target/$name-tests"
    done
    python="$HOME/.local/share/mise/installs/python/latest/bin/python3"
    echo "c8a41706db062af069cf32b388a29eb2879b810d2d8dd4a5fd5bda3d163132ac  $python" | shasum -a 256 -c -
    export PATH="$(dirname "$python"):$PATH"
    shasum -a 256 "$target/debug/spock" "$target/spock-tests" "$target/replay-tests" | tee "$target/pins"
    shasum -a 256 -c "$target/pins"
    cd crates/spock
    export REPLAY_TEST_CLI="$target/debug/spock"
    unset REPLAY_EVIDENCE REPLAY_TALLY_MODEL REPLAY_TEST_LOCK
    "$target/replay-tests" | tee "$target/replay.log"
    grep -Eq 'test result: ok\. [1-9][0-9]* passed' "$target/replay.log"

# EXPERIMENTAL. Capture, seal and confirm with the same pinned local binary.
# Keep the seal and the independently received ID outside the fixture exports.
replay-m2-positive target:
    #!/usr/bin/env bash
    set -euo pipefail
    target={{quote(target)}}
    shasum -a 256 -c "$target/pins"
    python="$HOME/.local/share/mise/installs/python/latest/bin/python3"
    echo "c8a41706db062af069cf32b388a29eb2879b810d2d8dd4a5fd5bda3d163132ac  $python" | shasum -a 256 -c -
    export PATH="$(dirname "$python"):$PATH" REPLAY_TEST_CLI="$target/debug/spock"
    unset REPLAY_TEST_LOCK
    evidence=$(mktemp -d "$target/positive.XXXXXXXX")
    echo "Evidence $evidence"
    cd spock/crates/spock
    PYTHONOPTIMIZE=2 REPLAY_EVIDENCE="$evidence" "$target/replay-tests" --exact relocated_flush_failure_agrees_with_batch | tee "$evidence/capture.log"
    grep -Fq 'test result: ok. 1 passed' "$evidence/capture.log"
    cd "$evidence"
    id=$(cat id)
    result=0
    "$REPLAY_TEST_CLI" trace experimental-replay sealed --package-id "$id" >confirmation.json || result=$?
    [[ $result == 14 ]]
    jq -e --arg id "$id" '.package_id == $id and .line == 13 and .actual.action == "State::flush" and .actual.args == [] and .actual.state.pending.c != null and (.misses | length) == 1' confirmation.json >/dev/null
    echo "Local checker BLAKE3 $(jq -er .checker.binary sealed/manifest.json)"
    echo "Local package $id -> $result at line 13"

# Historical matrix comparisons use the reviewed #244 checker separately.
replay-m2-controls target before="": (replay-m2-positive target)
    #!/usr/bin/env bash
    set -euo pipefail
    target={{quote(target)}}
    export M2_CLI="$target/debug/spock"
    export M1_CHECKER=/private/tmp/vrai-replay-corruption-2526236/debug/spock
    export M2_REHASH=/private/tmp/replay-rehash-m2-round1 M2_CORRUPTION=/private/tmp/replay-corruption-m2-2526236
    export M2_BACKEND="$HOME/github/vrai/.worktrees/codex/replay-rehash/research/tally-witnesses/backend-867.jsonl"
    export M2_TALLY_MODEL="$HOME/github/vrai-demo/model/sync.spock"
    base="$HOME/github/vrai/.worktrees/review/replay-m1"
    [[ ! "$base" -ef . && $(git -C "$base" rev-parse HEAD) == 25262363550c9493ae3e7e62c82b80d14e227983 ]]
    git -C "$base" diff --no-ext-diff --quiet HEAD -- spock
    shasum -a 256 -c "$target/pins"
    shasum -a 256 -c - <<EOF
    52887403af395e4d58e6e1e09af141c55d0626567e39d1a129e6e5885a3a9e25  $M1_CHECKER
    d78135b2561235f9133cfff01f68a27699ed6db21d71eaa9c821512848ce35e0  $M2_REHASH/ids.json
    c77a4798f1b3adb018cce43dc8fb81348735242d5e4aa64271dfd49ac770dd57  $M2_BACKEND
    a80d02275b3014bfd7214e5394eed9ce05e13fb38cd2c05d8b37733c5d42d7d0  $M2_TALLY_MODEL
    EOF
    unset M2_BASELINE
    tests="$target/spock-tests"
    (cd "$base/spock/crates/spock" && M2_BASELINE=1 "$tests" --ignored --nocapture --test-threads=1 _controls) >"$target/red.log" 2>&1 && exit 1
    grep -E 'cases,|test result:|isolated missing pending ->' "$target/red.log"
    grep -q '0 passed; 4 failed' "$target/red.log"
    for counts in '55 cases, 53 failures' '4 cases, 4 failures' '37 cases, 31 failures' '13 cases, 10 failures'; do
        grep -Fxq "$counts" "$target/red.log"
    done
    grep -q 'repin/init-no-pending -> 14' "$target/red.log"
    grep -q 'isolated missing pending -> 14' "$target/red.log"
    before={{quote(before)}}
    if [[ -n "$before" ]]; then
        [[ ! "$before" -ef . ]]
        shasum -a 256 -c "$before/pin"
        (cd "$before" && M2_CLI="$before/spock-first" "$tests" --ignored --nocapture record_and_gate_controls) >"$target/review-red.log" 2>&1 && exit 1
        grep -Fx '4 cases, 4 failures' "$target/review-red.log"
        [[ $(grep -c -- '-> 14' "$target/review-red.log") == 4 ]]
    fi
    "$tests" --ignored --nocapture --test-threads=1 trace::package::replay::tests | tee "$target/green.log"
    grep -q 'test result: ok. 6 passed' "$target/green.log"
    cd spock/crates/spock
    "$tests" --skip trace::package::replay::tests | tee "$target/unit.log"
    grep -Eq 'test result: ok\. [1-9][0-9]* passed' "$target/unit.log"
    python="$HOME/.local/share/mise/installs/python/latest/bin/python3"
    echo "c8a41706db062af069cf32b388a29eb2879b810d2d8dd4a5fd5bda3d163132ac  $python" | shasum -a 256 -c -
    unset REPLAY_EVIDENCE REPLAY_TEST_LOCK
    export PATH="$(dirname "$python"):$PATH" REPLAY_TEST_CLI="$M2_CLI"
    PYTHONOPTIMIZE=2 REPLAY_TALLY_MODEL="$M2_TALLY_MODEL" "$target/replay-tests" tally_ experimental_replay_is_hidden | tee "$target/demo.log"
    grep -Eq 'test result: ok\. [1-9][0-9]* passed' "$target/demo.log"
