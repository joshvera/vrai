review-render:
    python3 tools/review/review.py render

ci-concurrency:
    python3 -B -m unittest discover -s ci -p 'test_workflow_env.py'

scope-counts exporter:
    python3 -B docs/research/scope_counts.py {{quote(exporter)}}

approximation-ledger:
    python3 -B docs/research/check_approximation.py
    python3 -B -m unittest discover -s ci -p 'test_approximation_ledger.py'

review-check testbed=(home_directory() / "github/conformance-testbed"):
    python3 tools/review/review.py check --testbed "{{testbed}}"

# Uses pipeline's release Spock, surface_ast_dump, ir_dump and Lean executables.
match-guards-test:
    python3 -B -OO ci/match_guards_test.py

# Keep the opt-in VM separate from the default release binary used by the census.
result-patterns-test:
    cd spock && cargo +1.97 build --release --locked -p spock-cli --features experimental-compat-profile --target-dir target/result-patterns
    python3 -B -OO ci/result_patterns_test.py

# Experimental. List translation-rule mutants without building either implementation.
experimental-rule-list:
    python3 -B ci/rule_mutation.py --experimental

experimental-rule-plan:
    python3 -B ci/rule_mutation.py --experimental --plan

experimental-rule-exclusions:
    python3 -B ci/rule_mutation.py --experimental --exclusions

experimental-rule-controls:
    python3 -B ci/rule_mutation_controls.py

# Hosted only. Rebuild one mutated translator at a time in a disposable checkout.
experimental-rule-mutation shard report:
    python3 -B ci/rule_mutation.py --experimental --shard {{quote(shard)}} --report {{quote(report)}}

# F0023. Use the release ast_dump and ir_dump built by the spock-bins action.
experimental-temporal-search-controls:
    python3 -B ci/temporal_search_test.py -v

experimental-temporal-search output:
    python3 -B ci/temporal_search.py --experimental {{quote(output)}}

temporal-inventory-controls:
    python3 -B ci/temporal_inventory_test.py -v

temporal-inventory-write:
    python3 -B ci/temporal_inventory.py --write

temporal-inventory:
    python3 -B ci/temporal_inventory.py

# Use the release Spock CLI, source ast_dump and pipeline executable.
experimental-temporal-replay:
    python3 -B ci/replay_temporal.py temporal-replay

experimental-temporal-controls:
    python3 -B -m unittest discover -s ci -p 'test_prop_identity.py'
    SPOCK_EXPORT="$PWD/spock/target/release/examples/ast_dump" python3 -B ci/props_test.py

# Experimental. The graph is the source ast_dump export for one bound entry.
experimental-obligations graph model:
    python3 -B ci/obligations.py {{quote(graph)}} {{quote(model)}}

experimental-obligations-recheck graph model saved:
    python3 -B ci/obligations.py {{quote(graph)}} {{quote(model)}} --recheck {{quote(saved)}}

# Uses the release Spock CLI, source ast_dump, walk_dump and pipeline.
experimental-obligations-test:
    python3 -B ci/obligations_test.py

# Uses the release binaries and exporters built by the pipeline workflow.
variant-binder-test:
    python3 -B -OO ci/variant_binder_test.py

# Experimental model fairness on ordinary, unconstrained property checks.
experimental-fairness-views graph model:
    formal/Pipeline/.lake/build/bin/pipeline props --experimental-fairness-views {{quote(graph)}} {{quote(model)}}

experimental-fairness-views-test:
    python3 -B ci/fairness_views_test.py

# Kernel and native search on the same model with opposite initial constraints.
init-constrained-test:
    cd formal/Pipeline && lake build Pipeline.Proofs.ConstrainedRefine

init-constrained-cli:
    cd formal/Pipeline && lake build pipeline

init-constrained-build: init-constrained-cli
    cd formal/Pipeline && lake build Pipeline.Proofs.CertFour Pipeline.Proofs.Ewd998.Live

init-constrained-rust:
    cd spock && cargo +1.97 build --release --locked --bin spock
    cd spock && cargo +1.97 build --release --locked -p spock_types --example ast_dump

# Use the binaries from init-constrained-build and init-constrained-rust or the verdicts workflow.
init-constrained-diff:
    python3 ci/init_test.py

init-constrained-controls:
    python3 ci/test_init.py

init-constrained-pair:
    python3 ci/init_test.py -v Initialization.test_filtered_initial_states

# Replay the #166 timings and the exact boundaries without running a solver.
proof-timing-test:
    #!/usr/bin/env bash
    set -eu
    source ci/rank/timing.sh
    check() {
        local expected=$1 actual=fail
        shift
        if within_proof_budget "$@"; then actual=pass; fi
        [[ $actual == "$expected" ]] || { echo "$*: expected $expected, got $actual" >&2; exit 1; }
    }
    check pass six 6007 4806
    check pass six 3248 3232
    check fail six 6007 3232
    check pass six 5000 0
    check fail six 5001 0
    check pass six 6000 4000
    check fail six 6001 4000
    check pass six 7500 5000
    check fail six 7501 5000
    check fail six 6000 5001
    check fail five 5001 4806
    for invalid in "" -1 0 1.5 1+2 9223372036854775808; do
        check fail six "$invalid" 4806
        check fail five "$invalid" 0
        check fail six 6007 "$invalid"
    done

    # Mutate one field at a time in a proof that qualifies for the timing allowance.
    constraint=State::ring_constraint
    line="ok    specs/ewd998.spock six (proved 1808/1808 obligations; assumed constraints: $constraint; rankings certify State::liveness; agree: true)"
    proved_all "$line" "$constraint"
    for bad in "${line/#ok/FAIL}" "${line/1808\/1808/0\/0}" "${line/1808/1807}" "${line/true/false}"; do
        if proved_all "$bad" "$constraint"; then
            echo "Accepted invalid proof: $bad" >&2
            exit 1
        fi
    done

# Exercise the same progress test with the recommended, reported and CI versions of Z3.
triage-progress:
    #!/usr/bin/env bash
    set -euo pipefail
    cd spock
    tmp=$(mktemp -d)
    trap 'rm -rf "$tmp"' EXIT
    test_name=triage_reports_each_failure_and_every_depth_it_searches
    status=0
    for version in 5.3.3 5.4.2 5.5.0; do
        dir="$tmp/$version"
        python3 -m pip download -q --only-binary=:all: --no-deps -d "$dir" "z3-solver==$version.0"
        python3 -m zipfile -e "$dir"/*.whl "$dir"
        bin="$dir/z3_solver-$version.0.data/data/bin"
        chmod +x "$bin/z3"
        "$bin/z3" --version | grep -F "Z3 version $version "
        if ! PATH="$bin:$PATH" cargo +1.97 test --locked -p spock_smt --test progress -- \
            --exact "$test_name" --format pretty --color never | tee "$dir/result" ||
            ! grep -Fxq "test $test_name ... ok" "$dir/result"; then
            echo "triage progress failed or did not run on Z3 $version" >&2
            status=1
        fi
    done
    exit "$status"

spock-cli-lint:
    cd spock && cargo +1.97 clippy --locked -p spock-cli --bin spock --no-deps -- -D warnings

# Exercise both failing and repaired overflow obligations with the real solver.
diagnostics-publication:
    z3 --version
    cd spock && cargo +1.97 test --locked -p spock-cli --features experimental-diagnostics --test diagnostics
    cd spock && cargo +1.97 test --locked -p spock-cli --features experimental-diagnostics --bin spock suite::report::tests

# Keep separate executables. The first build has no experimental features.
diagnostics-corpus:
    #!/usr/bin/env bash
    set -euo pipefail
    tmp=$(mktemp -d)
    trap 'rm -rf "$tmp"' EXIT
    (
        cd spock
        cargo +1.97 build --locked --profile gate -p spock-cli --bin spock
        cp target/gate/spock "$tmp/ordinary"
        cargo +1.97 build --locked --profile gate -p spock-cli --bin spock --features experimental-diagnostics
    )
    python3 -B ci/diagnostics_corpus.py "$tmp/ordinary" spock/target/gate/spock

# Run the installed extension dependencies against a diagnostics-enabled CLI and VS Code.
diagnostics-vscode:
    #!/usr/bin/env bash
    set -euo pipefail
    : "${SPOCK:?set SPOCK to the absolute path of a diagnostics-enabled spock}"
    cd spock/editors/vscode-spock
    npm test
    tmp=$(mktemp -d)
    trap 'rm -rf "$tmp"' EXIT
    tmp=$(cd "$tmp" && pwd -P)
    run_host() {
        export SPOCK_TEST_MODE="$1"
        shift
        local profile="$tmp/$SPOCK_TEST_MODE"
        export SPOCK_TEST_WORKSPACE="$profile/files"
        mkdir -p "$profile/data/User" "$SPOCK_TEST_WORKSPACE"
        node -e 'process.stdout.write(JSON.stringify({"spock.server.path":process.env.SPOCK,"spock.experimental.check":true}))' > "$profile/data/User/settings.json"
        "${CODE:-code}" --user-data-dir="$profile/data" --extensions-dir="$profile/extensions" \
            --disable-extensions --disable-workspace-trust --skip-welcome --skip-release-notes \
            --extensionDevelopmentPath="$PWD" --extensionTestsPath="$PWD/out/test/extensionHost.js" \
            "$@"
        grep -Fxq ok "$SPOCK_TEST_WORKSPACE/verified"
    }
    run_host folder "$tmp/folder/files"
    run_host standalone

diagnostics-help:
    #!/usr/bin/env bash
    set -euo pipefail
    cd spock
    name=diagnostics_require_the_experimental_feature
    check_help() {
        # Cargo also succeeds when the integration target contains no matching test.
        cargo +1.97 test --locked -p spock-cli --test diagnostics_cli "$@" -- --exact "$name" --format pretty --color never |
            awk -v expected="test $name ... ok" '
                { print }
                $0 == expected { passed = 1 }
                END { if (!passed) { print "Missing test result: " expected > "/dev/stderr"; exit 1 } }
            '
    }
    check_help
    check_help --features experimental-diagnostics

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

# F0024. Compare the cache's actual calls with the failed drive's inputs.
replay-order:
    cd spock && env -u SPOCK_DRIVE_SEED -u SPOCK_DRIVE_DUMP cargo +1.97 test --locked -p spock_trace --test drive_cache --test drive_kvs -- --nocapture
    cd spock && env -u SPOCK_DRIVE_DUMP SPOCK_DRIVE_SEED=0 cargo +1.97 test --locked -p spock_trace --test drive_cache -- --exact recorded_order_keeps_repeated_calls_even_under_a_seed_override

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
    rustfmt --edition 2024 --check --config skip_children=true crates/spock/src/trace.rs crates/spock/src/trace/package.rs crates/spock/src/trace/package/{replay.rs,replay/*.rs} crates/spock/tests/replay.rs crates/spock_types/src/{lib,trace}.rs crates/spock_report/src/json.rs
    cargo +1.97 test --offline --locked -p spock-cli --bin spock --test replay --no-run --target-dir "$target" --message-format=json-render-diagnostics >"$target/build.jsonl"
    for name in spock replay; do
        exe=$(jq -ser --arg name "$name" '[.[] | select(.target.name == $name and .profile.test and .executable) | .executable] | if length == 1 then .[0] else error("expected one test executable") end' "$target/build.jsonl")
        cp "$exe" "$target/$name-tests"
    done
    python="$HOME/.local/share/mise/installs/python/latest/bin/python3"
    echo "c8a41706db062af069cf32b388a29eb2879b810d2d8dd4a5fd5bda3d163132ac  $python" | shasum -a 256 -c -
    export PATH="$(dirname "$python"):$PATH"
    cp "$target/debug/spock" "$target/m2-spock"
    shasum -a 256 "$target/m2-spock" "$target/spock-tests" "$target/replay-tests" | tee "$target/pins"
    shasum -a 256 -c "$target/pins"
    cd crates/spock
    export REPLAY_TEST_CLI="$target/m2-spock"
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
    export PATH="$(dirname "$python"):$PATH" REPLAY_TEST_CLI="$target/m2-spock"
    unset REPLAY_TEST_LOCK
    evidence=$(mktemp -d "$target/positive.XXXXXXXX")
    echo "Evidence $evidence"
    cd spock/crates/spock
    PYTHONOPTIMIZE=2 REPLAY_EVIDENCE="$evidence" "$target/replay-tests" --exact relocated_flush_failure_agrees_with_batch | tee "$evidence/capture.log"
    grep -Fq 'test result: ok. 1 passed' "$evidence/capture.log"
    cd ../../..
    just replay-m2-eof "$target" "$evidence/broken-true" spock/crates/spock/tests/fixtures/replay.py
    cd "$evidence"
    id=$(cat id)
    result=0
    "$REPLAY_TEST_CLI" trace experimental-replay sealed --package-id "$id" >confirmation.json || result=$?
    [[ $result == 14 ]]
    jq -e --arg id "$id" '.package_id == $id and .line == 13 and .actual.action == "State::flush" and .actual.args == [] and .actual.state.pending.c != null and (.misses | length) == 1' confirmation.json >/dev/null
    echo "Local checker BLAKE3 $(jq -er .checker.binary sealed/manifest.json)"
    echo "Local package $id -> $result at line 13"

# The historical checker remains the only checker for the sealed exports.
replay-m2-controls target before="": (replay-m2-positive target)
    #!/usr/bin/env bash
    set -euo pipefail
    target={{quote(target)}}
    export M2_CLI="$target/m2-spock"
    export M1_CHECKER=/private/tmp/vrai-replay-corruption-2526236/debug/spock
    export M2_REHASH=/private/tmp/replay-rehash-m2-round1 M2_CORRUPTION=/private/tmp/replay-corruption-m2-2526236
    export M2_BACKEND="$HOME/github/vrai/.worktrees/codex/replay-rehash/research/tally-witnesses/backend-867.jsonl"
    export M2_TALLY_MODEL="$HOME/github/vrai-demo/model/sync.spock"
    shasum -a 256 -c "$target/pins"
    shasum -a 256 -c - <<EOF
    52887403af395e4d58e6e1e09af141c55d0626567e39d1a129e6e5885a3a9e25  $M1_CHECKER
    d78135b2561235f9133cfff01f68a27699ed6db21d71eaa9c821512848ce35e0  $M2_REHASH/ids.json
    c77a4798f1b3adb018cce43dc8fb81348735242d5e4aa64271dfd49ac770dd57  $M2_BACKEND
    a80d02275b3014bfd7214e5394eed9ce05e13fb38cd2c05d8b37733c5d42d7d0  $M2_TALLY_MODEL
    EOF
    before={{quote(before)}}
    tests="$target/spock-tests"
    if [[ -n "$before" ]]; then
        review="$target/review-base"
        [[ ! "$before" -ef . && ! "$review" -ef . ]]
        [[ $(git -C "$review" rev-parse HEAD) == d7c9b2fc8d6204a2274de223ff2a90780c879465 ]]
        [[ -z $(git -C "$review" status --porcelain) ]]
        round2="$target/round2-base"
        [[ ! "$round2" -ef . && $(git -C "$round2" rev-parse HEAD) == 23be33beb22918cac59170c18544586c60975f68 ]]
        [[ -z $(git -C "$round2" status --porcelain) ]]
        shasum -a 256 -c - <<EOF
    220fe6c19f2596a391527e5ca224834de483da06a68a52fd03632f125245be65  $target/23be33b-spock
    07d562a2b20fed5d9e2506c8eae689f6de054e3e877c43cc39e249a98cf33322  $before/spock-first
    f44c9d901ba284c19ac9757ed98e2b1f5a49eba97721efd0477ff0b64933a00a  $target/d7-spock
    EOF
        regressions() {
            local root=$1 exe=$2 test=$3 count=$4 log="$target/$3.red" status=0
            (cd "$root" && M2_CLI="$exe" "$tests" --ignored --nocapture "$test") >"$log" 2>&1 || status=$?
            [[ $status == 101 ]]
            grep -Fx "$count cases, $count failures" "$log"
            [[ $(grep -c -- '-> 14' "$log") == "$count" ]]
            grep -- '-> 14' "$log"
            "$tests" --ignored --nocapture "$test" | tee "$target/$test.green"
            grep -Fxq "$count cases, 0 failures" "$target/$test.green"
        }
        regressions "$before" "$before/spock-first" record_and_gate_controls 4
        regressions "$review" "$target/d7-spock" malformed_saved_reports 14
        regressions "$round2" "$target/23be33b-spock" impossible_report_steps 7
    fi
    cd spock/crates/spock
    "$tests" --skip trace::package::replay::tests | tee "$target/unit.log"
    grep -Eq 'test result: ok\. [1-9][0-9]* passed' "$target/unit.log"
    python="$HOME/.local/share/mise/installs/python/latest/bin/python3"
    echo "c8a41706db062af069cf32b388a29eb2879b810d2d8dd4a5fd5bda3d163132ac  $python" | shasum -a 256 -c -
    unset REPLAY_EVIDENCE REPLAY_TEST_LOCK
    export PATH="$(dirname "$python"):$PATH" REPLAY_TEST_CLI="$M2_CLI"
    PYTHONOPTIMIZE=2 REPLAY_TALLY_MODEL="$M2_TALLY_MODEL" "$target/replay-tests" tally_ experimental_replay_is_hidden | tee "$target/demo.log"
    grep -Eq 'test result: ok\. [1-9][0-9]* passed' "$target/demo.log"

    cd ../../..
    [[ -f "$target/base.checkout" ]] || { echo "Run replay-m2-base first" >&2; exit 1; }
    base=$(cat "$target/base.checkout")
    [[ ! "$base" -ef . && $(git -C "$base" rev-parse HEAD) == 5ab159906da5a0e3af2af4837f1da63cc46d9ed7 ]]
    [[ -z $(git -C "$base" status --porcelain) ]]
    export M2_BATCH_BASE="$target/base-spock"
    shasum -a 256 -c "$target/base.pin"
    [[ $("$M2_BATCH_BASE" --version) == *"($(git -C "$base" rev-parse --short HEAD))" ]]
    cd "$base/spock/crates/spock"
    evidence=$(mktemp -d "$target/base-evidence.XXXXXXXX")
    PYTHONOPTIMIZE=2 REPLAY_TEST_CLI="$M2_BATCH_BASE" REPLAY_TEST_LOCK="$base/spock/Cargo.lock" REPLAY_EVIDENCE="$evidence" "$target/replay-tests" --exact relocated_flush_failure_agrees_with_batch | tee "$evidence/capture.log"
    grep -Fq 'test result: ok. 1 passed' "$evidence/capture.log"
    id=$(cat "$evidence/id")
    status=0
    "$M2_BATCH_BASE" trace experimental-replay "$evidence/sealed" --package-id "$id" 2>"$evidence/base.error" || status=$?
    [[ $status == 2 ]]
    grep -F "unexpected argument '--package-id'" "$evidence/base.error"
    replay() {
        local expected=$1 reason=$2 status=0
        shift 2
        "$M2_CLI" trace experimental-replay "$evidence/sealed" "$@" >"$evidence/out" 2>"$evidence/err" || status=$?
        echo "base seal $id $reason -> $status"
        [[ $status == "$expected" ]]
        if [[ $expected == 14 ]]; then
            jq -e --arg id "$id" '.package_id == $id and .line == 13' "$evidence/out" >/dev/null
        else
            [[ ! -s "$evidence/out" ]]
            grep -Fq "$reason" "$evidence/err"
        fi
    }
    replay 14 confirmed --checker "$M2_BATCH_BASE" --package-id "$id"
    replay 150 "missing original" --checker "$M2_BATCH_BASE"
    replay 150 "ID mismatch" --checker "$M2_BATCH_BASE" --package-id "$(printf '%064d' 0)"
    replay 150 "binary mismatch" --checker "$M2_CLI" --package-id "$id"
    "$tests" --ignored --nocapture --test-threads=1 trace::package::replay::tests | tee "$target/green.log"
    grep -q 'test result: ok. 9 passed' "$target/green.log"
    for pair in 150:10 0:15 14:48; do
        status=${pair%:*}
        count=$(grep -c "base batch .* -> $status$" "$target/green.log")
        echo "M1 batch $status: $count"
        [[ $count == "${pair#*:}" ]]
    done

# Build the actual implementation base before replay-m2 reuses debug/spock.
replay-m2-base target base:
    #!/usr/bin/env bash
    set -euo pipefail
    target={{quote(target)}}
    base={{quote(base)}}
    [[ "$target" == /private/tmp/* && ! -L "$target" && -O "$target" && -d "$target" ]]
    [[ ! "$base" -ef . ]]
    cd "$base"
    check_base() {
        [[ $(git rev-parse HEAD) == 5ab159906da5a0e3af2af4837f1da63cc46d9ed7 ]]
        [[ -z $(git status --porcelain) ]]
    }
    check_base
    # Isolate Cargo fingerprints, including build.rs which embeds the checkout path.
    unset CARGO_ENCODED_RUSTFLAGS
    export RUSTFLAGS="--remap-path-prefix=$PWD=/replay-m1-base"
    (cd spock && cargo +1.97 build --offline --locked --target-dir "$target" -p spock-cli --bin spock)
    check_base
    cp "$target/debug/spock" "$target/base-spock"
    shasum -a 256 "$target/base-spock" | tee "$target/base.pin"
    shasum -a 256 -c "$target/base.pin"
    "$target/base-spock" --version | tee "$target/base.version"
    [[ $(cat "$target/base.version") == *"($(git rev-parse --short HEAD))" ]] || {
        echo "Base executable version does not match the clean checkout" >&2
        exit 1
    }
    pwd -P >"$target/base.checkout"

# Replay a real checker transcript with and without a second terminal record.
replay-m2-eof target transcript adapter:
    #!/usr/bin/env bash
    set -euo pipefail
    python="$HOME/.local/share/mise/installs/python/latest/bin/python3"
    echo "c8a41706db062af069cf32b388a29eb2879b810d2d8dd4a5fd5bda3d163132ac  $python" | shasum -a 256 -c -
    dir=$(mktemp -d {{quote(target)}}/eof.XXXXXXXX)
    cp {{quote(adapter)}} "$dir/adapter.py"
    cp {{quote(transcript)}}/{requests.jsonl,received.json} "$dir"
    cd "$dir"
    mv received.json expected
    mv requests.jsonl transcript
    tail -n 1 transcript | cmp - expected
    jq -e '.done.failure == "conformance"' expected >/dev/null
    result=0
    "$python" -OO adapter.py broken <transcript >/dev/null || result=$?
    [[ $result == 14 ]]
    cmp expected received.json
    mv received.json single
    cat transcript single >trailing
    result=0
    "$python" -OO adapter.py broken <trailing >/dev/null 2>error || result=$?
    echo "optimized adapter: single -> 14, trailing -> $result, receipt=$([[ -e received.json ]] && echo yes || echo no)"
    [[ $result == 1 && ! -e received.json ]]
    grep -Fx 'RuntimeError: output after done' error

# Check that README code blocks match their source files and real spock output.
readme-check spock="spock/target/release/spock":
    python3 tools/readme/check.py --spock {{spock}}

# Read pinned trees only. Pass "detail" for per-path and per-commit evidence.
upstream-inventory mode="summary":
    python3 research/upstream-inventory/inventory.py {{quote(mode)}}

upstream-inventory-test:
    python3 -B research/upstream-inventory/test_releases.py

lower70-test:
    GIT_NO_REPLACE_OBJECTS=1 python3 -B -m unittest discover -s research/lower70

lower70-perf:
    #!/usr/bin/env bash
    set -euo pipefail
    [[ "${LOWER70_RUNNER:-}" == github-hosted && "$RUNNER_OS" == Linux ]]
    mkdir lower70-results
    # Limit all descendants together, including parallel rustc processes.
    sudo systemd-run --scope --quiet -p MemoryMax=14G -p MemorySwapMax=0 \
        sudo -u "$(id -un)" env PATH="$PATH" GIT_NO_REPLACE_OBJECTS=1 python3 -B research/lower70/measure.py

discipline-corpus-test:
    python3 -B ci/discipline_corpus_test.py

# Run after the discipline workflow's checker build and original IR mutant suite.
discipline-corpus: discipline-corpus-test
    #!/usr/bin/env bash
    set -euo pipefail
    grep -Fx '42/42 as expected' discipline-controls.log
    mkdir -p discipline/corpus
    cd spock
    log=../discipline/corpus/rust-controls.log
    cargo +1.97 test --locked -p spock_types --lib effects::cases:: | tee "$log"
    cargo +1.97 test --locked -p spock_types --test traits --test effects | tee -a "$log"
    for test in effects::cases::each_half_decides_each_case_as_pinned \
        commit_rule_closes_interprocedural_one_of_and_partial_trait_loopholes \
        spell_effects_rewrites_effects_and_keeps_pure_traits \
        only_explicit_conversion_opts_plain_traits_into_operation_tracing; do
        grep -Fx "test $test ... ok" "$log"
    done
    cargo +1.97 build --locked --release -p spock_types --example ast_dump
    cargo +1.97 build --locked --release --bin spock
    python3 -B ../ci/discipline_corpus.py ../discipline/corpus

# Fresh isolated checkouts and binaries for the F0014 migration audit.
effect-optin-build work candidate="HEAD":
    GIT_NO_REPLACE_OBJECTS=1 PYTHONOPTIMIZE=2 python3 -B tools/effect_optin/build.py {{quote(work)}} {{quote(candidate)}}

# Use the two isolated checkouts created by effect-optin-build.
effect-optin-reduce work:
    cd {{quote(absolute_path(work))}}/head/spock && GIT_NO_REPLACE_OBJECTS=1 PYTHONOPTIMIZE=2 python3 -B {{quote(justfile_directory())}}/spock/redteam/engine/effects_reduce_diff.py --base-root ../../base/spock --base ../../base/spock/target/gate/spock --spock target/gate/spock --timeout 180

# Compare all migration exports and exercise real negative controls.
effect-optin-compare work:
    GIT_NO_REPLACE_OBJECTS=1 PYTHONOPTIMIZE=2 python3 -Bu tools/effect_optin/compare.py {{quote(work)}} {{quote(work / "audit")}}
    GIT_NO_REPLACE_OBJECTS=1 PYTHONOPTIMIZE=2 python3 -Bu tools/effect_optin/controls.py {{quote(work)}} {{quote(work / "audit")}}

# Run the complete pinned F0014 opt-in comparison in a new directory.
effect-optin work candidate="HEAD": (effect-optin-build work candidate) (effect-optin-compare work) (effect-optin-reduce work)

# Experimental #248. Run only in a fresh hosted checkout.
[private]
fragment-ci:
    #!/usr/bin/env bash
    set -euo pipefail
    : "${RUNNER_TEMP:?requires a fresh hosted runner}"
    test ! -e spock/target
    test ! -e formal/Pipeline/.lake
    git diff --no-ext-diff --exit-code HEAD
    exporter="$PWD/spock/target/release/examples/surface_ast_dump"
    (
        cd spock
        # pipeline.yml builds this example from the checked-in ast_dump.rs.
        cmp crates/spock_types/examples/{ast_dump,surface_ast_dump}.rs
        cargo +1.97 build --locked --release -p spock_types --example surface_ast_dump
    )
    test -x "$exporter"
    git diff --no-ext-diff --exit-code HEAD
    sha256sum "$exporter" > "$RUNNER_TEMP/exporter.sha256"
    read -r digest _ < "$RUNNER_TEMP/exporter.sha256"
    printf 'source=%s surface_ast_dump SHA256=%s\n' "$SOURCE" "$digest"
    log="$RUNNER_TEMP/fragment.log"
    (cd formal/Pipeline && just experimental-fragment "$exporter" complete) 2>&1 | tee "$log"
    python3 ci/fragment.py "$log" "$exporter"
    (cd formal/Pipeline && lake env lean --version && just whole-model-refusals "$exporter" "$RUNNER_TEMP/refusals.jsonl")
    test "$(wc -l < "$RUNNER_TEMP/refusals.jsonl")" -eq 264
    sha256sum -c "$RUNNER_TEMP/exporter.sha256"
    git diff --no-ext-diff --exit-code HEAD

# Experimental F0024 proof boundary. Commit the manifest before repair.
experimental-spec-freeze package module +targets:
    python3 -B ci/spec_freeze.py --experimental record {{quote(package)}} {{quote(module)}} {{quote(targets)}}

experimental-spec-check:
    python3 -B ci/spec_freeze.py --experimental check

experimental-spec-ci base subject:
    python3 -B ci/spec_freeze.py --experimental ci {{quote(base)}} {{quote(subject)}}

experimental-spec-isolation-controls:
    python3 -B ci/spec_freeze_isolation_controls.py

experimental-spec-controls:
    python3 -B ci/spec_freeze_controls.py

# The experimental evidence contract (docs/evidence-contract.md): unit tests, the doctests
# that pin accepted certificates as never deserializable, and the strict CLI controls. The
# spock workflow's test step runs the same commands.
evidence-test:
    cd spock && cargo +1.97 test --locked -p spock_report --features experimental-evidence
    cd spock && cargo +1.97 test --locked -p spock-cli --features experimental-certified-run --bin spock certified_strict
    cd spock && cargo +1.97 test --locked -p spock-cli --features experimental-certified-run --test certified_strict

# Legacy guard coverage and the experimental refusal baseline (#418).
negated-guards-test:
    cd spock && SPOCK_CORPUS="$(find specs examples -name '*.spock' | sort)" cargo test --locked -p spock_engine --test negated_guards -- --include-ignored --nocapture

# Generated cases and whole-action refusal replay through the CLI (#541).
negated-guards-cli-test:
    cd spock && cargo test --locked -p spock-cli --test check negated_guards::

# Hosted engine-perf checks out both revisions independently of the measurement code.
paired-engine-perf:
    #!/usr/bin/env bash
    set -euo pipefail
    PYTHONPATH=spock/bench/effects:spock/bench/perf python3 -B -m unittest discover -s ci -p paired_perf_test.py
    mkdir paired-results
    [[ "$(git -C before rev-parse HEAD)" == "$BASE" ]]
    [[ "$(git -C after rev-parse HEAD)" == "$HEAD_SHA" ]]
    {
        echo "driver=$GITHUB_SHA base=$BASE head=$HEAD_SHA backend=$BACKEND repeats=$REPEATS"
        echo "runner=ubuntu-24.04 memory=12g cache=none"
        rustc +1.97 -Vv
        python3 --version
        grep -m1 'model name' /proc/cpuinfo
    } | tee paired-results/environment.txt
    for side in before after; do
        (cd "$side/spock" && cargo +1.97 build --release --locked -p spock-cli)
        sha256sum "$side/spock/target/release/spock" | tee -a paired-results/environment.txt
    done
    out="$PWD/paired-results"
    base="$PWD/before/spock/target/release/spock"
    head="$PWD/after/spock/target/release/spock"
    cd spock
    vm=""
    if [[ $BACKEND == vm ]]; then vm=",SPOCK_VM=1"; fi
    python3 -B bench/perf/perf.py --models bench/perf/models.txt --workers 1 --repeats "$REPEATS" \
        --engine "base=$base$vm" --engine "new=$head$vm" --out "$out/perf.json" --table | tee "$out/perf.md"
    PYTHONPATH=bench/effects python3 -B ../ci/paired_perf.py "$base" "$head" "$out"
    python3 -B bench/perf/perf.py --models bench/perf/models.txt --workers 1 \
        --engine "base=$base$vm" --engine "new=$head$vm" --load "$out/perf.json" --check

# F0027 reachable goal and fixed-budget flat cover baseline
history-flat:
    cd spock && cargo +1.97 test --locked -p spock_engine --test history -- --nocapture

# F0027 M1. Run the pinned effect verdicts on both sides of the ghost feature gate.
history-carriers:
    cd spock && cargo +1.97 test --locked -p spock_types --test ghost_carriers --test effects --test traits
    cd spock && cargo +1.97 test --locked -p spock_types --lib effects::cases::
    cd spock && cargo +1.97 test --locked -p spock_types --features experimental-ghost-carriers --lib effects::cases::
    cd spock && cargo +1.97 test --locked -p spock_types --features experimental-ghost-carriers --test ghost_carriers
    cd spock && cargo +1.97 test --locked -p spock_check --features experimental-ghost-carriers,experimental-upstream --test ghost --test ghost_carriers
    cd spock && SPOCK_VM=1 cargo +1.97 test --locked -p spock_check --features experimental-ghost-carriers --test ghost_carriers
    cd spock && cargo +1.97 test --locked -p spock_engine --test effects --test traits

# P0. Each experimental flag admits only its own syntax, alone and combined.
admission-test:
    cd spock && cargo +1.97 test --locked -p spock_types --test admission
    cd spock && cargo +1.97 test --locked -p spock_types --features experimental-ghost-carriers --test admission
    cd spock && cargo +1.97 test --locked -p spock_types --features experimental-struct-lets --test admission
    cd spock && cargo +1.97 test --locked -p spock_types --features experimental-upstream --test admission
    cd spock && cargo +1.97 test --locked -p spock_types --features experimental-ghost-carriers,experimental-upstream --test admission
    cd spock && cargo +1.97 test --locked -p spock_engine --test admission
    cd spock && cargo +1.97 test --locked -p spock_engine --features experimental-history-goals --test admission
    cd spock && cargo +1.97 test --locked -p spock-cli --features experimental-compat-profile --test compat_profile

# F0027 M2. Resolve ghost reads and pin legacy program serialization.
history-goals-test:
    cd spock && cargo +1.97 test --locked -p spock_types --test history_goals
    cd spock && cargo +1.97 test --locked -p spock_types --features experimental-ghost-carriers --test history_goals --test traits
    cd spock && cargo +1.97 test --locked -p spock_ir
    cd spock && cargo +1.97 test --locked -p spock_check --test cache
    cd spock && cargo +1.97 test --locked -p spock_engine --lib past::

# F0027 M3. Check the ladder and legacy cover families on the same engine.
history-ladder:
    cd spock && cargo +1.97 test --locked -p spock_engine --doc cover::Family
    cd spock && SPOCK_FLAT=1 cargo +1.97 test --locked -p spock_engine --features experimental-history-goals --test history -- --nocapture
    cd spock && SPOCK_VM=1 SPOCK_PACK=0 SPOCK_FLAT=0 cargo +1.97 test --locked -p spock_engine --features experimental-history-goals --test history ladder::
    cd spock && cargo +1.97 test --locked -p spock_engine --features experimental-history-goals --lib history::tests
    cd spock && cargo +1.97 test --locked -p spock_engine --features experimental-history-goals --test reduction_overflow
    cd spock && cargo +1.97 test --locked -p spock_engine --test cover

history-cases:
    cd spock && cargo +1.97 test --locked -p spock-cli --features experimental-history-goals --bin spock cases::tests

# F0027 M4. Exercise the experimental CLI and the ordinary coverage controls.
history-cli:
    cd spock && cargo +1.97 test --locked -p spock-cli --features experimental-history-goals --test history -- --nocapture
    cd spock && cargo +1.97 test --locked -p spock-cli --features experimental-history-goals --test check
    cd spock && cargo +1.97 test --locked -p spock-cli --test check

# Dispatch the checked-in workflow on a pushed branch. All builds run on GitHub.
pipeline-run branch:
    gh workflow run pipeline.yml --ref {{quote(branch)}}

# Report elapsed seconds. Wall time includes queueing between jobs.
pipeline-times run:
    #!/usr/bin/env bash
    set -euo pipefail
    gh run view {{quote(run)}} --json url,headSha,createdAt,updatedAt,status,conclusion,jobs --jq '
      def row($name; $start; $end):
        [$name, .conclusion, (if .conclusion == "skipped" then "-" elif .status == "completed" then
          (($end | fromdateiso8601) - ($start | fromdateiso8601)) else .status end)] | @tsv;
      .url, .headSha, (.jobs[] | row(.name; .startedAt; .completedAt)),
      row("wall"; .createdAt; .updatedAt)'
    gh api 'repos/{owner}/{repo}/actions/runs/'{{quote(run)}}'/artifacts' --jq '[.artifacts[].name]'

# Hosted build step seconds, cache outcomes, workspace recompiles and Lake timings.
pipeline-build-times run:
    #!/usr/bin/env bash
    set -euo pipefail
    job=$(gh run view {{quote(run)}} --json jobs --jq '.jobs[] | select(.name == "build") | .databaseId')
    test -n "$job"
    gh api "repos/{owner}/{repo}/actions/jobs/$job" --jq '
      .html_url, (.steps[] | [.name, .conclusion, (if .conclusion == "skipped" then "-"
        else ((.completed_at | fromdateiso8601) - (.started_at | fromdateiso8601)) end)] | @tsv)'
    gh api --allow-escape-sequences "repos/{owner}/{repo}/actions/jobs/$job/logs" |
      LC_ALL=C tr -cd '\11\12\15\40-\176' |
      grep -E 'Cache (not found|restored from key|saved with key|hit for)|Compiling spock[-_]|Finished .*release|info: downloading|\] (Built|Building|Failed) |Build completed|error: .*\.lean:|Z spock [0-9]|(spock|walk_dump): OK'

# Diff each original step in its original shell and working directory, ignoring job order.
[positional-arguments]
pipeline-diff base:
    #!/usr/bin/env python3
    import difflib, json, re, subprocess, sys
    from collections import Counter
    from pathlib import Path

    path = ".github/workflows/pipeline.yml"
    def steps(text):
        parser = 'puts JSON.generate(YAML.safe_load(STDIN.read, aliases: true)["jobs"])'
        jobs = json.loads(subprocess.check_output(["ruby", "-ryaml", "-rjson", "-e", parser], input=text))
        result = []
        for job in jobs.values():
            for step in job.get("steps", []):
                if "run" not in step:
                    continue
                # Compare relocated release builds separately from their original check.
                builds = re.match(r"(?:\(cd spock && cargo [^\n]+\)\n)+", step["run"])
                if builds:
                    result.append(dict(step, name="release builds", run=builds.group()))
                    step = dict(step, run=step["run"][builds.end():])
                if step["run"]:
                    result.append(step)
        return result

    original = subprocess.check_output(["git", "show", sys.argv[1] + ":" + path])
    current = Path(path).read_bytes()
    before, after = steps(original), steps(current)

    def lines(items):
        return json.dumps(items, sort_keys=True, indent=2).splitlines(True)

    failed = False
    for step in before:
        if step in after:
            after.remove(step)
            continue
        key = step.get("name", step.get("id"))
        matches = [s for s in after if s.get("name", s.get("id")) == key]
        print("".join(difflib.unified_diff(lines([step]), lines(matches), sys.argv[1], path)))
        failed = True
    if failed:
        sys.exit(1)
    print(f"{len(before)} matching shell steps, including relocated release builds")
    subprocess.run(["git", "diff", "--no-ext-diff", "--exit-code", sys.argv[1], "--",
                    ".github/actions/pipeline-build", ".github/actions/lean"], check=True)

    # Compare full ShellCheck diagnostics without the workflow line offsets.
    def lint(text):
        result = subprocess.run(["actionlint", "-oneline", "-"], input=text, stdout=subprocess.PIPE)
        if result.returncode and not result.stdout:
            result.check_returncode()
        return Counter(line.split(":", 3)[-1] for line in result.stdout.decode().splitlines())

    added = lint(current) - lint(original)
    if added:
        sys.exit("\n".join(added.elements()))
    print("No new actionlint or ShellCheck diagnostics")

# F0019, with the pipeline and release binaries built by the pipeline job.
map-literal-test:
    python3 -B -OO ci/map_literal_test.py

pipeline-check:
    actionlint -shellcheck='' .github/workflows/pipeline.yml
    python3 -B -m unittest discover -s ci -p 'test_pipeline.py'
    python3 -B -m unittest discover -s ci -p 'test_workflow_env.py'
    python3 -B -m unittest discover -s ci -p 'test_memo.py'
    python3 -B -m unittest discover -s ci -p 'test_release_evidence.py'

# Replay #458 without running a search. The gate uses the six frozen reports.
experimental-d3-exclusions:
    python3 -B -m unittest discover -s ci -p 'test_d3_unsupported.py' -v

# Hosted replay of all 24 original exit/report pairs against the original and current drivers.
experimental-d3-archive:
    #!/usr/bin/env bash
    set -euo pipefail
    export D3_ARCHIVE="$PWD/archives"
    test_case=ci.test_d3_unsupported.Unsupported.test_six_refusals_earn_no_matches
    if PYTHONPATH="$PWD/original/ci" python3 -B -m unittest "$test_case" > original.log 2>&1; then
        echo "The original driver unexpectedly accepted the exclusions"
        exit 1
    fi
    grep -F 'AssertionError: 1 != 0' original.log
    grep -F 'unexpected model or incomplete check (exit 150)' original.log
    just experimental-d3-exclusions

# The clean and deliberately broken builds share only a disposable workspace.
symmetry-verdict:
    #!/usr/bin/env bash
    set -euo pipefail
    root=$PWD
    scratch=$(mktemp -d)
    trap 'rm -rf "$scratch"' EXIT
    git archive HEAD spock | tar -x -C "$scratch"
    cd "$scratch/spock"
    export CARGO_PROFILE_TEST_DEBUG=0 CARGO_PROFILE_DEV_DEBUG=0
    check=(cargo +1.97 test --locked -p spock_engine --test symmetry_verdict --config 'profile.dev.package."*".opt-level=0')
    "${check[@]}" -- --nocapture | tee ../clean.log
    grep -F 'test result: ok. 2 passed;' ../clean.log

    # Make all one-slot states share a key. Only the specific false pass counts.
    sym=crates/spock_engine/src/symmetry.rs
    cp "$sym" ../original.rs
    sed '/if self.cache_entries > CACHE_MAX {/i\
            if state.len() == 1 { self.best.clear(); self.best.push(Word::int(0)); return &self.best; }
    ' ../original.rs > "$sym"
    rc=0
    "${check[@]}" open_door -- --exact --nocapture > ../red.log 2>&1 || rc=$?
    cat ../red.log
    test "$rc" = 101
    grep -F 'open_door: reduced Safe, exhaustive OverCapacity(3)' ../red.log
    cp ../original.rs "$sym"

    cd "$scratch"
    pilot="$root"
    # Until #479 lands, apply only its test hooks to this revision in scratch.
    if [[ ! -f spock/crates/spock_engine/src/search/keep_bridge.rs ]]; then
        pilot="$root/bridge"
        git -C "$pilot" diff --no-ext-diff 6c73e604976c1d5ab7ab63bd2adb9a96496f4f82 HEAD -- spock/crates/spock_engine | git apply -
    fi
    PYTHONPATH="$pilot/research/vrai-symmetry" python3 -B "$root/ci/symmetry_verdict.py"

# Experimental #551. The input directory must be fresh. Keep the generated
# sources, graphs and individual observations together for reproduction.
experimental-specialization-prepare out spock dump start="0" count="0":
    python3 -B ci/fuzz/specialization.py prepare {{quote(out)}} {{quote(spock)}} {{quote(dump)}} --start {{quote(start)}} --count {{quote(count)}}

experimental-specialization-check out *flags:
    python3 -B ci/fuzz/specialization.py check {{quote(out)}} {{flags}}

# Both hosted callers already have pipeline’s imports and the spock-bins exporter.
experimental-specialization-hosted baseline out start="0" count="0":
    #!/usr/bin/env bash
    set -euo pipefail
    test "${GITHUB_ACTIONS:-}" = true
    just fuzz-test
    modules=$(cd formal/Pipeline && lake env python3 -c 'import os; print(os.pathsep.join(map(os.path.abspath, os.environ["LEAN_PATH"].split(os.pathsep))))')
    just experimental-specialization-prepare {{quote(out)}} spock/target/release/spock spock/target/release/examples/ast_dump {{quote(start)}} {{quote(count)}}
    just experimental-specialization-lean {{quote(baseline)}} {{quote(out)}} "$modules" hosted
    just experimental-specialization-check {{quote(out)}}

# Supply the pinned F0029 module sources, an absolute prepared directory,
# the production Lean module path and the lane_lean.py path on a lane.
experimental-specialization-lean baseline out modules runner:
    #!/usr/bin/env bash
    set -euo pipefail
    out={{quote(out)}}
    runner={{quote(runner)}}
    baseline={{quote(baseline)}}
    [[ "$out" = /* && -s "$out/inputs.jsonl" ]]
    src="$PWD/formal/experimental/independence"
    version=$(cat formal/Pipeline/lean-toolchain)
    lean="$HOME/.elan/toolchains/leanprover--lean4---${version##*:}/bin/lean"
    lib="$out/lib"
    mkdir "$lib"
    path="$lib":{{quote(modules)}}
    compile() {
        if [[ "$runner" = hosted && "${GITHUB_ACTIONS:-}" = true ]]; then
            LEAN_PATH="$path" "$lean" -j1 -M16384 "$@"
        else
            [[ "$runner" = /*/delivery-v2/lane_lean.py ]]
            python3 -B "$runner" --lean-path "$path" "$lean" -j1 -M16384 "$@"
        fi
    }
    (
        cd "$baseline"
        for m in Source Assignment Elaboration Base Rows Extension Slice SliceProof Raw Producer Production Provider Callable CallableControls Specialization; do
            compile -o "$lib/$m.olean" "$m.lean"
        done
    )
    (cd "$src" && compile -DwarningAsError=true Suffix.lean && compile -DwarningAsError=true -o "$lib/Observe.olean" Observe.lean)
    for side in Original Shared Drop Move; do
        mkdir "$out/$side"
        cp "$src/$side.lean" "$out/$side/"
        (cd "$out/$side" && compile -DwarningAsError=true -o "$side.olean" "$side.lean")
    done

# Differential fuzzer unit tests (#440 support): generator determinism and coverage, shrinker. No Lean.
fuzz-test:
    python3 -B ci/fuzz/test_fuzz.py
    python3 -B ci/fuzz/test_specialization.py

# Differential fuzzer (ci/fuzz): seeded spock programs through spock's checker, the Lean checker
# and translator, spock's IR and verdicts. Needs spock's examples and the Lean executables built;
# long campaigns run in hosted CI (`gh workflow run pipeline.yml -f only_fuzz=true`).
# usage: just fuzz 1:200 [extra fuzz.py run arguments]
fuzz seeds="1:200" *args:
    python3 -B ci/fuzz/fuzz.py --bin-dir spock/target/release run --seeds {{seeds}} --out work-fuzz --shrink {{args}}

# Classify one program, or minimise a disagreement: `just fuzz-one x.spock`, `just fuzz-shrink x.spock`.
fuzz-one file:
    python3 -B ci/fuzz/fuzz.py --bin-dir spock/target/release one {{quote(file)}}

fuzz-shrink file:
    python3 -B ci/fuzz/fuzz.py --bin-dir spock/target/release shrink {{quote(file)}}
