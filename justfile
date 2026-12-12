review-render:
    python3 tools/review/review.py render

review-check testbed=(home_directory() / "github/conformance-testbed"):
    python3 tools/review/review.py check --testbed "{{testbed}}"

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
