review-render:
    python3 tools/review/review.py render

review-check testbed=(home_directory() / "github/conformance-testbed"):
    python3 tools/review/review.py check --testbed "{{testbed}}"

# F0024 M1. Runs the cache adapter and checker as separate processes.
replay-m1:
    cd spock && cargo +1.97 test --locked -p spock-cli --test replay

# Check the two crates involved in failure capture.
replay-m1-check:
    cd spock && rustfmt --edition 2024 --check --config skip_children=true crates/spock/src/trace.rs crates/spock/src/trace/drive.rs crates/spock/src/trace/package.rs crates/spock/tests/replay.rs crates/spock_types/src/files.rs crates/spock_types/src/lib.rs
    cd spock && cargo +1.97 clippy --locked -p spock-cli -p spock_types --all-targets
    cd spock && cargo +1.97 test --locked -p spock-cli -p spock_types
