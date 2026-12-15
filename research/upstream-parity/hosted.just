set positional-arguments

# Run with --working-directory at a clean Vrai checkout and --justfile pointing to this packet.
# The workflow ships in the repair commit. Pin its parent and its complete vendor tree.
pin:
    @test "$(git rev-parse HEAD^1)" = e3207ad129ccabca86371bcf4e7ce5203e8de551
    @test "$(git rev-parse HEAD:spock)" = d3f8d216e2191be0b28fa6747afd3bea564c2d17
    @git diff --no-ext-diff --exit-code HEAD -- spock research/upstream-parity
    @test -z "$(git ls-files -u)"

locked: pin
    cd spock && cargo +1.97 metadata --locked --format-version 1 > /dev/null
    cd spock && cargo +1.97 build --locked -p spock-cli --bin spock
    git diff --no-ext-diff --exit-code HEAD -- spock/Cargo.lock

integrated: locked
    cd spock && cargo +1.97 test --locked --no-fail-fast -p spock-cli --test check_one_memory --test check_suite --test lint --test test_cmd --test trace --test trace_strict --test trace_unchecked --test trace_drive --test replay --test prove
    cd spock && cargo +1.97 test --locked --no-fail-fast -p spock_types -p spock_engine -p spock_check -p spock_report -p spock_trace -p spock_ir
    git diff --no-ext-diff --exit-code HEAD -- spock/Cargo.lock

fixtures: locked
    just --justfile research/upstream-parity/justfile experimental-controls
    SPOCK_VM=0 just --justfile research/upstream-parity/justfile experimental-verify "$PWD/spock/target/debug/spock"
    SPOCK_VM=1 just --justfile research/upstream-parity/justfile experimental-verify "$PWD/spock/target/debug/spock"

solver: pin
    cd spock && cargo +1.97 test --locked -p spock_smt --lib division_and_remainder_keep_checked_min_over_negative_one
    cd spock && cargo +1.97 test --locked -p spock_smt --test audit_soundness_regressions audit2_5_smt_int_rem_and_div_minus_one_no_i64_overflow -- --exact

review3294: pin
    cd spock/cloud && node --test test/check-args.test.mjs
    cd spock/plugins/rubygems/spock-trace && ruby -Ilib test/recorder_delivery_test.rb --seed 42
    cd spock/plugins/rubygems/spock-trace && ruby -Ilib test/recorder_atomicity_test.rb --seed 42

review3302: review3294
    cd spock && cargo +1.97 test --locked -p spock-cli --lib daemon::mesh::check_routing_tests
    cd spock && cargo +1.97 test --locked -p spock-cli --features experimental-diagnostics --lib daemon::mesh::check_routing_tests
