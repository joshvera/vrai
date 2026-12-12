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
