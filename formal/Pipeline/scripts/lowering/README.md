# Lowering-check diagnostics (F0020)

Two scratch tools used while widening the lift (`Pipeline/Lowering`). They are not built by
`lake build` and not run in CI. Run them from `formal/Pipeline` after `lake build pipeline`.

- `Explain.lean`: for each IR dump given (`ir_dump.rs` output), if `liftModel` refuses the
  model, prints the smallest IR subexpressions `liftP` refuses, over all actions and functions.
  Aggregate the output to rank the forms that block the most models ("sole causes": models
  where one form is the only refusal).

      lake env lean --run scripts/lowering/Explain.lean /path/to/ir/*.json > explain.txt

- `WhyA.lean`: for one model the lift accepts but `aeqA`/`eqE` rejects, mirrors `aeqA` and
  prints the first failing pair (lifted term, then the typed translator's term) for `next`,
  `init` and each invariant.

      lake env lean --run scripts/lowering/WhyA.lean graphs.jsonl specs/x.spock model ir/specs_x__model.json

Producing the inputs (as `.github/workflows/pipeline.yml` does): copy
`spock/crates/spock_types/examples/ast_dump.rs` to `surface_ast_dump.rs` and
`tools/spock/ir_dump.rs` into the same `examples/` directory, build both examples with
`cargo build --release -p spock_types --example surface_ast_dump --example ir_dump`, run
`surface_ast_dump $(specs) > graphs.jsonl` and `ir_dump IR_DIR $(specs)` from `spock/`, then
restore the examples directory.
