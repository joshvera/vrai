# Experimental relational replay

Run `just -f research/relational/justfile replay --experimental` from the root.
Requires Bash, Python 3, Git, sed, just and rustup with Rust 1.97.0.
The local clone must contain the base commit. The recipe fetches the Garage
commit from vrai-lang/vrai if absent. Cargo needs access to the locked crates.

## Clean build on 2026-12-12

The recipe checks out `802c4aa8a66986896d17add3590d3bb488da6c83` in a
temporary clone and builds the locked debug CLI with debug symbols disabled
in a fresh target directory. On x86_64-unknown-linux-gnu, rustc 1.97.0
(2d8144b78 2026-07-07) and cargo 1.97.0 (c980f4866 2026-06-30) produced
`spock 0.15.0 (802c4aa)`. Each model ran separately with one worker and
no result cache. Counts at invariant failure are partial.

## Observations

[PR 215's design](../../docs/research/relational-design.md) specifies both
extractions. In `flow.spock`, lines 1–32 are the prescribed projection of
`joshvera/vrai-demo` at `da4931ad03b810457f62f8916c62d5cfbbe9c7b9`,
`model/sync.spock` lines 1–8 and 17–40, with the trait removed and actions
converted to functions. The remaining lines are the verbatim Pair product.

**Tally** passed own at 400 distinct states. Pair::totals failed at 17.
The three-state witness starts with both stores at [0,0]. B submits 1 on
the left, changing its counts to [0,1] while saved totals stay 0/0. A then
submits 0 to both. A's counts remain 0/0 but the saved totals become 1/0.
The inputs follow from the state changes and merge rules.

**Garage** uses `bucket_ni.spock` at `4e60a795a51060e454cd5b3e53d84778f9bd2594`.
The recipe applies the design's two sed transformations in temporary files.
The tiny group gave five passes and six invariant failures.

| Case | Single | Independent | Lockstep | Purge |
| --- | ---: | ---: | ---: | ---: |
| Local | pass 8 | pass 64 | pass 16 | pass 8 |
| Global | pass 22 | fail 63 | fail 19 | fail 12 |
| BUG | — | fail 43 | fail 13 | fail 9 |

The original two-name global lockstep failed at 55 states. Guarded lockstep
failed at 20 after left VGlobal, left VLocal, right VLocal and joint Create
on n1. Both witnesses ended with AlreadyExists versus Created. Guarded purge
passed at 4 because the right alias stays empty and prevents any joint request.

## Discrepancies

None in the reported small-model verdicts, counts or distinguishing replies.
These are CLI observations for the projected stores only. They establish no
deployment guarantee or Lean theorem.
