# F0024 experimental rehashed replay fixtures

All 23 edits changed the package ID. With replacement IDs, 22 edits pass
both the payload and model graph digest comparisons. Even the fully repaired
import reproduces the original batch failure. Identifying the original model
in that case needs independent evidence. Josh's external-ID decision remains open.

Base is local origin/main at 0ffa094d031ed87c2cc3c6c9d4ec619a3c4a773d.
The cache control in ../replay-corruption/sealed matches #244 at
7f73a7b25a890dbe92d46a798d44fb3f4524b0e9 byte for byte. The matrix at
08eed7324fb24ed559e59ba23d3a8bfbf11b1636 supplies the cases. The three
witness edits adapt its Tally tests to this cache report.

## Experimental use

Run in this directory on the original Mac. The justfile pins Python, rustc
1.97 and the existing M1 BLAKE3 library by SHA-256. It builds a stdin hash
helper in a private temporary directory. fixtures.py pins that executable
and the reused M1 2526236 checker before use. No Cargo build or live drive.

- `just experimental-export DEST` creates a new directory with 24 standalone
  packages and a sibling ids.json matching the committed inventory.
- `just experimental-verify DEST` checks the complete named file bytes,
  IDs, payload maps and model graphs. Only import-stale expects a graph mismatch.
- `just experimental` verifies a disposable export and runs ordinary M1
  batch on each decoded trace with hook and max states 4567.
- `just experimental-regression` tests an empty export, a changed inventory
  and a substituted manifest in each case, then verifies the restored export.

Use ids.json's original field for the original-ID experiment and computed[name]
for a separate replacement-ID experiment. Keep both outside the package.
The independently recorded original BLAKE3 of the exact manifest is
`21e8aed02535b35faacb25950b1df1008941006f53f0a30b0a4ad310d6d99cf4`.
The inventory is test data and grants no trust. The graph follows M1
package.rs for these fixed paths, hashing entry, sorted model path/digest
pairs and ordered imports. This exercise does not resolve imports anew.

## Observed M1 results and proposed M2 comparisons

Batch consumes only model and trace. All eleven exits of 14 reproduced the
control outcome at line 13 with no unchecked fields. Three disagreed with
their own saved outcome. M2 comparisons below are predictions.

| Package and sole edit before digest repair | Batch exit | Relevant M2 comparison |
| --- | --- | --- |
| control, unchanged | 14 | Original ID matches |
| seed or done-seed, change only the named seed from 3 to 4 | 14 | Manifest and done seeds must agree |
| terminal, checker_exit 14 to 0 | 14 | Receipt disagrees with adapter and batch |
| order, swap first two put inputs | 14 | Compare arguments in sequence against trace lines 2 and 3 |
| duplicate, repeat done seed 3 verbatim | 14 | Reject repeated keys before decoding collapses them |
| import-stale, shared.spock B 1 to 2, update file digest only | 14 | Graph differs |
| import, same change with graph repaired | 14 | Hook does not use B. Independent identity needed |
| prefix-00, empty trace | 150 | Batch reports “the trace has no states” |
| prefix-01 through prefix-11 and truncated, retain 1 through 12 rows | 0 | All match. Twelve inputs require 13 rows including final flush |
| missing, repeated, short | 14 | Compare the full witness. Respectively delete the sole miss, duplicate it or drop its pending difference |

With Python -OO the initial unguarded regression failed with “accepted wrong
case set”, then “accepted control: wrong bytes” after adding the case count
guard. A byte check caught “missing: edited bytes outside misses” when JSON
encoding removed the report newline. Preserving it changed exactly three
IDs. All 26 negative probes now reject and repeated exports compare equal.
These measurements cover fixtures only. No reader, promotion or corpus claim.
