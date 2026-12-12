# F0024 experimental rehashed replay fixtures

All 24 edits changed the package ID. With replacement IDs, 23 edits pass
both the payload and model graph digest comparisons. Even the fully repaired
import reproduces the original batch failure. Identifying the original model
in that case needs independent evidence. Josh approved M2 v1 on 2026-12-12
(#253): the original package ID must be supplied externally, and a missing
or mismatched ID exits 150. The batch results below are observed M1
outcomes; M2 reader outcomes are expectations until the M2 reader lands.

Original workstream base is 0ffa094d031ed87c2cc3c6c9d4ec619a3c4a773d.
The cache control in ../replay-corruption/sealed matches #244 at
7f73a7b25a890dbe92d46a798d44fb3f4524b0e9 byte for byte. The matrix at
08eed7324fb24ed559e59ba23d3a8bfbf11b1636 supplies the cases. The three
witness edits adapt its Tally tests to this cache report. The init-no-pending
case follows the matrix update at 853a5d430281e6ce8645dc5baff2426b06ddaafb.

## Exact checker identity

Both digests below were measured on the same spock 0.15.0 (25262363)
executable at /private/tmp/vrai-replay-corruption-2526236/debug/spock.

| Algorithm | Digest | Use |
| --- | --- | --- |
| BLAKE3 | `83a14ed81db6dff44d56e4c891b6ddf39d8b6da30730df22acec2c72740def64` | M1 manifest checker.binary, from binary() in trace/package.rs |
| SHA-256 | `52887403af395e4d58e6e1e09af141c55d0626567e39d1a129e6e5885a3a9e25` | Local executable pin before batch |

Batch checks SHA-256 and compares BLAKE3 against every manifest before
running any case. An exact-checker reader can compare BLAKE3 directly.
The original control manifest remains byte-identical to preserve its ID.

## Experimental use

Run in this directory on the original Mac. The justfile pins Python, rustc
1.97 and the existing M1 BLAKE3 library by SHA-256. It builds a stdin hash
helper in a private temporary directory. fixtures.py pins that executable
and the reused M1 2526236 checker before use. No Cargo build or live drive.

- `just experimental-export DEST` creates a new directory with 25 standalone
  packages and a sibling ids.json matching the committed inventory.
- `just experimental-verify DEST` checks the complete named file bytes,
  IDs, payload maps and model graphs. Only import-stale expects a graph mismatch.
- `just experimental` verifies a disposable export and runs ordinary M1
  batch on each decoded trace with hook and max states 4567.
- `just experimental-regression` tests an empty export, a changed inventory
  a substituted manifest in each case, a restored pending field and a wrong
  checker claim, then verifies the restored export.

Use ids.json's original field for the original-ID experiment and computed[name]
for a separate replacement-ID experiment. Keep both outside the package.
The independently recorded original BLAKE3 of the exact manifest is
`21e8aed02535b35faacb25950b1df1008941006f53f0a30b0a4ad310d6d99cf4`.
The inventory is test data and grants no trust. The graph follows M1
package.rs for these fixed paths, hashing entry, sorted model path/digest
pairs and ordered imports. This exercise does not resolve imports anew.

## Observed M1 results and proposed M2 comparisons

Batch consumes only model and trace. All twelve exits of 14 reproduced the
control outcome at line 13 with no unchecked fields. Three disagreed with
their own saved outcome. M2 comparisons below are predictions.

| Package and sole edit before digest repair | Batch exit | Relevant M2 comparison |
| --- | --- | --- |
| control, unchanged | 14 | Original ID matches |
| init-no-pending, remove only state.pending from row 1 | 14 | Reject missing required observation even with the replacement ID |
| seed or done-seed, change only the named seed from 3 to 4 | 14 | Manifest and done seeds must agree |
| terminal, checker_exit 14 to 0 | 14 | Receipt disagrees with adapter and batch |
| order, swap first two put inputs | 14 | Compare arguments in sequence against trace lines 2 and 3 |
| duplicate, repeat done seed 3 verbatim | 14 | Reject repeated keys before decoding collapses them |
| import-stale, shared.spock B 1 to 2, update file digest only | 14 | Graph differs |
| import, same change with graph repaired | 14 | Hook does not use B. Independent identity needed |
| prefix-00, empty trace | 150 | Batch reports “the trace has no states” |
| prefix-01 through prefix-11 and truncated, retain 1 through 12 rows | 0 | All match. Twelve inputs require 13 rows including final flush |
| missing, repeated, short | 14 | Compare the full witness. Respectively delete the sole miss, duplicate it or drop its pending difference |

The measured output was `init-no-pending 14 diverges 13 same=True unchecked=[]`.
All 13 rows remain. Rows 2 through 13 and report.json are byte-identical
to the control. The replacement ID is
`324dd416072939f2d8855f60d93508253c8c666dc1df927abb44a3a9bdb5fa2c`.

## Separate-base regression evidence

Used just 1.50.0, Python 3.14.7 with -OO and rustc 1.97.1
(8bab26f4f 2026-07-14) on aarch64-apple-darwin.

The base predates the tool. From the corrected directory,
`just experimental-stage-red CHECKOUT` (exit 0) staged a test overlay
in a separate detached checkout of 0ffa094d. It reconstructs the unguarded
draft with an empty verify body and omits the new checker comparison.
The regression driver is byte-identical in both runs. This demonstrates
the probes against an explicit negative control, not a historical base bug.

- Base plus overlay, `just experimental-regression` exited 1. Output included
  `accepted wrong case set`, `accepted wrong ID inventory`,
  `accepted control: wrong bytes`, `accepted wrong checker identity`
  and `ValueError: accepted 29 invalid probes`.
- Corrected version, `just experimental-regression` exited 0. It rejected
  all 29 probes including `rejected control: checker identity mismatch`,
  then printed `verified 25 packages, 25 file maps, 24 graph matches, 1 original ID match`.
- `just experimental`, `just experimental-export DEST` and
  `just experimental-verify DEST` exited 0. Repeated exports compared equal.
  No M2 reader or corpus run was involved.
