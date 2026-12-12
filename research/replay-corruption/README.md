# F0024 replay corruption fixtures

Ordinary batch checking reproduced the exact sealed failure for four of five
corruptions. It consumed the model and the trace string from each copy of
`done.json`. It had no package ID or receipt to compare. Removing the failing
flush left a matching prefix. That changes the verdict but gives no corruption
diagnostic.

The control in `sealed/` came from the reviewed M1 cache imports case at
`25262363550c9493ae3e7e62c82b80d14e227983` on macOS. The research branch
base was `caff28afb029ed9370a2e0c3029b7d782eb1180b`. Drive and adapter both
exited 14. Finalization exited 0 and printed the package ID
`21e8aed02535b35faacb25950b1df1008941006f53f0a30b0a4ad310d6d99cf4`.
Seed 3 reached apply 12 with key c still pending after flush.

Each directory under `variants/` contains just the replacement file. Apply
one overlay per fresh control, keeping the original package ID as external
evidence. No digests were repaired. The two manifest edits leave the payload
files intact. M2 can use these as negative inputs without assuming a reader
API, rejection order or version policy.

| Copy | Only change | Batch exit | Same report outcome |
| --- | --- | ---: | --- |
| control | none | 14 | yes |
| seed | manifest seed 3 to 4 | 14 | yes |
| order | swap first two done inputs, put(b,x) and put(b,y) | 14 | yes |
| truncated | drop line 13 from done trace, retain valid JSON | 0 | no, matches |
| import | transitive model/shared.spock constant B from 1 to 2, unused by hook | 14 | yes |
| terminal | receipt checker_exit from 14 to 0 | 14 | yes |

## Experimental recipes

Run from this directory. The justfile uses the original local checkout,
target directory and Python interpreter. The interpreter and adapter are
SHA-256 pinned, as is the measured spock executable
`52887403af395e4d58e6e1e09af141c55d0626567e39d1a129e6e5885a3a9e25`.
A different build can produce different bytes and will fail the pin.

- `just build` builds only the offline locked M1 CLI with Cargo +1.97.
- `just experimental-capture DEST` repeats capture into a fresh directory.
- `just experimental` uses disposable copies of the committed fixtures and
  compares the whole JSON outcome against the sealed report for model hook
  with max states 4567. It requires the control and all five variants.
- `just experimental-export DEST` writes six standalone directories for M2
  without running spock or requiring the M1 checkout.
- `just experimental-regression` substitutes the terminal manifest for the
  seed manifest in a disposable copy. Both batch and export must reject it
  before producing any packages, even with Python optimization enabled.

Both commands first compare every overlay path and its complete bytes with
the named edit derived from the sealed control. This checks fixture labels
independently of the batch verdict.
