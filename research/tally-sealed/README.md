# Experimental F0024 Tally sealing fixtures

`just experimental` feeds seed 867's recorded observations to the real
`spock trace drive --capture` on [M1](https://github.com/joshvera/vrai/pull/233).
Protocol 1 must ask for the complete 20-input alphabet, reset at seed 867 and
send the 16 recorded inputs in order. The adapter returns the corresponding
state after each request. The host waits for both processes and preserves the
exact received terminal token for `spock trace experimental-finalize`.

All three protocol runs are deterministic Python playback. The backend uses
historical Swift observations carried by [#247](https://github.com/joshvera/vrai/pull/247).
The client and clean traces are synthetic derivatives. The receipts identify
the Python adapter and fixture data. The captures establish the checker and
sealer behavior for these observations. Live Swift execution, reset, build
identity and reproduction remain open.

## Recipes

Run these from `research/tally-sealed/`. The default recipe lists the
commands. Use a private directory under `/private/tmp` for the build, logs
and output. Each capture destination must be new. Pass absolute paths to the
recipes.

| Recipe | Arguments | Result |
| --- | --- | --- |
| `just build` | `checkout revision target output` | Builds the pinned clean checkout with `cargo +1.97`, offline and locked. Use the same private target for both builds, sequentially, and distinct output files. The recipe checks the CLI's embedded revision and prints SHA-256 before each copied binary is used. |
| `just experimental-red` | `base checker sha256 demo output` | Runs the same fixture driver from the detached base checkout. Each probe seeds a fault in the live protocol exchange, exits `1`, and records the rejection phase. The recipe requires all five rejections. |
| `just experimental` | `checker sha256 demo output` | Runs three witnesses and five fault controls. Moves two validated package directories to `output/relocated/` and writes their external IDs to `output/ids.json`. Keeps the wire logs and reports under `output/`. |
| `just experimental-m2` | `reader reader_sha256 checker checker_sha256 output` | Checks the relocated packages from an empty working directory. Supply the original M1 binary as checker. The recipe checks both typed verdicts against the expected observations and differences. |

`demo` is a local clone of `vrai-demo` containing the model commit below.
Inputs are read directly from Git with `GIT_NO_REPLACE_OBJECTS=1`. Python
runs with `PYTHONOPTIMIZE=2` and `-OO`. Its executable is checked by SHA-256.
For a different interpreter, supply its known digest in `TALLY_PYTHON_SHA256`.

## Pinned inputs

- Vrai local `origin/main` and separate red checkout are both
  `a873ca6dd229652c11bc341caaf39156138a637b`. M1 entered main in
  `30b8785a3c4fd79e4558a01fac005e26046295c0`.
- Witness source is `504d2b74dcc373e1129f993cf6a9485105baae51`. Its witness
  tree is identical to the tree merged via #247 at `5bd41f7814e18a88d0d19893ea0a7ccbcd3b26e3`.
- The model is `model/sync.spock` from demo commit `da4931ad03b810457f62f8916c62d5cfbbe9c7b9`.
- M2 reader source is `codex/replay-m2` at `d7c9b2fc8d6204a2274de223ff2a90780c879465`.

| Input | SHA-256 |
| --- | --- |
| Model | `a80d02275b3014bfd7214e5394eed9ce05e13fb38cd2c05d8b37733c5d42d7d0` |
| Recorded backend trace | `c77a4798f1b3adb018cce43dc8fb81348735242d5e4aa64271dfd49ac770dd57` |
| Synthetic client trace | `f590de9b13cf4e06bcb1a94eef4611259224546c0408bbbbb68572989013f164` |
| Synthetic clean trace | `4b15c32cdbce0f0674efe7a31202e0b34d4a1cab53bfa1b53c4937e927160835` |
| M1 Spock 0.15.0 (`a873ca6d`) | `51dfe6af02f1db23bf4b7b982057f8b7dfff11cf5b0e1fb777ef179ee0c45f0b` |
| M2 Spock 0.15.0 (`d7c9b2fc`) | `9468b2e99371b264e99f1d21dfd8691c67010bb62da4d95857714366239e9b1c` |
| Python 3.14.7 | `c8a41706db062af069cf32b388a29eb2879b810d2d8dd4a5fd5bda3d163132ac` |

## Observed results

The successful M1 run used just 1.50.0, Git 2.54.0, cargo 1.97.1,
rustc 1.97.1 and Python 3.14.7 on macOS. The log root is
`/private/tmp/vrai-tally-sealed.4J2YGAJU/`. `tools.log` records versions
and tool SHA-256 values. `build-m1.log` records the fresh M1 build, exit `0`.
`red-v2.log` and `green-v2.log` record the fixture runs, both recipe exits `0`.
`build-m2-verified.log` records an M2 build and verified embedded revision,
exit `0`. The first reused build retained the base revision in the M2 build
script. Switching back with a CLI-only clean reused an incompatible local
library and exited `101`. The recipe cleans workspace artifacts before each
reused build and keeps the registry dependencies in the private target.

| Witness | Drive | Adapter | Finalize | Batch |
| --- | ---: | ---: | ---: | --- |
| Recorded backend | 14 | 14 | 0 | 14, 16 matches, divergence at line 17 with `store`, `ack`, `display` |
| Synthetic client | 14 | 14 | 0 | 14, 16 matches, divergence at line 17 with `ack` |
| Synthetic clean | 0 | 0 | | 0, all 17 rows match |

Both failing cases have a single predecessor, `State::deliver(0,2)`, and
compare the observed row to the model successor `State::deliver(0,1)`.
The oracle checks complete typed misses, including expected and seen values,
as well as line, model, match count and an empty `unchecked` list. The clean
run checks all 17 replies and skips finalization.

| Seeded control | Red probe exit | Observed rejection, also required by the green recipe |
| --- | ---: | --- |
| Remove final `display` from the backend reply | 1 | Drive/adapter `14/14`, finalizer `150`, `invalid Tally observation` |
| Remove final `ack` from the clean reply | 1 | Drive/adapter `0/0`, host rejects the incomplete row 17 |
| Exchange the two delivery states | 1 | Drive/adapter `14/14`, host rejects the early failure at line 16 |
| Stop consuming the terminal frame after 16 bytes | 1 | Drive/adapter `14/150`, pending capture exists, finalizer `150` without complete delivery evidence |
| Send client observations on the backend run | 1 | Drive/adapter `14/14`, finalizer `0` in staging, host rejects the `ack`-only report and excludes that package from the export |

The green output ended with `fixtures=3 controls=5 exports=2`. External
package IDs are BLAKE3-256 digests of the manifest bytes. M1 includes the
batch report's elapsed time in the seal, so repeat runs may have different
package IDs even when they produce identical typed results.

| Relocated package | Manifest BLAKE3-256 |
| --- | --- |
| `recorded-backend` | `3468a70435f0e517ea49b4d31dd55949457706e0d912203b376d8285bc90bce2` |
| `synthetic-client` | `937587d2faa315b618506782eed5a2f7c407e968f84efe53e0d9081ab5635e82` |

`m2.log` records two reader exits `14`, both `implementation_divergence`
at line 17. The recipe exited `0` after `M2 confirmations=2`. The packages
are under `green-v2/relocated/`, with the external IDs in `green-v2/ids.json`.

## Shortcuts

The [F0024 live replay and repair work](../../docs/research/agent-loop/failure-replay.md#shortcuts)
remains open. This fixture covers sequential took replies over a bounded
model and pinned observations. There was no live Swift, Lean or SMT run.
GitHub DNS was unavailable. The base and review inputs came from local Git
objects, so remote freshness and new review comments could not be checked.
