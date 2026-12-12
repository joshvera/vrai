# NV0 after the fix for #173

**All 31 affected lifts recovered their pre-NV0 proof kinds in both cold runs.**
Of the [post-NV0 lifts](../post_nv0/U.tsv) with `init_nonempty:` in
`prove_detail`, 14 now prove, 13 fail and four remain unknown on later
obligations. None stopped at the prerequisite. Both `cat` BOXES lifts
(`odd_boxes` and `even_boxes`) still fail `init_nonempty` at BOXES = 2.
These are native proof reports. The dump-based `nv0` column is unreliable.

Across [220 models](corpus.tsv) and [160 lifts](U.tsv), the only proof-kind
changes from [pre-NV0](../corpus.tsv) are five proved → failed results.
Alongside the two cats, `sums_even.mc.MAX_NAT` fails at 1 and the assumptions-only
models `simple_math.seven_values` and `sums_even.mc` have no initial state.
All five also failed [before the fix](../post_nv0/diff.md). No corpus kind
changed since then. Seven lifts each returned from UA and UB to controls.

| Current rows | Pre-NV0 | Post-NV0 | With fix |
|---|---:|---:|---:|
| UA | 32 | 41 | 34 |
| UB | 27 | 35 | 28 |
| U_controls | 23 | 6 | 20 |
| Differences from the historical spike | 69 | 101 | 76 |

Membership stayed fixed across all builds in R (20), E (34), UR (17),
H (5), DI (5), PC (2) and V (19). [changes.tsv](changes.tsv) retains all
69 pre-NV0 keys and adds two cats, two assumptions-only models, both
checkpoint_coordination MAJORITY lifts and `stale_shrink.patient_too_short`.
The sums_even lift was already listed because U5 lacked that binding.

## Cold runs

Built `spock 0.15.0 (c9e3cb09)` at the merge of `e312ecc0` into `c9e0b0d`.
Z3 5.4.2 (64 bit), Darwin 27.2.0 arm64, Python 3.14.7, rustc and Cargo 1.97.1.
Use the [offline recipe](../README.md#reproduce) with `--pins post_nv0_fix`
on both `pins.py` and `regenerate.py`. The [shared limits](../pins.py) apply
to both passes, with four jobs each for table and lift, serial lists and
`prove --json --no-cache --workers 1 --timeout 5` under a 180 s wall limit.

```sh
(cd spock && cargo +1.97 build --release --locked --offline -p spock-cli)
python3 -B research/unbounded-liveness/regenerate.py spock --pins post_nv0_fix
python3 -B research/unbounded-liveness/regenerate.py spock /private/tmp/l0-fix-second --pins post_nv0_fix
diff -ru research/unbounded-liveness/post_nv0_fix /private/tmp/l0-fix-second
```

Both runs exited 0. The diff before adding this report exited 1. Pass one
is committed. All ten lists were byte-identical. Pass two varied in 11 CTI
counts, one fewer obligation proved on `boulanger.three_procs` and three
[deadline-sensitive](../cold.md) checks that timed out after returning ok
(`aba_asyn_byz.four` T and F rebounds at 1 and the `bakery.two_procs.N`
symbolic check). Three historical comparison explanations varied.
