# Experimental search proxy for #40

**Local result.** Guards cost 6.34× the original engine time on `lamport_mutex` at one worker and 5.92× at four (seven-run medians, rounded). The zero-site control and `tcommit` stayed within the individual bar. The full hosted verdict is pending independent review and dispatch. These local samples cannot settle the panel geomean.

Base `33147af261c6b7a68e03afc0343b63aaf90293b6`. Local release binary SHA-256
`912ec0414585f444976ae394014291a2d29011b40c809aeafd236f9d9fda8d26`.
Apple M4 Max, 16 cores, 128 GB, macOS 27.2 arm64, Rust 1.97.1. The machine was shared. The four-worker timings varied appreciably.

## Scope and exactness

The baseline is the normal front end's bound program. The proxy adds only the three guard forms in [Lower.lean](../../formal/Pipeline/Pipeline/IR/Lower.lean) to a clone. Rust fuses indexed writes into paths, so the proxy must expose the operand of each map write and recover intermediate reads for nested writes. Timing includes the effect on JIT optimizations of changing those shapes. It cannot isolate the cost of the primitives alone. Membership, map length and sequence writes receive no guard. This is observed engine behavior. It says nothing about the correctness of whole-graph Lean lowering, fingerprints, loading or bundling in [F0019 D1b](../../docs/F0019-surface-semantics.md).

`just settle40-diff` returned 0. All 30 pairs returned `Ok` with no unchecked properties. Counts below are identical across both arms and worker counts. The 515 sites are static, ordered as map index / map update / sequence length / sequence index / set cardinality. The last four columns give **one exactness run** per arm in seconds, for context only. P is plain, G is guarded.

|Model|Sites by operation|Total|Distinct|Generated|Depth|1 P|1 G|4 P|4 G|
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
|tcommit|8 / 3 / 0 / 0 / 0|11|34|94|7|0.0036|0.0053|0.0020|0.0047|
|two_phase|4 / 4 / 0 / 0 / 0|8|288|1,146|11|0.0027|0.0047|0.0027|0.0049|
|paxos_tiny|22 / 7 / 0 / 0 / 7|36|3,921|23,467|17|0.0313|0.0595|0.0234|0.0392|
|vote_proof|6 / 3 / 0 / 0 / 6|15|6,962|27,727|14|0.0849|0.2917|0.0409|0.1075|
|game_of_life|3 / 0 / 0 / 0 / 1|4|65,536|131,072|1|0.2719|0.9672|0.0868|0.3072|
|paxos_small|22 / 7 / 0 / 0 / 7|36|185,369|1,350,916|25|0.8383|2.1293|0.2874|0.7311|
|bakery|44 / 25 / 0 / 0 / 2|71|655,200|3,403,584|1|0.6472|1.8265|0.2458|0.7195|
|lamport_mutex|33 / 22 / 2 / 0 / 0|57|724,274|2,729,079|61|0.7111|4.5383|0.2535|1.5599|
|multi_paxos|36 / 12 / 9 / 4 / 14|75|343,796|735,918|28|0.4317|0.8736|0.1486|0.3560|
|sailfish|9 / 3 / 4 / 3 / 3|22|109,604|300,492|16|2.0153|2.3419|0.6407|0.7021|
|paxos_commit|11 / 8 / 0 / 0 / 1|20|1,321,761|15,242,979|28|2.6395|7.3621|0.9974|2.7006|
|cf1s_folklore|24 / 9 / 0 / 0 / 0|33|2,057,174|22,438,432|25|2.8335|11.2149|1.0934|4.1538|
|slush|20 / 17 / 0 / 0 / 11|48|9,886,336|65,138,523|90|9.5882|38.5361|3.0089|13.6590|
|boulanger|49 / 27 / 0 / 0 / 3|79|7,866,982|63,482,135|84|8.5578|39.1914|2.7649|15.1294|
|control|0 / 0 / 0 / 0 / 0|0|100,001|100,001|100,001|0.0371|0.0339|0.0348|0.0342|

`just settle40-live` returned 0. The fixture labels a one-entry map as a sequence. Plain length counts one key. Concatenating the empty sequence exposes two words, so the enclosing index into a two-element sequence returns `Undefined` at index 2. The enclosing index reports the error. Concatenation itself trusts the declared type.

## Local timing check

`just settle40-time` in smoke mode (`SETTLE40_SMOKE=1`) returned 0. Each pair starts with the in-process exactness check as one warm-up per arm. Each timed child constructs both programs and runs one uncached native search. The clock surrounds `spock_engine::check`, including JIT. Peak RSS covers the whole child. The first arm switches every pair. All 84 timed answers matched their warm-ups.

The individual bar requires both >15% and >0.25 s slower. The full panel also checks for >5% geometric mean slowdown over pairs with plain median ≥0.25 s, excluding the extra noise control.

|Model|Workers|Plain s|Guarded s|Change|Median peak MiB P/G|Time bar|
|---|---:|---:|---:|---:|---:|---|
|tcommit|1|0.001702|0.003472|+104.0%|8.9/11.3|within|
|tcommit|4|0.001847|0.003709|+100.8%|9.1/11.5|within|
|lamport_mutex|1|0.693526|4.400300|+534.5%|99.6/135.7|over|
|lamport_mutex|4|0.365330|2.164517|+492.5%|108.8/149.5|over|
|control|1|0.033262|0.032198|-3.2%|21.9/21.9|within|
|control|4|0.029415|0.029543|+0.4%|22.5/22.5|within|

<details><summary>All engine times in seconds, in run order per arm</summary>

|Model|Workers|Plain|Guarded|
|---|---:|---|---|
|tcommit|1|0.001754, 0.001716, 0.001706, 0.001702, 0.001668, 0.001661, 0.001687|0.003521, 0.003456, 0.003449, 0.003530, 0.003472, 0.003446, 0.003516|
|tcommit|4|0.001781, 0.001772, 0.001797, 0.001847, 0.001954, 0.001863, 0.001909|0.003547, 0.003509, 0.003809, 0.003709, 0.003802, 0.003673, 0.003760|
|lamport_mutex|1|0.723494, 0.694974, 0.686848, 0.690621, 0.683681, 0.693526, 0.717601|4.557295, 4.389567, 4.400300, 4.398435, 4.416622, 4.405384, 4.394098|
|lamport_mutex|4|0.272586, 0.365330, 0.336205, 0.365956, 0.334691, 0.462911, 0.375545|1.431219, 1.579768, 2.073560, 2.304670, 2.164517, 2.492874, 2.175827|
|control|1|0.038931, 0.033974, 0.033262, 0.033491, 0.031449, 0.029830, 0.033151|0.032523, 0.033419, 0.031426, 0.032198, 0.031443, 0.036671, 0.030483|
|control|4|0.032695, 0.028813, 0.029415, 0.027488, 0.032531, 0.031565, 0.028317|0.030791, 0.032589, 0.027665, 0.029556, 0.029446, 0.029543, 0.027441|

</details>

## Draft for #40, pending Josh's approval

> At `33147af2`, the Rust IR guard proxy preserved the verdict, distinct and generated counts, and depth on all 14 perf models with 1 and 4 workers. On a shared M4 Max, seven-run medians for Lamport mutex rose from 0.694 to 4.400 s (1 worker) and 0.365 to 2.165 s (4 workers). Both exceed the individual slowdown bar. The zero-site control stayed within it. The proxy includes the cost of exposing fused map writes. Full hosted timing, including larger models, is pending. This leaves whole-graph Lean lowering and packaging open.

## Hosted run

The temporary branch workflow runs `just settle40-time`. It selects the two highest counts and probes larger configurations until a one-worker guarded search takes 30–120 s. Boulanger increases MAX_NAT. MultiPaxos tries the supplied two-write mc model and higher MAX_BALLOT settings. The JSON records probes separately. If a size is unavailable the run reports incomplete coverage. Only a complete panel produces a draft comment. The default runner is Jog. Delivery can select `ubuntu-latest` via CI_RUNNER if Jog is unavailable. Remove the workflow before a PR.

The artifact contains `time.json` (every answer, time, peak RSS and calibration), `time.md` (the replacement results table and verdict), machine snapshots and the unposted `issue-40.md` draft for Josh.
