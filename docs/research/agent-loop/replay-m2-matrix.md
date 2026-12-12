# F0024 · Experimental M2 offline replay acceptance

Base `origin/main` at `e820678ab84490817c1c2cb0f92d60f94db8b0dd` (2026-12-12).
This is a reader test plan. Observations below come from the cited revisions.
M1 is #233 at `25262363550c9493ae3e7e62c82b80d14e227983`.
M1 line references use `spock/crates/spock/src/trace/package.rs`.

## Josh's decision

**Require an independently supplied original package ID for M2 confirmation?**
Recommend yes. Refuse confirmation with 150 if the pin is absent or differs.
A caller who trusts a replacement ID can verify a different package, but
cannot identify the original run from the directory alone. Keep v1 scoped
to the reviewed checker binary and schema tuple. #234 already settles empty hooks.

## What a confirmed 14 means

1. **Package integrity.** Compare BLAKE3 of exact manifest bytes with the
   external ID. Require known format, profile, mapping, protocol and report
   schema, unique keys recursively, exact file set and digests. Re-resolve
   imports inside the relocated snapshot. Compare graph, instance, bindings,
   checks, ordered alphabet and inventory digests. Validate the cross-file
   invariants below before accepting any prefix.
2. **Semantic confirmation.** Without the original tree, adapter or network,
   run the pinned checker on decoded `done.trace` with the sealed model,
   instance and state limit. Require exit 14, first divergence at the final
   event and `unchecked=[]`. Compare saved and fresh outcomes including action,
   arguments, actual observation and every predecessor, reason, expected step
   and path/seen/spec difference. Ignore timing, paths to files and miss order.
   Preserve multiplicity. A mismatch invalidates the evidence (150).
3. **Execution provenance.** M1 compared start and replies with done before
   sealing. M2 has no independent wire log. A consistent receipt cannot prove
   reset, process waits, binary execution or which target emitted the states.
   Those need a trusted host. Exact live replay belongs to M3, repair to M4.

Sources at base under `docs/research/agent-loop/` are
`failure-replay.md:60-84,143-159,179-188,285-298` and `tally-replay.md:78-88,180-188`.
M1 `package.rs:265-312,626-705,750-846` shows capture and publication checks.
M1 saves full stdout but its batch gate checks only status, kind, line and unchecked.

## Cache control and five independent corruptions

#244 at `7f73a7b25a890dbe92d46a798d44fb3f4524b0e9`, under
`research/replay-corruption/`, records the runs in `README.md:3-29,41-52`.
Relocate `sealed/` and supply ID `21e8aed02535b35faacb25950b1df1008941006f53f0a30b0a4ad310d6d99cf4`.
Require 14 for hook, limit 4567, seed 3, apply 12, line 13.
Flush leaves c pending instead of durable (`sealed/manifest.json:1`,
`sealed/done.json:1`, `sealed/report.json:1`).

Only the batch column was measured. Four edits reproduced the entire original
outcome. Apply each overlay alone. With the original ID require invalid evidence
150 for all five, both as supplied and after repairing internal digests.
Any changed manifest breaks the original pin. For the last column **also**
supply a fresh test ID to exercise deeper checks. These are predictions.

| Edit | Batch | As supplied | After internal rehash and fresh ID |
| --- | --- | --- | --- |
| Manifest seed 3 → 4 | 14 identical | Manifest ID | Reject 150 against done.seed 3. Both are in 0..10. |
| Swap first two done inputs put(b,x), put(b,y) | 14 identical | done file digest | Reject 150. Compare input k's action and args with trace line k+1 in order, allowing repeats. |
| Drop final flush from trace inside valid done JSON | 0 matches | done file digest | Reject 150. One initial state plus 12 inputs requires 13 events, not 12. Fresh batch also contradicts the saved divergence. |
| Transitive shared.spock B 1 → 2, unused by hook | 14 identical | Source digest and graph on actual bytes | Updating files alone leaves a stale graph. With graph repaired too, no intrinsic discriminator remains. Require the original pin or independent model identity to distinguish it. |
| Receipt checker_exit 14 → 0 | 14 identical | Manifest ID | Reject 150. Require one done, EOF and checker, adapter and batch all 14 for a conformance failure. |

Also cut every suffix, inject duplicate keys and change done.seed alone.
Require 150 even under a fresh test pin. Check step = applies = input count
and events = line = step + 1 against actual rows and report. A coordinated
rewrite of both seeds can defeat equality. Seed regeneration is diagnostic only
(base `failure-replay.md:160-164,182-183,286`).

## Tally semantic controls

#247 at `504d2b74dcc373e1129f993cf6a9485105baae51`, under
`research/tally-witnesses/`, pins the demo checker and model in
`README.md:9-29,47-63`. These are batch fixtures. Only the backend trace
was recorded. Require all seven typed observations on every row
(`witnesses.py:33-61,75-98`). At seed 867, system, limit 1,000,000,
line 17 is deliver(0,1) from exactly one deliver(0,2) predecessor.

- Backend 14 differs on store, ack and display. Synthetic client 14 differs
  only on ack ([1,0] seen versus [2,0] expected). Synthetic clean 0 matches
  all 17 rows and cannot confirm a failure.
- Missing final ack and the 16-row prefix both matched (0). Reject 150 on
  mapping completeness and terminal alignment respectively.
- Removing or duplicating the predecessor or shortening differences after
  batch preserved parsed 14. Reject 150 by full witness comparison even
  after rehashing and repinning. Raw parser passed 3/8 fixture expectations,
  guarded runner 8/8. Neither establishes a Swift client capture.

## Capture boundary

At `ebcdf737e15aa69b57b980f322f7a41714b8bc56`,
`research/replay-collisions/README.md:11-34` records eight ordinary 14s.
Swapping refusal and unsupported loses identity, rewind erases a hook and
early failure hides the tail. Only the control message separates failure
during C from failure after C. Never infer took history from flattened rows.

#239 at `eb13559`, `research/capture-collisions/README.md:11-15,42-84`,
matched all eight on ae3983f and 2526236. Capture stopped at first apply
with 150 and no digest, pending or seal in all eight. Silent unsupported
reported missing state. Omitting saw on rewind/L produced pending evidence
only for this unmapped model. The separate cache control sealed.

Apply #234 as implemented in #243 at `b4b2dbb37b06604f1d3b9c822d4a0c35c84247f4`
(`docs/F0024-agent-loop.md:92-95`, `research/capture-wire/README.md:17-32`,
`spock/crates/spock/tests/replay.rs:293-312`). Omission and [] mean zero
observations and seal the same cache failure. Reject nonempty arrays, null
and non-arrays. Expect rewind/L with [] to reach pending only by analogy.
Keep refusals, unsupported calls and actual hooks outside drive-took/1
(unsupported 150). #208 still needs versioned outcomes, ordered hooks and
strict refusal parity. The unsupported diagnostic is separate from hook policy.

## Promotion

Every proposed check stays behind an experimental flag, marked experimental
in help and docs. Before default enablement or public documentation, link
both a model that breaks the check with observed failure and clean full-corpus
CI in the promotion PR (base `AGENTS.md:23-30`). Fixture mutations alone
do not establish either gate.
