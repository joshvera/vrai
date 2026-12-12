# What the Ready campaign can tell us about C9

At Vrai `d5b41c046f5762341f79e4e1f9d84e6c4c6ffb32` (PR #196, local
`origin/main`), **453 is the inventory size. The Ready survivor count is
unknown.** The recovered files identify 436 viable mutations, clean walks
and retry selections. They contain no paired Ready mutant verdicts.
A claim about the effect of adding the Ready consumer needs those verdicts.
C9 concerns a projection of a bounded model. Even a complete mutation score
would leave the model-to-binary correspondence open.

## Recovered evidence

Vrai paths below are relative to the base unless prefixed by a commit.
Testbed paths are under `~/github/conformance-testbed-eval/eval/` and
refer to Git objects, since the checkout itself is on an older experiment.

* `docs/HANDOFF.md:375-381,489` points to 453 and the historical branch.
  Testbed `c7b06d5:eval/mutants/raftrs_ready.json:1-8,4980-4988` names
  cargo-mutants 27.1.0 and source `21f8d8cbcc43f923f8b3350bb783e627ced3d92a`,
  the same testbed revision as C9 (`docs/review/headline-claims.md:33`).
  The inventory blob is identical at `c7b06d5`, `a031260` and local testbed
  `origin/main` (`50c549305f305728e2b259d356aaf53ee8a72ef2`).
* The tempting testbed `a031260:eval/raftrs/survivors.json:1-10` lists 57
  missed by A and default walks. Its `raftrs-NNN` IDs belong to **raft.rs**
  alone (501 listed, 490 compile, `eval/raftrs/RULE.md:20-27`). Joining
  those numeric suffixes to `raftrs_ready-NNN` would assign outcomes to
  unrelated edits. The current manual Vrai dispatch also has a different
  pin, `3c672a8` (`ci/eval/raftrs-ready.json:1-6`).

| Ready source | ID suffixes | Listed | Viable | Nonviable suffixes |
| --- | --- | ---: | ---: | --- |
| raft_log.rs | 000–223 | 224 | 220 | 003, 004, 082, 146 |
| raw_node.rs | 224–347 | 124 | 121 | 272, 344, 345 |
| storage.rs | 348–452 | 105 | 95 | 351, 407, 410–417 |
| Total | 000–452 | 453 | 436 | 17 excluded |

### Dispatch history

The initial before file is `7db5257:ci/raftrs-ready/dispatch.json:2-11`.
The other references in this table use `.github/raftrs-ready/dispatch.json`
at the listed Vrai commits. Lines 2–11 give pins, seeds, weights, models,
views and the start of the selector.

| Selection | Before, testbed c7b06d5 | After, testbed a031260 | IDs in common |
| --- | --- | --- | --- |
| Initial | 7db5257 | c75627a | Both unfiltered |
| Rest, lines 12–320 | ca44c71 | 3df27be | 309, including 7 nonviable |
| Ready subset, lines 12–115 | fe87808 | 0fd4612 | 104 viable |
| Missing, lines 12–25 | c51cc32 | b407065 | 14 viable |

Each pair selects the same set. The 14 are inside the 104, themselves
inside the 309. Thus the viable population splits into 134 outside the
rest list, 198 in rest only, 90 in the 104 excluding the last 14, and
14 in the final retry. **All four groups have unresolved verdicts.**
The commit subjects describe lost jobs and a time cap. Absence from a
retry list cannot establish completion, a kill or survival.

Before requests 15 seeds and 15 model slots. After requests 20 seeds
and 19 slots, four named `wide_defer`. The testbed `a031260` commit
message describes borrowing getters on the deferring instance and
taking parts elsewhere. This is author-reported intent. Slot counts
alone do not tell us which walks exercised a getter. Budget, weights,
model selection and consumer changed together.

At Vrai `b407065`, `.github/raftrs-ready/mac/run.sh:4-6,21-31` selects
`ready-ids.txt:1-104` and distinguishes clean inputs from output archives.
Inside its sibling `before-measure.tgz` and `after-measure.tgz`,
`eval/measure/raftrs.jsonl:1-165` and `:1-219` respectively contain
150 and 200 passing clean walks plus 15 and 19 done records. Neither
contains a mutant verdict. The Jog workflow caps legs at 200 minutes
and exports `eval/runs` in logs and artifacts
(`b407065:.github/workflows/raftrs-ready.yml:90-100,123-145`).

## Which differences could matter?

The packet reports Spock refinement for `cert3` (770,206 states with
pre-vote off) and historical Lean certificate acceptance for
`cert3_small` (16,002 states). The latter sets the **pre-step** log
bound to zero, allowing one entry after a step. The larger instance
uses one and caps the term at one. The packet records checker and size
limitations and the later certificate route removal
(`docs/review/headline-claims.md:1739-1768,1779-1781`). These are
historical reports, with human sign-off open (`REVIEW.md:47`).

`as_commit` picks one node at the maximum commit index and returns its
prefix of **terms**. A visible extension adds one term or two ordered
within that step. There is no cross-step term ordering requirement.
An unchanged projection cannot show a lost application notification,
a stalled commit or a lagging node losing its prefix. Agreement is a
separate invariant (`docs/review/headline-claims.md:1684-1706,1725-1731,1771-1778`).
For example, a unique maximum moving from one to zero with all other
nodes at zero would project `[1] → []`, a direct violation. Losing one
of two copies of `[1]` while the other remains committed projects
`[1] → [1]`. Neither example asserts reachability.

### Conditional triage

These are discriminating experiments derived from the frozen patches,
not observed survivors or executed traces. Line references are to testbed
`a031260:eval/mutants/raftrs_ready.json`, including embedded Rust context.
Classify a recovered pass only after checking the clean execution, call
and observable difference.

| Candidate class | Representative | Smallest distinction to check |
| --- | --- | --- |
| Missing observation | 245, lines 2703–2711, raw_node.rs:171 | Borrow a Ready with one committed entry before taking anything. Compare the returned index and term with the clean singleton. The mutant returns empty even if the node's committed prefix is unchanged. If the call never happened, investigate the consumer first. |
| Inadequate schedule | 321, lines 3539–3547, raw_node.rs:630 | Queue one Ready record numbered n with a fresh entry. Acknowledge exactly n and inspect persisted progress before any later acknowledgement. The changed guard stops on equality. A later larger acknowledgement can hide the delay. Check whether the walk reached that boundary and sampled it. |
| Equivalent within a stated domain | 070, lines 778–786, raft_log.rs:328 | For legal nonzero applied indices between applied and committed inclusive, both comparisons are false. Zero returns early. With applied = committed = 1, requesting 2 instead distinguishes the original fatal guard from the mutant. This tests invalid-call handling outside that domain. No global equivalence follows. |
| Harness limitation | 240, lines 2648–2656, raw_node.rs:151 | Give two identical Readys one unstable entry each. Borrow from one and take from the other. Only the getter is replaced with empty. A take-only consumer bypasses the change regardless of walk length. Check paired getter and take runs with the same input. This ID is in the last 14 (dispatch line 18). |
| Unresolved evidence | 063, lines 701–709, raft_log.rs:301 | From commit 0 and last index 1, call commit_to(1). Clean advances to 1 and the replacement does nothing. Recover the per-node comparison and the maximum before and after. Even a visible stall alone does not falsify append-only safety. |

A second observation probe is 259 (lines 2857–2865, raw_node.rs:231).
A commit-only HardState change without entries or snapshot permits
`must_sync = false`. The mutant always requests sync. Extra work can
be observable to the application while all committed terms agree.
No inference about durable loss follows from this example.

## What #191 changes

`docs/F0023-property-ledger.md:249` records nine manually inventoried
C8/C9 requests because the pinned legacy effect syntax fails to parse.
Eight are C9, three invariants and the refinement for each instance,
all omitted in both columns (`ci/props_inventory.txt:576-583`).
This blocks using today's ledger as fresh execution evidence. It says
nothing about individual historical kills or passes. Parsing the pins
would still leave the removed certificate path and missing run records
as independent questions. Vrai issue #191 is unrelated to mutant suffix 191.

## Recovery checks and next evidence

* `git rev-parse HEAD origin/main` returned the base above twice.
  `git ls-remote origin refs/heads/main` failed DNS. `gh issue view 191 --comments`
  and `gh pr list` could not reach GitHub. Issue interpretation uses the
  checked-in shortcut. Live changes and review comments remain unchecked.
* `git log --all --oneline --grep=raftrs-ready` and
  `git rev-list --objects --all | grep -i raftrs.ready` located dispatches,
  runner and measures. In the testbed eval directory,
  `git log --all --oneline -- '*ready*'` found the inventory addition.
  `git grep -il 'raftrs_ready\|raft-rs-ready' a031260 -- .` found only
  that inventory. No Ready runs were present in the checkout's `runs/`.
* Parsed `git show REV:PATH` with Python 3 json, Counter and tarfile.
  Checked ordered IDs 000–452, grouped by file and viable flag, compared
  paired selector sets and containment, matched the Mac list to the 104,
  and counted measure rows by kind and outcome. For a direct inventory
  recount from the testbed eval directory run

  ```sh
  git show a031260:eval/mutants/raftrs_ready.json |
    python3 -c 'import collections,json,sys
  rows = json.load(sys.stdin)["mutants"]
  assert [r["id"] for r in rows] == [f"raftrs_ready-{i:03}" for i in range(453)]
  print(collections.Counter((r["file"], r["viable"]) for r in rows))'
  ```

Recover existing Jog `runs-*` artifacts or tagged log archives and any
Mac `results/{before,after}-runs.tgz` first. Join by full ID and leg,
retain retry provenance and check seed, instance and terminal status.
Resolve conflicting retries explicitly. Apply the testbed distinction
(`a031260:eval/RULE.md:113-119`) between failure or replay panic,
harness error, timeout and crash. Require complete clean-comparable
passes for survival. Keep partial, missing and conflicting evidence
unknown. Only then compare before-only kills, after-only kills, both
and neither on a common scored denominator.

## Decisions for Josh

Whether to keep C9 at append-only terms, how to present the historical
checker result, and whether application observations merit a separate
guarantee remain open. This evidence makes no decision on unvalidated
`refuted` wording, automatic claim reuse from composition, relational
syntax or a new proof family.

## Shortcuts

The existing #191 shortcut remains open. No new implementation scope
was deferred. This artifact-only review skipped mutation reruns, Rust
execution, model checking and Lean builds. No upstream report or issue
was filed. The missing paired outputs prevent an empirical survivor
classification or a coverage attribution.
