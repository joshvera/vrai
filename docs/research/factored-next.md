# Does a factored transition relation shrink Spock's search?

Spike design. No results yet. Nothing here changes the engine or a verdict.

It now has a cheaper rival arm. If step 0 shows that the explicit engine slows down per state
as its seen set outgrows the cache, the first thing to try is a sort-and-merge seen set (arm S
below), not a BDD. Only if S does not fix it do the BDD arms run.

The idea comes from a review of the "Arithmetic tensor geometry" preprint: store `next` as
small per-component Boolean factors and compute each image by joining them one at a time,
quantifying a variable away as soon as no later factor needs it. This is the partitioned
transition relation with early quantification from symbolic model checking. The paper's own
results (wiring bounds, approximation) do not carry over and are not tested here.

## Source pins

- Vrai `origin/main` at `c452e1626db5891050e0080568019f2948b84aa9`. Paths are under `spock/`
  or `formal/` from the repository root.
- The checker is Rust: the explicit search is `spock/crates/spock_engine/src/search.rs`, chosen
  by engine at `spock/crates/spock/src/suite/run.rs:238-260`.

## Hypothesis

For finite models whose actions write few components, an exact factored image computation
uses at least 4× less peak memory than the explicit engine on the same model, at no more
than 1.5× its wall time, with identical reachable states and verdicts.

It must hold on two structurally different models, at sizes where the explicit engine's
memory is well above the process floor (see step 0). One win on a model whose reachable set
is unusually compressible does not count.

Two corrections to the premise as first stated:

1. Memory does not scale with the sum of the factor sizes in general. The relation can be
   stored that way, but the intermediate joins, the reached set and the variable order decide
   the cost. Measuring that is the experiment.
2. Exact factoring is not projection. Rebuilding states from per-component or pairwise views
   invents states (the ring below shows one). The spike only computes exact images. It never
   approximates the reached set.

## The ring, and a corrected sanity test

`spock/bench/effects/token_ring.spock:80-118` has `State { has: Map<Node, Bool>, net }`.
`pass(n)` needs `has[n]`, sends a token to `(n + 1) % N` and clears `has[n]`. `deliver` takes
any in-flight message and sets `has[to]` to true. With `Bag`, `flight` is a
`Set<(Node, Msg)>` (lines 21-38).

Model `bag` (N=3, H=1, line 131) has six reachable states: the token sits at one of three
holders or is in flight to one of three nodes. Writing `has | flight`:

```text
100 | 000    000 | 010    010 | 000
000 | 001    001 | 000    000 | 100
```

So `has = 000` is legitimate whenever the token is in flight. The fake state that pairwise
reconstruction adds is `000 | 000`, the token gone entirely. The recorded explicit count is
6 (`spock/bench/effects/results/2026-12-08.md:9`).

Token conservation is not an invariant to lean on. `deliver` sets `has[to] = true` even when
it is already true, and the bag is a set, so tokens coalesce. In `bag_big` (N=10, H=10) the
population ranges over 1..10. The recorded 616,665 states equals the sum of C(20, k) for
k = 1..10, which fits "any 1 to 10 of the 20 token positions occupied" (arithmetic check, not
a run). The factored explorer must find the six states of `bag` without being handed an
"exactly one token" constraint.

Breaking controls (each must change the answer in the stated way):

1. Drop the token in `pass`. `000 | 000` becomes reachable.
2. Keep the sender's token in `pass`. Two holders become reachable and `at_most_h` fails.
3. Rebuild the reached set from pairwise marginals on purpose. The seventh state appears.
4. Impose "exactly H tokens" on `bag` with H=3. The count disagrees with the explicit one.

`at_most_h` cannot see a lost token, so control 1 compares the state set itself.

## What to build

Image of a frontier `S`, with `x` current, `y` next and `a` an action's choices:

```text
Image(S)(y) = OR over branches b of  EXISTS x, a_b . S(x) AND F_b1(x, y, a_b) AND ... AND F_bk
```

Within a branch, join the factors in a fixed order and quantify each current or choice
variable right after its last use. `S` counts as a factor. Next-state variables are never
quantified. Use the Boolean semiring (OR, AND, exists); multiplicities are not needed.

The fixed point is breadth first, `frontier := Image(frontier) - seen`, so the depth of a
violation is comparable with the explicit search.

### Where it goes

A standalone experiment under `research/factored-next/` reading `spock_ir` programs. No new
production crate, no new dependency, no change to `seen.rs`, `pack.rs`, the VM or the JIT.
`pack.rs` compresses single states and is unrelated. `spock_smt`'s `--symbolic` is bounded SMT
unrolling and stays separate (and SMT is not used here). If it ever moves into the engine it
does so as a new `Engine` arm at `suite/run.rs:238` behind `--experimental-factored`, per the
flag rule in `AGENTS.md:23`.

The decision diagram is a minimal reduced ordered BDD: unique table, bounded op cache, AND,
OR, NOT, exists, rename. If it grows into a general BDD library, stop.

### Can the IR be factored?

For a useful subset. `Step` (`spock_ir/src/lib.rs:360-410`) maps over directly:

| IR | Factored form |
| --- | --- |
| `Any` | union of branch images |
| `OneOf`, `Let`, `Bind` | a finite choice or intermediate variable, shared by every factor that reads it, quantified after the last one |
| `If`, `Match`, `Stop` | guard factors, disabled branches |
| `Yield` with `Update` | one equation per written slot, frame equalities for the rest |
| `Random` | refused (probabilistic) |

The engine already lays a finite-key map out as a slot per key with an explicit absent value
(`spock_engine/src/layout.rs:1-11`) and computes which next-state fields a yield writes
(`compile.rs:1849-1864`). Reuse that analysis rather than invent a second one.

Pitfalls to test, not discover:

- A choice like `n` in `pass(n)` must be one variable shared by every factor. Choosing it
  per coordinate invents transitions.
- `any p in self.flight` is a choice plus a membership guard.
- An absent map key is not `false`.
- An evaluation error must not vanish as a disabled transition.
- Unbounded collections, sequences (`fifo`), dynamic domains and recursion are refused
  explicitly, and the refusal is recorded.

Symmetry, POR and COI stay off in every arm. Comparing against them comes only after an
exact win.

## Corpus

Fix this panel before tuning the variable order or the join schedule.

| Coupling | Model | Why | Recorded distinct states |
| --- | --- | --- | ---: |
| Loose | `bench/effects/token_ring.spock` `bag` | exactness oracle | 6 |
| Loose | same, `bag_big` | local writes; best case, see below | 616,665 |
| Loose | `bench/traits/dual_pipeline_traits.spock` `dual_8`, `dual_20`, `dual_50` | independent progress, a barrier | not yet run |
| Mixed | `bench/effects/two_phase.spock` `three_rms`, `eight_rms` | local RM steps, global commit guard | 288 / 1,745,408 |
| Tight | `specs/game_of_life.spock` `four_by_four` | overlapping neighborhoods, simultaneous update | not yet run |
| Tight | `bench/effects/token_ring.spock` `fifo_big` | shared ordered queue; expected refusal | 2,446,655 |
| Negative | `specs/lost_update.spock` `two_procs` | shared counter, expected violation | violation |

Recorded counts are from `spock/bench/effects/results/2026-12-08.md:9-16`. Use
`token_ring_inline.spock` as a differential twin of the effect version.

`bag_big` does not qualify as one of the two wins. Its reached set is a population threshold,
which a BDD stores in O(N·H) nodes, so it flatters the method. Game of Life starts from every
grid, so measure its single image separately from its fixed point.

## Arms and metrics

| Arm | Set representation | Image |
| --- | --- | --- |
| A | explicit engine, JIT, packed | existing search |
| B | BDD | monolithic `next` |
| C | BDD | partitioned, quantify at the end |
| D | BDD | partitioned, early quantification |
| S | explicit, sorted | existing successors; duplicates removed per layer by sort and merge |

S is delayed duplicate detection, as in disk-based explicit checkers (Stern and Dill's
disk Murphi; TLC's disk-backed state set). The engine's seen set
(`spock_engine/src/seen.rs:1-12`) is an open-addressing hash table of whole states, so every
new state costs one random probe. S instead collects a whole breadth-first layer, sorts it,
removes duplicates and merges it against the sorted states already seen, reading memory in
order. It keeps whole states, never fingerprints, so it stays collision-free like the engine
(RFD0001). It is built in memory first; spilling to disk is in scope only if step 0 shows RSS
near physical RAM. Like the BDD arms it lives under `research/factored-next/` and does not
change `seen.rs`.

S against A answers whether random access is the cost. D against A answers the product question. C against B isolates partitioning. D against C
isolates early quantification.

**Step 0, before any BDD code.** Run arm A on the panel with `bench/perf/perf.py`, which
already records wall time and `ru_maxrss`. The recorded runs take 1 to 4 s, likely close to
the process memory floor. Scale N, H or the RM count until arm A's RSS is well above the
floor, and state the memory gate on those sizes and on the growth rate across sizes. If no
panel model reaches a size where explicit memory matters, that answers whether state-space
size is Spock's bottleneck, and the spike stops there.

Step 0 also records time per state as the model grows: wall time divided by distinct states
at each size, at one worker and at the default count, next to the seen table's size and the
machine's last-level cache size. Read it as follows.

- **Flat** per-state time while RSS grows well past the cache: hash lookups are not the cost.
  S is dropped, and the BDD arms continue only if memory alone passes the bottleneck gate.
- **Rising** per-state time once the table outgrows the cache: build S before any BDD code.
  If S removes the rise, record it and stop the BDD arms unless memory, not time, is still
  the limit.
- **RSS near physical RAM** at sizes that run in minutes: S with a disk spill is the first
  arm, and the BDD arms are measured against S as well as A.

Per run, record: exact distinct count and frontier size per depth, first violation depth and
property, wall time (relation build and fixed point separately), peak RSS in a fresh process,
peak live intermediate BDD nodes before and after each quantification, nodes in factors,
frontier and reached set, and the largest live variable support.

**Where step 0 runs: Jog, not the Mac (Josh, 2026-12-12).** The Mac is busy with other work
and cannot be kept quiet, and step 0 measures cache pressure, so a busy machine spoils it.
Run it as one job on the Jog runner, the machine `spock-perf.yml` already times on
(`runs-on: ${{ vars.CI_RUNNER || 'jog' }}`). This is a deliberate exception to the rule that
keeps heavy load off Jog: one short timing job, not an eval or mutant campaign.

- A workflow `factored-step0.yml`, used only by this spike and never merged to main. Trigger it
  by `push` to the spike's branch with a `paths` filter on `research/factored-next/**` and the
  workflow file (`workflow_dispatch` only works for workflows on the default branch). Add
  `workflow_dispatch` too for reruns once it is on a branch.
- One job, so the build and every timed run share a machine: release build of spock, then
  `just factored-step0`. `timeout-minutes: 90`, like `spock-perf.yml`.
- Before timing, print `nproc`, `lscpu` including the L2 and L3 cache sizes, `free -g` and
  the load average; print the load average again after. Report per-state time against the
  seen table's size next to those cache sizes.
- Upload the `perf.py` JSON as an artifact and write the table to the step summary, as
  `spock-perf.yml` does.
- The lane writes the workflow and the recipe; Claude pushes the branch and reads the run.
  Delete the workflow file before any PR from this spike.

The Mac's numbers would differ (Apple silicon has other cache sizes). Step 0 answers the
question for the Jog machine. That is enough to decide whether to build S or the BDD arms;
a Mac rerun is needed only if the answer is close.

Release builds, no cache. Arm A at one worker and at the default worker count. One warm-up,
seven measured runs, arms alternating, medians plus every run. Pin source SHA, compiler and
binary digest. Two fixed variable orders (current/next interleaved; grouped by component) and
one deterministic join schedule (least live support first). No per-model tuning.

On small models compare the full reached sets and successor relations. On large ones run an
untimed exact comparison where it fits. Equal counts alone are not agreement.

Recipes, in a directory `justfile`: `just factored-step0` (arm A at growing sizes, run on Jog), `just factored-sanity` (ring and controls),
`just factored-diff` (exact differential), `just factored-panel` (timed arms),
`just factored-lean` (the touched Lean module), `just factored-off` (explicit engine
unchanged).

## Lean obligation

What exists. `Rep M X` and `rep_sound` (`formal/Pipeline/Pipeline/Rep.lean:21-46`) turn
global facts, initial coverage, local facts and successor closure into `Safe M`. `checkIR`
(`formal/Pipeline/Pipeline/IR/Check.lean:61-76`, `checkIR_sound` at line 130) is the instance
over an explicit tree of IR values, using `Lowers M c` (`IR/Model.lean:197-206`) and
`Ctx.successors` (`formal/SpockIR/SpockIR/Eval.lean:738`). F0020's `checkLowering_sound`
(`Lowering/Check.lean:60`) covers Rust-exported IR through `IRSafe`.

The one-time theorem is image equality, independent of the search. For a supported context
`c`, a factored compilation `F` and a diagram `S` with denotation `⟦S⟧`:

```text
y ∈ ⟦image F S⟧  ↔  ∃ x l, x ∈ ⟦S⟧ ∧ c.successors x = .ok l ∧ y ∈ l
```

plus a separate statement that `F` reports an error exactly where `c.successors` does.

It splits into four lemmas: encoding (valid bit assignments are IR values, absent keys
included); compilation (each supported `Step` denotes its successful outcomes, errors
captured); quantifier pushing (`v ∉ FV G → (∃ v, F ∧ G) ↔ (∃ v, F) ∧ G`); and closure (the
fixed point contains `init`, is closed under `successors` and meets the local checks). The
last plugs into `Rep` with `R s x := Canon s ∧ enc s = x`, `T x := x ∈ ⟦reached⟧`, so
`rep_sound` gives `Safe M` once and for every supported model. No per-model certificate, no
`spockcert`, nothing that M12 retired comes back
(`docs/F0018-verified-pipeline-plan.md:674`).

Trust, stated plainly:

- The theorem is about a factored image defined in Lean. The Rust BDD code stays observed
  binary behavior, checked by differential against the explicit engine. That matches how
  the engine itself is treated today.
- Discharging `∀ x, T x → checks x` without listing states needs verified BDD operations in
  Lean. That is far more than a spike. The spike's Lean deliverable is the theorem statement
  and the quantifier-pushing lemma, built with `just factored-lean`.
- This bears on [#249](https://github.com/joshvera/vrai/issues/249) (semantic preservation
  through IR) as an IR-level equivalence. It closes neither #249 nor
  [#248](https://github.com/joshvera/vrai/issues/248).

## Kill criteria

| Gate | Stop when |
| --- | --- |
| Bottleneck | Step 0 finds no panel model where explicit memory is well above the floor at a size that runs in minutes |
| Exactness | Any unexplained difference in reached states, successors, errors or verdicts |
| Ring | Anything but six states for `bag`, or a breaking control that does not break |
| Sort and merge | S is slower than A at every size where A's per-state time has risen, or does not cut that rise by half |
| Early quantification | D does not at least halve peak intermediate nodes against C on both qualifying models |
| Memory | Under 4× less peak RSS than arm A on two structurally different qualifying models (not `bag_big`) |
| Time | Over 1.5× arm A's wall time on either qualifying win |
| Per-run cap | Abort a run at 4× arm A's RSS or 10× its time on the same model |
| Engine | Any reproducible slowdown of the explicit engine with the experiment off |
| Proof | Soundness needs per-model assumptions, SMT or a new trusted artifact |
| Time box | No quantitative answer after three and a half working days |

A loss on tight models alone is not a kill. It marks where the method applies. An
unexplained semantic mismatch is.

## Time box

| When | Work | Exit |
| --- | --- | --- |
| First half day | Step 0 on the panel, with the per-state time curve. Hand-write the ring's factors (no IR compiler); check `bag`, the four controls, and N=3..10 | Kill if no bottleneck, or if intermediates blow up even on the ring |
| Second half day (only if per-state time rises or RSS nears RAM) | Arm S: sort and merge per layer on the explicit successors, exact differential against A | Does removing random access fix it. If yes, record it and decide whether the BDD days still run |
| Day 1 | Minimal BDD; arms B, C, D on the hand-written ring | Does early quantification matter at all |
| Day 2 | Compile the supported IR subset; ring twins and `two_phase` against arm A | First real memory and time comparison |
| Day 3 | Tight and negative models; Lean statement and quantifier lemma; write results here | Continue, narrow the fragment, or drop |

The smallest step that can kill it is step 0: one `perf.py` run of arm A at growing sizes.

## Handoff

- Owner: not assigned. Reviewer: not assigned.
- Branch: `claude/project-thread-l7bjmz` (from `claude/project-thread-ca0wd5`), base `c452e1626db5891050e0080568019f2948b84aa9`.
- Scope: this note; later `research/factored-next/` and one Lean module. No engine change.
- Step 0 runs on Jog through `factored-step0.yml` (see "Where step 0 runs").
- Acceptance test: `just factored-sanity` reports six states for `bag` and every breaking
  control breaks; `just factored-panel` writes the medians of every arm that ran (A, S if
  step 0 calls for it, B, C, D) and the kill table filled in with measured numbers.
- Next action: step 0, including the per-state time curve. Its result decides between S, the
  BDD arms and stopping.
