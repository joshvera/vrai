# Can a factored image make larger safety checks fit?

Design for Sol's review. Implementation waits for Josh's review. No measurements
or new theorems yet. All source positions refer to Vrai `origin/main` at
[`c452e1626db5891050e0080568019f2948b84aa9`](https://github.com/joshvera/vrai/tree/c452e1626db5891050e0080568019f2948b84aa9).

**Hypothesis.** When a step touches few components, an exact symbolic frontier
can share enough structure across their combinations to halve peak process
memory on both corpus cases below, within 1.25 times the current Rust
explorer's wall time. Test growth separately by adding processes. If live
storage tracks the sum of local domains while reachable tuples multiply, a
larger instance should fit the same budget. Shared guards, correlations in the
frontier or one large intermediate can defeat this even with tiny factors.

The wiring bound in *Arithmetic tensor geometry* gives no bound on reachable
states, search cost or proof size. This experiment tests early existential
quantification in symbolic model checking. It makes no Lean speed prediction.

## Where the cost is today

Rust paths here are relative to `spock/crates/`. The CPU safety path already
streams successors. There is no global transition table to save.

1. `spock/src/main.rs:440-456` selects the explicit engine separately from
   bounded SMT. After loading a concrete `spock_ir::Program`, the suite's CPU
   path calls `spock_check::check` (`spock/src/suite/run.rs:232-261,274-284`).
   A cache hit can skip exploration entirely (`spock_check/src/lib.rs:177-206`).
2. `spock_engine/src/lib.rs:49-86` selects machine code by default on native
   hosts, or the bytecode VM on wasm or with `SPOCK_VM=1`. In `spock_engine/src/`,
   `search.rs:571-573,695-715,878-909` handles check mode, optional flattening
   and reductions, then property lowering. `run` calls `compile`
   (`search.rs:1173-1185,1217-1225`). The compiler builds bytecode entries for
   init, next and predicates (`compile.rs:462-478,539-558`). Cranelift JITs the
   model into one function with multiple entry points. `Vm::run` dispatches
   to that function or the interpreter with the same emission callback
   (`vm/native.rs:1-13`, `vm.rs:450-467`).
3. `Search::initial` seeds a breadth-first search. `Search::levels` expands
   small frontiers inline or hands ranges to workers. New IDs are sorted by
   earliest parent and emission position for deterministic traces
   (`search.rs:1-10,1558-1597,1692-1768`). For each parent, `expand_level`
   normally runs `compiled.next`, batches successors and checks for deadlock
   on zero emissions (`search.rs:3777-3840,3912-3938`). `Look::look` handles
   constraints, insertion and violations (`search.rs:3688-3748`). The shared
   seen set compares full or exactly packed states (`seen.rs:1-6,21-34`).

**Proposed entry.** Add an experimental, default-off `--experimental-factored`
route at suite dispatch, bypassing GPU and the report cache. In Rust
`spock_engine::factored` consume the lowered program at the boundary where
`checked_inner` calls `run` (`search.rs:907-908`), before allocating the explicit
seen set (`search.rs:1296-1306`). Replace the whole level loop on this route.
Feeding tuples back through `Look` would still store the product. Keep the
default compiler, JIT, worker loop and state layout untouched, with no factor
construction, instrumentation or per-state branch when off.

## Exact image

Start with finite, concrete, single-worker safety checks with assumptions,
state invariants and ordinary deadlock checking. Refuse unsupported IR or
settings, including constraints, terminal predicates, step or temporal
properties, symmetry, views, reductions and bounded searches. A refusal,
resource limit or evaluation error cannot produce a safe answer. For example,
filtering constrained successors before testing invariants would already
disagree with `search.rs:3717-3724`.

Use a small Rust arena of reduced ordered multi-valued decision diagrams.
Each node tests one finite cell, with a child for each legal value and Boolean
leaves. Split maps by key and bounded sets into membership bits. Interleave
old and new cells in component order, then field order. Intern nodes by full
structural equality, collapse identical children, memoize Boolean operations
and reclaim unreachable nodes between levels. This supports exact union,
difference, intersection and existential projection (OR the children) without
an SMT solver or BDD dependency.

For each action alternative and finite choice binding `a`, lower its enabling
conditions, updates and unchanged-cell equalities to Boolean factors `f[a,i]`.
Use membership guards for choices from state-dependent sets. All updates
share the same choice and read the same old state. Keep any shared temporary
`z` until its last use. With old cells `x` and new cells `y`,

```text
R(x,y)     = OR_a (exists z. AND_i f[a,i](x,y,z))
Image(F,y) = OR_a (exists x,z. F(x) AND AND_i f[a,i](x,y,z))
```

Start each alternative with the exact frontier `F`. Conjoin guards first,
then update and frame factors in cell order. After each join eliminate any
old cell or temporary absent from all remaining factors. This uses
`(∃v. P ∧ Q) ↔ ((∃v. P) ∧ Q)` when `v` does not occur free in `Q`.
Never eliminate a result cell. Union alternatives, rename
new cells to old, subtract the exact visited set and add the fresh frontier
to visited. Start both sets at the nonempty exact init set. Stop at an empty
fresh frontier.

Check assumptions first. Compile invariants to diagrams too and test each
frontier for intersection with any negated invariant. Track evaluation errors
under their actual path conditions, respecting short circuiting. An error on
an enabled path must never turn into a disabled choice.
Detect deadlocks per source via `F ∖ {x | ∃y. R(x,y)}` when enabled. A
self-loop counts even if it adds no fresh state. Count raw generations from
init and enabled source/choice pairs before union, preserving duplicate
emissions. Require one output per fully resolved enabled choice. For a
violation, rerun explicit search to recover the existing ordered witness and
counts, charge that cost and require agreement on failure and depth. Treat
disagreement or incomplete replay as inconclusive and fail the experiment.

## Cases and falsification

**First break a lossy reconstruction.** Use `spock/examples/effects/token_ring.spock`
`bag`, N=3 (lines 20-39, 87-118, 135-146). Write `Hᵢ` for holder i with
empty flight and `Fᵢ` for no holder with a token addressed to i. Init and the
six expected edges give the cycle
`H₀ → F₁ → H₁ → F₂ → H₂ → F₀ → H₀`.

Take the image of all three flight states. The holder vectors are exactly
`{100,010,001}`, with empty flight. Every pair projects to `{10,01,00}`.
Joining all three pairs adds a fourth vector, **000**. Require this broken
control to produce the extra state. Intersect it with the global condition
`sum(has) + |flight| = 1` and require exactly the three original states.
The declared `at_most_one` alone misses the error. In the opposite direction
all three real flight states have `has = 000` and must survive.

Check all 64 subsets of the six states against the cycle, including the
empty set. The exact image must pass without injecting conservation as a
filter. Conservation alone cannot catch delivery to the wrong node. Also
mutate pass to retain the holder on send. Delivery then creates two holders
and both explorers must report the invariant violation after two steps.

**Larger cases.** Counts are recorded TLC distinct states for sizing only
(`spock/specs/tlc_answers.json:1055-1065,2223-2233`). Measure Rust afresh.

| Model under `spock/specs/` | TLC distinct | What stresses the image |
| --- | ---: | --- |
| `simple_regular.spock` · `eight` (17-22, 38-69, 87-93) | 277,726 | Eight local register, result and program-counter triples interleave. A read sees one neighbor. The all-done guard and self-loop test global enabling. |
| `key_value_store.spock` · `small` (13-22, 39-54, 82-114, 135-152) | 3,409,605 | Three transaction snapshots vary across two keys. Writes are local but commit updates the store and other transactions' missed sets. This tests whether correlations erase the gain. The medium model adds symmetry. |

## Measurement and stop rules

1. **Establish equality before timing.** In separate untimed runs compare
   decoded init sets, every reachable source's successor multiset, exact
   frontiers by depth and final visited sets against explicit JIT search.
   Stream sorted canonical values for comparison. Require equal raw verdict,
   checked properties, distinct and generated counts, depth and failure
   trace. Include a disabled action, duplicate alternatives, empty init,
   a deadlock and an error in both taken and untaken branches. Any missing
   or extra edge, hidden error or discrepancy stops the spike. Counts alone
   cannot pass this gate.
2. **Pin two binaries.** Copy locked release binaries for this base and the
   candidate outside the build tree. Record both SHAs, binary and input
   hashes, Rust version, build flags, OS, CPU and RAM. Compare base explicit
   (A), candidate flag off (B) and candidate flag on (C) on identical inputs.
   Use one isolated Linux core, one worker, no cache, GPU or reductions,
   default packing and native JIT for explicit runs. Use one warmup per
   variant then nine fresh-process triples rotating ABC, BCA, CAB. Cap each
   process at 8 GiB and 600 seconds. Record every refusal, timeout and OOM
   as a failed comparison on the required cases.
3. **Measure end to end.** Record monotonic wall time from launch through
   exit, including compilation, and per-child peak RSS in KiB from Linux
   `wait4`. Retain raw results and report median paired ratios and ranges
   for C/A and B/A. Recheck verdicts and counts every run. Separately log
   frontier cardinalities, peak live nodes, allocated bytes and largest
   intermediate. Repeat C with elimination delayed until each alternative
   is complete to isolate the effect of early elimination. If the delayed
   run ties or beats C on both measures, diagram sharing alone could explain
   the gain over A.
4. **Test scaling.** Vary only `simple_regular` N through 4, 6, 8 and 10.
   From 4 to 8 the sum of local domain sizes doubles. Require peak live
   diagram bytes across factors, intermediates and sets to grow at most
   3× while distinct states grow at least 10× to support near-additive
   storage on this range. Apply the same growth test separately to median
   exploration time excluding setup. Report both results even if C beats A.
   A size only C finishes is a capacity observation until equality is checked.
5. **Decide.** Stop if either named case has median C/A peak RSS above
   0.50 or median C/A wall time above 1.25. Reject any confirmed default
   slowdown. Also compare B/A on `spock/bench/perf/models.txt` for JIT
   and VM, following
   `.github/workflows/engine-perf.yml:1-18`. Alternate AB and BA for ten
   pairs per model and backend. For any median B/A time increase, repeat
   with 22 balanced pairs and block if the 95% bootstrap interval for the
   median paired ratio lies above 1.00. An unresolved increase blocks promotion.
   A win earns further investigation only. Keep the flag and help text
   experimental until a model demonstrably breaks the check and full-corpus
   CI is clean. Refusals provide no passing evidence.

## One Lean obligation for the supported fragment

Follow [F0018](../F0018-verified-pipeline-plan.md) lines 31-44, 223 and
682-687. M12 retired the per-model Spock certificate checker. Keep that
boundary. All Lean paths below are under `formal/Pipeline/Pipeline/`.

Prove once for every accepted factorization and valid encoding that when
`c.successors x = .ok ys`, for every output `y`,
`R(x,y) ↔ y ∈ ys` in decoded IR values. Prove the factor compiler preserves
guards, choices, frames and updates, including encoding validity and error
behavior. Prove the scheduled joins denote `Image` by induction using the
last-use condition. Both directions matter. Dropping a step can hide a bug,
and adding one can hide a deadlock.

Under `Lowers M c` (`IR/Model.lean:198-206`), reuse the pattern of
`checkIR.rep` (`IR/Check.lean:61-76,117-132`). Take `X = SpockIR.Val`,
representation `Canon s ∧ enc s = x` and `T x` membership in the decoded
fixed point. Establish global assumptions and nonempty init, init coverage,
local invariants and required successor existence. Image closure gives
`step`. Show every member passes its checks and apply `rep_sound`
(`Rep.lean:21-28,42-46`) for `Safe M`. This theorem would cover the Lean
definitions. Equivalence of the Rust implementation remains an empirical
check unless separately proved.

## Review sequence

After Josh's review, the parent owns local execution and obtains independent
review at each milestone. Update ownership here before delegating.

- [ ] **Exactness first (local).** Review the ring controls and differential
  results before accepting the experimental Rust path. Put any future
  repeatable invocations in the root `justfile`.
- [ ] **Cost (local).** After equality, review the pinned comparison and
  stop rules before investing in Lean.
- [ ] **Soundness (local).** If the spike survives, review the generic
  theorem and axiom audit separately. No per-model certificates, preprint
  formalization or approximation.
