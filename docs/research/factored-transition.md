# Can a factored image make larger safety checks fit?

Design for Sol's review. Implementation waits for Josh's review. No measurements
or new theorems yet. All source positions refer to the original `origin/main` base
[`c452e1626db5891050e0080568019f2948b84aa9`](https://github.com/vrai-lang/vrai/tree/c452e1626db5891050e0080568019f2948b84aa9).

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

## Admission before dispatch

Add a default-off `--experimental-factored` flag to `spock check`. Apply two
allowlists. Refuse anything outside them with a nonzero exit and a reason.
Never substitute another engine, a cached report or a partial success.
A refusal, resource limit or evaluation error cannot produce a safe answer.

1. **CLI.** Accept ordinary CPU checking with one worker, selection and
   standard report options (`spock/src/suite/mod.rs:28-62`), config
   selection, `--no-cache` and `--no-gpu`. Bypass
   the cache unconditionally. Validate before `check_one` or `suite::inspect`
   can return early. Conflict with `--cover` (including cases and walks),
   `--arms`, `--certificate`, `--ir-json`, `--ir`, `--symbolic`, `--gpu`,
   `--coi`, `--por`, `--reduce` and `--max-distinct`. Check effective GPU and
   budget settings from config too (`spock/src/main.rs:425-456`,
   `spock/src/config.rs:39-50`). Reject abstract inputs before the suite's
   automatic proof route (`spock/src/suite/run.rs:237-251`).
2. **Model.** Inspect the selected original `spock_ir::Model` before
   transformations (`spock_ir/src/lib.rs:666-741`). Admit only finite,
   concrete, stateful models with supported init and next, assumptions,
   invariants, `inductive` predicates and the deadlock switch. Require all
   other model settings false, empty or absent apart from name and source span.
   Reject unsupported operators, random steps, assumptions-only models,
   state and step constraints, terminal predicates, step and temporal
   properties, fairness, symmetry, views and **all refinements**. In
   particular, `Refinement.images` can expose an error in a spec branch
   even if another branch matches (`spock_ir/src/lib.rs:827-837`,
   `spock_engine/src/compile.rs:522-532`, `spock_engine/src/search.rs:468-488,528`).
   Recheck the lowered program before dispatch. Require the empty auxiliary
   plans of `spock_engine/src/properties.rs:327-346`, including no initial
   predicates or unchecked properties. Refuse any check missing an exact
   translation, including generated type checks and F0014 commit checks.
   Admit the finite effect binds in `token_ring/bag` and the commit controls
   below. Refusing any of them fails the experiment.

In `spock_engine::factored` consume the admitted lowered program where
`checked_inner` calls `run` (`spock_engine/src/search.rs:907-908`), before
allocating the explicit seen set (1296-1306). Replace the whole level loop.
Feeding tuples back through `Look` would still store the product. Keep the
default compiler, JIT, worker loop and state layout untouched, with no factor
construction, instrumentation or per-state branch when off.

## Checks the factored route must preserve

Paths here are under `spock/crates/spock_engine/src/`. Evaluate constants in
order and check their declared ranges before evaluating assumptions in order.
Distinguish a false assumption from an evaluation error (`compile.rs:462-469,818-846`,
`search.rs:1245-1247,1486-1507`). Require successful, nonempty init
(`search.rs:1578-1597`).

For each emitted initial or successor state, check generated field ranges
before user predicates. Include nested values, map keys and values, and keys
outside the allocated slots (`types.rs:116-161,186-205`,
`search.rs:514-534,548-565,1659-1664,3302-3310`). Test the raw output before
restricting it to representable cells. Preserve an invalid output as a named
field invariant violation with its full witness. Silently dropping it would
remove an edge. Next, test `model.invariants` in order, then append and test
each `model.inductive` ID absent from the list so far (`compile.rs:503-510`).
This checks reachable states only. It makes no claim of inductiveness.

**F0014 commit rule.** Preserve each committing bind and any commit point
left by handler inlining. Constructors are exempt
(`spock/crates/spock_ir/src/lib.rs:332-355`). Where the check can fire,
the compiler compares emission counts before and after each result's
continuation (`compile.rs:1441-1452,1478-1498,1600-1662`,
[F0014](../F0014-effects-and-certificates.md) lines 177-188).

For every source and execution prefix reaching a committing operation, keep
the call site, bindings, returned handler and result fixed. For **each**
successful return, ask whether **some** choice in its remaining continuation,
including enclosing binds, emits a state. Check raw emissions before union,
projection or visited subtraction. A stutter or duplicate counts. One blocked
choice is fine if another choice in that continuation emits. A different
return or sibling action cannot supply the emission.

If the continuation finishes normally with zero emissions, record
`ErrorKind::Undefined` with the caller and operation names. Preserve an earlier
evaluation error instead if the continuation aborted. Check nested commits
independently. An operation returning no results creates no such obligation.
In `bag`, an empty flight disables `Net.recv`. Each successful receive and
each `Net.send` result leads to a state, and `Net.new` is a constructor
(`spock/examples/effects/token_ring.spock:25-39,88-118,140-146`).

## Exact image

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

**Preserve errors before scheduling joins.** At each evaluation point `p`,
form `E_p = reaches_p ∧ fails_p`. The prefix `reaches_p` records successful
earlier evaluations, prior guards, branch choices, bindings and short circuits
up to that point (`compile.rs:275-288,1096-1135,1200-1205`). Evaluate a choice
domain before requiring a member. A later guard, empty domain or lack of a
yield cannot erase an earlier error. Test each error factor over the current
frontier and choices bound so far, independently of the final enabling
condition. Apply the same rule to init without a source state, and to
constants, assumptions and predicates. Include the generated zero-emission
test at each continuation return, even when every expression succeeded.
Any reachable error blocks success even when another alternative yields.

Use checked signed 64-bit `Int` arithmetic. Overflow and zero divisors fail.
Division truncates toward zero. `i64::MIN / -1` overflows while
`i64::MIN % -1` is zero (`rt.rs:282-309`,
`formal/SpockIR/SpockIR/Eval.lean:58-62,336-344` from the repository root).

For the successful image, start each alternative with the exact frontier
`F`. Join guards, update and frame factors in cell order only after preserving
the prefix checks. After each join eliminate any old cell or temporary
absent from all remaining factors, including pending checks. This uses
`(∃v. P ∧ Q) ↔ ((∃v. P) ∧ Q)` when `v` does not occur free in `Q`.
Never eliminate a result cell. Union alternatives, rename
new cells to old, subtract the exact visited set and add the fresh frontier
to visited. Start both sets at the nonempty exact init set. Stop at an empty
fresh frontier.

Compile the ordered state checks to diagrams too. Preserve their failure
conditions before eliminating cells or subtracting visited states.
For sources whose expansion completed without error, detect deadlocks via
`F ∖ {x | ∃y. R(x,y)}` when enabled (`search.rs:3912-3935`). A
self-loop counts even if it adds no fresh state. Count raw generations from
init and enabled source/choice pairs before union, preserving duplicate
emissions. Require one output per fully resolved enabled choice.

## Who selects the first failure

**Factored search detects the first failing phase or level.** Check setup,
then init, then successive source frontiers, starting with level zero for
the initial parents. Attribute a bad successor to the expansion that produced
it. Before replay, freeze the failure candidates for that phase or level,
including the source where applicable, failing check or operation site,
kind, diagnostic and offending output if any. Retain candidates across all
parents, even if one parent's evaluation failed. Never pick a winner by
diagram traversal order.

**Explicit replay owns ordering.** On failure rerun uncached, single-worker
explicit search from the start on identical inputs. Init emissions determine
initial discovery order. Each subsequent frontier is sorted by earliest
discovery position, first parent index, then emission index. Replay selects
the first problem in that order, including an earlier emitted violation
before a later generation error (`search.rs:1-10,1571-1597,1609-1667,1754-1768,3912-3918`).
Use replay's witness, truncated counts and reported depth. Depth measures
the deepest state counted by the stopping position and can increase during
the failing expansion (`search.rs:1747-1750,3237-3267,3283-3324`).

Require the replay stop to match the independently detected phase or source
level and a specific frozen candidate on all applicable fields. Capture the
source level and failure site at the replay stop if the public report lacks
them. Charge the entire rerun to the experiment. A missing match, a replay
that passes or an incomplete rerun is inconclusive and fails the experiment.
If factored search passes and the baseline fails, fail the comparison
immediately without replay.

## Differential controls

Run these against the explicit JIT before timing. Check the independent
failure candidates before replay, then compare the final ordered report
against the baseline through its first problem.

**Commit controls.** Use `spock/crates/spock_engine/tests/effect_reduce/commit.spock`
(5-6, 25-28, 43-92) and the assertions in `spock_engine/tests/traits.rs:637-648`.
Require `ok` to pass. In `gap`, after a post, `Net.recv` returns a message
but the continuation chooses from the empty type `Gap`. Require an error containing
`State::deliver_gap did Net.recv and then took no step` despite other enabled
actions and disabled deadlock checking. Also require `once` to fail on a
repeat delivery, naming `State::deliver_once`. In a separate one-step check
of `once`, start from the state after posting 1, delivering it, then posting
0 and 1. Both are buffered. The emission for 0 must not hide the commit
error for 1.

**Parent order control.** Let `x: 0..=3`. Emit initial states 0 then 1 in
two ordered `any` arms. Each parent yields `x + 2`. Name the invariants
`avoid_two` and `avoid_three`, each excluding just its named value. Reverse
only the init arms. Both factored runs must find the same two candidates
at source level zero. The first report must name `avoid_two` with trace
`0 → 2`, the reversed one `avoid_three` with trace `1 → 3`. Both count three
distinct states, three generated and depth two
(`compile.rs:1200-1205`, `search.rs:1581-1597,1692-1697,1747-1750,3261-3283`).
As a negative control, remove the replayed candidate from the frozen set
and require mismatch.

| Input | Required result |
| --- | --- |
| A constant divides by zero before a false assumption | Constant evaluation error before any assumption or init result. |
| False assumption with empty init, then the same model with a true assumption | Assumption violation first, then empty-init error in the second run. An assumption that divides by zero gives an evaluation error. |
| Boolean initially false, stuttering next, only `inductive = [State::must_be_true]` testing that bit | Named invariant violation at init. Starting true passes. Add an earlier failing ordinary invariant and require its name instead. |
| `x: 0..=1` initially zero, next chooses either `self` or a state with `x = 2` | `State.x: 0..=1` invariant violation with trace `0 → 2`. Keeping just the representable self-loop would falsely pass. |
| `x: 0..3` initialized to 5, then a separate run starting at 0 and incrementing | Both violate `State.x: 0..=2`, with trace lengths 1 and 4. Include a false invariant on the bad state to check precedence. |
| Map with key range `0..2` gaining key 2, or a nested value exceeding its range | Field violation with the offending entry intact. A constant outside its declared range instead gives an error at its declaration. |
| Only disabled alternatives, then add a self-loop | With deadlock checking on, deadlock then success. With it off, both pass. Two identical self-loops generate two steps but no new state. |
| `d: 0..=1` initially zero, one valid self-loop plus an alternative computing `let q = 1 / self.d` before `require self.d != 0`, then writing `q` to `d` | Division by zero even with the self-loop. Move the require before the let and require success with only the self-loop. Repeat in init with a local zero divisor and a valid sibling initial state. |
| Stuttering at `d = 0` with invariant `self.d == 0 \|\| 1 / self.d > 0` | Short-circuit success. Reverse the operands and require a predicate evaluation error. |
| Evaluate `i64::MIN / -1` and `i64::MIN % -1` in separate predicates | Overflow error for division and a successful equality to zero for remainder. |

Existing explicit controls include `spock_engine/tests/loops.rs:79-101`
(failing let or domain before a guard), `spock_engine/tests/types.rs:35-75,87-114,128-144`
and `spock_engine/tests/assumptions.rs:93-123` under `spock/crates/`.

**Refusal tests.** Exercise each excluded CLI mode and model setting
separately, including config-only GPU and state limits, an abstract model,
and a refinement whose spec errors on one image branch alongside a matching
step. Isolate `images = Some(...)` in a typed IR fixture so a separate
property rejection cannot mask the omission. Require an explicit unsupported
reason, nonzero exit, no verdict, no cache hit and no output from the
conflicting mode (including certificate, IR or case files). A flagged
unsupported input must never count as a passing differential.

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
   frontiers by depth and final visited sets against explicit JIT search
   on completed searches. Use the differential controls above for failures.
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

## Generic Lean soundness obligations

Follow [F0018](../F0018-verified-pipeline-plan.md) lines 31-44, 223 and
682-687. M12 retired the per-model Spock certificate checker. Keep that
boundary. Relative Lean paths below start at `formal/Pipeline/Pipeline/`.

Let `I` and `T` denote decoded membership in the factored initial set and
final visited set. Prove the following once for the admitted fragment.

1. **Evaluation succeeds.** From factored success on program `P` derive
   `SpockIR.Ctx.load P = .ok c` for the context used throughout, including
   successful evaluation of every constant. This is trivial for the current
   constant-free lowering (`IR/Model.lean:106-112,189-190`). In that context
   prove all four facts below by preserving evaluation prefixes. Include
   errors on alternatives without outputs and errors after a valid output
   (`formal/SpockIR/SpockIR/Eval.lean:422-428,460-482,722-744`). Establish
   encoding validity and generated range checks separately.

   - Every assumption `f` satisfies `closedPred c f = .ok true`.
   - `∃ xs, c.initStates = .ok xs ∧ xs ≠ []`.
   - `∀ x, T x → ∃ ys, c.successors x = .ok ys`.
   - For every `x` in `T` and each effective invariant `f`,
     `c.predicate f x = .ok true`.

2. **Membership agrees.** For each successful init evaluation prove
   `∀ x, I x ↔ x ∈ xs`. For each valid input `x` with
   `c.successors x = .ok ys` prove `∀ y, R(x,y) ↔ y ∈ ys`. Show that
   guards, choices, frames and updates preserve both directions and that
   scheduled joins denote `Image` by induction on last-use elimination.
   Dropping a step can hide a bug. Adding one can hide a deadlock.
3. **Safety follows.** Under `Lowers M c` (`IR/Model.lean:198-206`), use
   the success witnesses with `Lowers.init` and, for canonical represented
   states, `Lowers.next`. Neither lemma supplies evaluator success. Follow
   `checkIR.rep` (`IR/Check.lean:61-76,81-114,117-132`) with `X = SpockIR.Val`
   and `Canon s ∧ enc s = x`. True assumptions and error-free, nonempty
   init give `Rep.global`. Use `I ⊆ T` for init coverage. Error-free next,
   true invariants and successor existence when required give `Rep.local_`
   (`Model.lean:104-118`). Image closure gives `step`. Show every member
   passes its checks and apply `rep_sound` (`Rep.lean:21-28,42-46`) for `Safe M`.

For effects, `Safe F.subst` alone leaves the commit rule open. To claim
`FxSafe F`, also establish `F.wfB = true` and show the per-result checks
imply `F.strandsAt s = false` for every reachable substituted state.
Apply `committed_of_check` for `F.Committed`
(`FxCommit.lean:29-42,271-296`, `FxVerify.lean:25-30`). This is a separate
obligation from successor membership. A stranded return contributes no edge.

The current Lean lowering emits `inductive_ := []` (`IR/Model.lean:125-132`).
Keep the extra Rust predicates in the differential gate. The existing
`Lowers.invs` covers the model's invariants and cannot justify omitting
those additional checks. This theorem would cover the Lean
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
