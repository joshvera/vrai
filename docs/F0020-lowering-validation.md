# F0020: Validating spock's lowering per model

Status: implemented and proved end to end for a growing subset. The spike (unproved lift and
normaliser) still runs for every model; the proved check (`checkLowering`, section "Proved
check") passes for 203 corpus models, listed in `ci/lowercheck_proved.txt`. Since the elab
cutover, `E` is the typed translator's model (`Tr.Frontend.tr`, over the source graphs that
`surface_ast_dump` writes); the text below names `elabModel` where the encodings are the ones
the translator inherited from it.

## Purpose and scope

The Lean pipeline (F0018) proves verdicts about `elabModel`'s reading of a `.spock` file. The
Rust engine checks the IR that `lower.rs` produces for the same file. Nothing proves the two
are the same model. This note designs a per-model translation validation: a Lean check, run
in CI on every corpus and test model, that the IR `lower.rs` emitted means what `elabModel`
says the file means. `lower.rs` stays unverified; each of its outputs on the corpus is checked.

Scope, as decided (Josh, Dec 10): CI only, with the Lean toolchain. No change to spock: the
check reads the IR that `tools/spock/ir_dump.rs` already exports. No certificate in spock, no
`spock check --verify`, no bundled checker.

What it adds over today's `elabdiff.py diff`: the diff compares the two sides on at most 300
reachable states and 200 sampled ones. The check, once proved, covers every state.

The [experimental scalar certificate](../formal/experimental/scalar/README.md)
uses the recognized scalar export and #273 coverage to prove the named source
invariant for one request. The recipe checks the captured IR outside the kernel
and trusts binary execution. The scalar admission proof is specific to this family.

The [experimental certified run](certified-run.md) for #273 requires the
proved lowering check for both pass and violation reports. The opt-in build
checks the cover or replays the named violation on the accepted model.
The ordinary build stays unchanged. The theorem and trust list explain
the roles of the recording frontend, compiler and invocation collector.

## Why not compare the two IRs

The proved lowering `IR.lowerModel` (F0018 M3) maps Typed TLA to `spock_ir`, so a first idea is
to compare `lowerModel (elabModel file)` with spock's IR. They differ in structure, not in
names:

| spock's IR | `elabModel`, then `lowerModel` |
|---|---|
| structs, field projections, `Update` with paths | right-nested pairs, `fst`/`snd` chains, rebuilt tuples |
| variant constructors with type ids, `match` | `inl`/`inr` ladders, `matchSum` chains |
| functions and actions called (`Call`, `Bind`) | inlined; a recursive function is inlined once, as `elabModel` does, and bound by a `letRec` at its first nested call (`SimRec`) |
| constants as expressions over `Const` | evaluated, as literals |
| `x in maps(D, R)` | one choice per key of `D` |
| `Domain.type`, `len`, `is_empty` | literal sets, `setCard`, `== {}` |
| `enabled(a(args))`, outcomes read up to the first | `enabledOf` of the inlined action: short-circuit `or`, `and`, `exists` |

Making `lower.rs` emit the Lean layout would slow the engine (pairs for structs, inlined calls)
and break parity with upstream spock. It is ruled out.

## Design

Three parts, all in Lean.

1. **`lift : spock_ir.Program → Model`** reads spock's IR as a Typed TLA model, in the layout
   `elabModel` uses (table above). It is a structural recursion on the IR, with the program's
   type table for arities and constructor counts.
2. **`norm`** on Typed TLA: drop `let x = y` aliases, evaluate closed subterms to literals, drop
   `true` conjuncts and requirements, flatten `any`, read `let x = e; ret x` as `ret e`, and
   rename binders in order. Both sides are normalised; the check is equality.
3. **The check**: `norm (lift P) = norm (elabModel file)` part by part (assumptions, init,
   next, invariants, the declared-types invariant, constraints, step constraints, step
   properties, deadlock).

Proposed theorems:

    lift_sound : lift P = some M → LowersB M (ctx P)
    norm_sound : evalM / evalActionM agree on e and norm e (on actions: same successors, same error flag)
    check_sound : check file P = true → LowersB (elabModel file) (ctx P)

`LowersB` is `IR.Lowers` (F0018 M3) with `enc` replaced by the relation `back x = s`
(`Surface/Diff.lean`'s `back`, which already maps spock's values into `elabModel`'s layout:
structs and tuples to right-nested pairs, constructors to `inl`/`inr` ladders). With
`rep_sound`, a closure check on spock's own states then gives `Safe (elabModel file)`. The
remaining trust for an engine verdict is the engine against `SpockIR.Eval`, which the walk diff
tests (`spockir.yml`).

`lift` must be faithful to `SpockIR.Eval`, not to `elabModel`: where `elabModel`'s encoding is
right only for in-range values, the lift must not copy it. The spike copied `elabModel` in two
places where this matters (below).

## Spike results

Corpus at vrai `567ae15` (spock/ copy), 261 models, 238 accepted by `elabModel`. After six
rounds on the lift (about four hours):

| outcome | models |
|---|---|
| every part equal after `norm` | 218 |
| differ | 11 |
| lift refuses (nested patterns 7, `remove` 1, sequence comprehension 1) | 9 |

The 11 differences are four `elabModel` idioms the lift does not copy yet: nested tuple
patterns in `let` (5), `flatten` of a comprehension unrolled (5, with `allocator` variants),
a pattern binder's bindings repeated in a comprehension's filter (1). None is a semantic
difference.

**Simulated `lower.rs` bugs.** 100 one-node mutations of matched models' IR (an operator
swapped, an integer literal incremented, a field index shifted), in the actions and functions
the check compares: 95 make the check fail. Of the five that pass, the one inspected changes
an assumption `BOUND >= 0` to `BOUND >= 1`, which still holds (an equivalent mutant). Mutations
in temporal properties, fairness and refinement mappings are not caught, since `elabModel`
does not read those (the check covers `Model`'s safety parts).

Cost: 30 ms median per model (decode, elaborate, lift, normalise, compare), 50 s for the
corpus. One model takes 38 s (`reachability_test all_graphs`: a closed set of graphs folded to
a literal); folding needs a size cap.

**A wrong verdict found.** `elabModel` counts a set over a range type as `cardOf` over the
range's values, so it ignores members outside the range. spock lets such members into a
range-typed set expression (`self.s | {5}` with `s: Set<0..2>`) and counts them. On
`research/lowering-cert/range_len.spock` spock reports the invariant violated and
`elabModel`'s model is safe. `elabdiff.py diff` flags it; the unproved lift matched it,
because it copied `cardOf`. The proved lift will read `len` exactly, so `elabModel` has to
count exactly too. 14 of the 218 count over a range type; 35 more count over Bool or atom
types, where `cardOf` is exact because values cannot leave those types (a typing lemma on
`SpockIR.Eval`). Reported to the F0019 thread. Fixed there: `elabModel` now writes `len` as Typed TLA's
`setCard`, which counts exactly, and the lift follows.

## Proved check

Implemented in `formal/Pipeline/Pipeline/Lowering/`; every theorem below uses Lean's three
axioms only (`scripts/axioms.lean`).

**Statement.** `checkLowering_sound (h : checkLowering c E = true) (hS : IRSafe c) : SafeC E`,
which is `Safe E` when `E` is plain (`safeC_iff_safe`). `c` is spock's IR program (`ir_dump.rs`), loaded; `E` is `elabModel`'s model.
`IRSafe c` is the IR program's verdict in `SpockIR.Eval` with the constraint semantics of
`SpockIR/Constraint.lean`. Assumptions hold, `init` succeeds and at least one initial state
passes the state constraints. Step constraints filter the steps. Excluded initial states and
successors must still satisfy the invariants. Every IR-reachable state is within its
declared types (`InTy`, spock's RFD0001 check, which `SpockIR.Eval` itself does not perform),
steps without error, satisfies every invariant, satisfies each step property on its steps
that change the state and, when deadlock is checked and it is not terminal, has a successor.
Step properties synthesized for refinements (`refines … via …`) are refinement checking's and
are left out (`Program.ownStepProps`). The direction is one way: a model
checker right about the IR is right about `E`. Nothing is claimed when the IR verdict fails.

**Pieces.**

| step | theorem | content |
|---|---|---|
| L2 | `VT`, `bk`, `VT.eqv` | IR values in `elabModel`'s layout (`bk`), value typing, int and range types as one type (`tyEqv`) |
| L3 | `liftP_sound`, `liftU_sound`, `sim_minMax`, `sim_lenCard`, `sim_rangeSetExcl`, `sim_rangeExclDiff`, `sim_subsets`, `sim_unionAll`, `sim_setMaps`, `sim_matchE` | expressions: an IR expression that evaluates to `w` lifts to a term evaluating to `bk w` under `elabCfg` (checked i64, fuel `recDepth`); consecutive updates at one map key (the same local, literal or constant, or a field or component of such) are one `mapUpdate` of the entry (`updsO_index_group`); `min`/`max` of a set of integers as `elabModel`'s `choose x \in s : \A y \in s : x <= y`; `len` of a set, or of a map's keys, as `setCard`, and `len(s) == 0` as `s == {}`; `lo..<hi` as `elabModel`'s `rangeExcl`; `subsets`, `flatten` and `maps(D, R)` as sets as Typed TLA's `powerset`, `bigUnion` and `setMaps`; a map literal as `mapUpdate`s from the empty map (`sim_mapLit`); a `match` expression on a variant with flat constructor arms as `elabModel`'s chain of sum matches (`Pattern.lean`); a set comprehension over two binders, the first over a type, as `elabModel`'s union over the type's values (`sim_setOf2`); `enabled(a(args))` as `enabledOf` of the action's lift (`sim_enabled`, below) |
| L4 | `liftS_sound`, `simS_match`, `simS_reqLet`, `simS_maps` | steps with a continuation: `let`, `oneOf` (from `maps(D, R)` with closed keys: one choice per key, then a `mapUpdate` chain from `mapEmpty`, as `elabModel` writes it), `any`, `if`, inlined action calls (`bind`), and `match` on a variant whose patterns are wildcards or constructors of variables and wildcards (one `isCtor` branch per constructor, as `elabModel` writes it); `require let K(..) = e` (a match of one constructor arm and a stopping wildcard) as that constructor's branch alone |
| L4e | `liftSW_en_sound`, `sim_enabled` | `enabled`: the IR reads an action's outcomes in order up to the first successor (`firstOk`), `elabModel`'s `enabledOf` evaluates the action's lift left to right with short circuits. They agree (`EnS`) on the forms the restricted lift takes: `let`, `oneOf` over a domain in the IR's order (`SimD`'s increasing list), `any`, `if`, and calls of actions in tail position, whose rest `dropTail` drops as `elabModel` inlines them; the IR finds all of a callee's successors before continuing, so a non-tail call, `match` and a choice of a map are refused |
| L6a | `lifted_safe` | `IRSafe c` gives `SafeC` of the lifted model, constraints, step properties and terminal predicate included; its first invariant is the state's declared types in `Surface.tyOk`'s shape (`tyOkT`, `tyOkT_sound`: ranges, sets, sequences, maps, tuples, structs, variants) |
| L5 | `aeqE_sound`, `aeqA_sound`, `Alias.aeqRight_sound`, `safeC_iff` | the lifted model and `E` are compared up to bound names, variables bound to a defined variable (`let p = self`), closed call-free subterms with equal values, and `let x = e; let y = x; … ret y` against `ret e` (`retsVar`); models equal part by part, constraints, step properties and terminal included, have the same `SafeC` (`safeC_iff`) |
| L6 | `checkLowering_sound` | the above composed |

**Tuple locals in Spock 0.18.** When destructuring an existing tuple local, Spock now
projects directly from it. The translator still binds a temporary in `State::each`
(`mc_reachability`) and in the inlined pure helper `State::decide` (`stale_shrink`).
If direct action comparison fails, `Alias.aeqRight` retries after substituting defined
variables on the translator side, including in leading expression lets. This also covers
the [six alias cases](../research/lowering-six/README.md). Substitution avoids capture,
and an undefined read remains even if its result goes unused. `eval_eliminateLets` preserves
the expression result, including errors. `eval_eliminate` preserves the ordered candidate
list and error bit. The spike's unproved normaliser plays no part in this proof.

**CI.** `ci/lowercheck.py PIPELINE graphs.jsonl IR_DIR OUT --proved ci/lowercheck_proved.txt`
lifts every model `pipeline trcensus` accepts (`pipeline lowercheck GRAPHS SPEC MODEL IR`) and
fails unless the proved check passes for exactly the listed models. A recursive function's
`letRec` is named by its IR path (`State::f`), as the translator names it.

**Under the translator.** At `1e61fb2` the corpus has 264 models the translator accepts: 176
pass the proved check: the 173 that passed under `elabModel`, plus `sensor_trace` (two models)
and `ewd998_chan` trace. Of the models only the translator accepts, the rest are refused by the
lift (`random`, bit vectors, `toNat`, nested patterns). `braf` now differs in a step property:
the translator substitutes a tuple `let` that the lift keeps.

**Coverage today.** 203 of the 273 models the translator accepts pass. This includes the
original 188, seven new ddmin models, two new DST models and the six alias cases. Two
models lift but differ (`bosco/four` and `sliding_puzzles/klotski`), and 68 are refused
by the lift. The refused
code uses, most often: `enabled` with forms the restricted lift refuses, a sequence's
`elements`, `sum`, comprehensions over several binders whose outer binder is not a type,
`toNat`, bit vectors, `random`.

**Caveats.** `elabModel` writes `lo..<hi` as `lo..=n-1` for a literal `n` above the least
integer and otherwise as `lo..=hi` without `hi`, which cannot overflow under checked i64; the
lift writes the same (`SimRange`).
`elabModel` checks a sequence's elements as `t[i-1]` for `i` in `1..=len(t)`, which does not
overflow; `InTy` still bounds a sequence's length below `2^62`, a bound no state in memory
reaches.

## Shortcuts

- [#285](https://github.com/vrai-lang/vrai/issues/285). The experimental lowering-six replay
  uses pinned Lean artifacts and covers the eight compared models. A fresh full Pipeline
  build of the reviewed revision, including `Pipeline.Proofs.Big`, generated proof modules
  and the axiom audit, and a fresh lowering sweep of all 264 accepted models are deferred.
  The cached replay cannot detect build, audit or corpus regressions beyond the inputs it
  exercises. Close this after recording
  the fresh build and audit and checking a sweep from pinned exports against the corrected
  inventory's proved and exploratory dispositions. Record the exact revision, SHA-256 tool
  pins, model counts and exit statuses, and resolve any differences.

## Coordination

`elabModel` is being extended by F0019 S3/S4 and `spock/` is changing with Leo's 0.15 merge
(vrai PR 65). The check sits between the two: a front-end change on either side shows up as a
CI difference, which is the point. Changes to `elabModel`'s encodings land in F0019's thread;
the lift follows.
