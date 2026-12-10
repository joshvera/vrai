# F0020: Validating spock's lowering per model

Status: design and spike. The lift and the comparison below are implemented and unproved
(`formal/Pipeline/Pipeline/Lowering/`, `ci/lowercheck.py`); the proofs are proposed.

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

## Why not compare the two IRs

The proved lowering `IR.lowerModel` (F0018 M3) maps Typed TLA to `spock_ir`, so a first idea is
to compare `lowerModel (elabModel file)` with spock's IR. They differ in structure, not in
names:

| spock's IR | `elabModel`, then `lowerModel` |
|---|---|
| structs, field projections, `Update` with paths | right-nested pairs, `fst`/`snd` chains, rebuilt tuples |
| variant constructors with type ids, `match` | `inl`/`inr` ladders, `matchSum` chains |
| functions and actions called (`Call`, `Bind`) | inlined; a recursive function as a `letRec` at its first recursive call |
| constants as expressions over `Const` | evaluated, as literals |
| `x in maps(D, R)` | one choice per key of `D` |
| `Domain.type`, `len`, `is_empty` | literal sets, `cardOf`, `== {}` |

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
`SpockIR.Eval`). Reported to the F0019 thread.

## Proof plan

| step | content | basis |
|---|---|---|
| L1 | the unproved check as a CI step, with an expected-results file | spike code |
| L2 | `back` as a representation: order (`cmp_back`), injectivity on canonical values, typing of values of closed types | `IR/Values.lean` for `enc` |
| L3 | `lift_sound` for expressions: base constructs, structs/fields/updates, constructors/matches, inlined calls, `letRec`, binders and comprehensions, `enabled` | `IR/SimE.lean`, `IR/Inv.lean` (inversion of `evalF` per construct is reusable) |
| L4 | `lift_sound` for steps: binds inlined with a continuation, `maps` domains, `require let` | `IR/SimA.lean` |
| L5 | `norm_sound`, renaming invariance, closed folding | `FreeVars.eval_congr` |
| L6 | `check_sound`, and the CI step on the proved check | `Rep.lean` |

Each lift rule that the proof cannot justify against `SpockIR.Eval` is replaced by the
faithful reading, and the corresponding `elabModel` encoding is changed or the model refused.

## Coordination

`elabModel` is being extended by F0019 S3/S4 and `spock/` is changing with Leo's 0.15 merge
(vrai PR 65). The check sits between the two: a front-end change on either side shows up as a
CI difference, which is the point. Changes to `elabModel`'s encodings land in F0019's thread;
the lift follows.
