# F0019: A semantics for the `.spock` surface language

Design note, rev 2. Dec 9, 2026. Pins: spock trunk `test-generation` 4ebea0c (corpus, census,
code references unless stated), spock-composed-semantics main efdf93b, F0018 M3 branch
`claude/project-thread-yjr7wr-m3` cb3f743. Status: proposal; nothing is built. Rev 1 and its
review (3/5) are in `research/surface-semantics/`.

## Problem

A `.spock` model means whatever `spock_types::lower` (7,101 Rust lines) produces, run by the
engine. Type checking and lowering are one pass ("The checker and the lowering, in one pass over
a file and one of its models", `crates/spock_types/src/lower.rs:1`); the parser's AST is untyped
and unresolved, and no typed AST exists between it and the IR. RFD0001 ("Types and checking",
"Values and their order", "Meaning") is informal and partial. So the surface semantics is
implicit: a lowering bug is not a disagreement with anything; it becomes the language.

| Layer | Checked by |
|---|---|
| spock_ir semantics | Lean mirror `formal/SpockIR`; walk diff vs the engine (spockir.yml at 59dfb84: 190 models agree, 0 disagree; the rest refused or timed out) |
| Typed TLA → spock_ir | F0018 M3, proved once (in progress; simulation is one-directional on errors, `m3:SimE.lean:9`) |
| Typed TLA → Composed → Velvet / Veil / Lentil | proved embeddings (F0013, `formal/Interop`) |
| `.spock` → spock_ir | nothing |

## Goal and scope

Define the meaning of a `.spock` model in Lean as `check` (typing) and `elab` (elaboration into
Typed TLA extended with the constructs the corpus needs, "TT+"), with TT+'s evaluator as the
executable semantics. Then:

1. Check `lower.rs` against it by a differential (phase A).
2. Make F0018's verified verdicts theorems about `.spock` files rather than hand-written terms,
   and give per-model translation-validation theorems about `lower.rs`'s output (phase B).
3. Reach Velvet, Veil and Lentil from `.spock` through the existing embeddings.

Out of scope: a Lean parser; proving `lower.rs`; CTL, past-time, probabilistic properties and
`random` (`check` rejects them); test-generation entries (`hidden`, `inputs`, `log`); engine
options. RFD0001 stays the human-readable definition; where it and the Lean definition differ,
one of them is wrong and is fixed (question 1).

## Architecture

```text
.spock files ─Rust parser + module discovery (trusted)─▶ AST JSON + resolved file set
     (tools/spock/ast_dump.rs: a hand-written walk of spock_syntax::ast, built against the
      pinned spock in CI as ir_dump is; no spock change)
AST ─Lean decode─▶ Surface.Program ─check─▶ typed surface ─elab─▶ TT+ model (mode-indexed)
TT+ model ─ TypedTLA.eval / evalAction ─────────────────────────▶ the semantics
          ─ F0018 M3 lower (proved) ─▶ spock_ir ─ verify (proved) ─▶ verdict theorems   [phase B]
          ─ Composed.ofAction (proved) ─▶ Velvet / Veil / Lentil
```

Trusted in phase A besides Lean: the Rust parser, module discovery (`spock_syntax/src/files.rs`,
`SourceRoot`), and `ast_dump`. They are syntax and file lookup; name resolution and typing are
in `check`.

### Why elaborate into Typed TLA

- One semantics. F0018 proves Typed TLA → IR and is already extending Typed TLA. A second calculus
  would need its own lowering proof and its own bridges.
- Sugar costs no proof: an `elab` clause is a definition.
- Measured cost of a construct with an analogue: `mapOf`, 96 lines added inside Typed TLA, no
  existing line changed (`research/vrai-pipeline/add-construct.md`), plus an M3 case.

### Typing: the algorithm is the definition

`check` is a deterministic checker written from RFD0001 and `lower.rs`'s rules (expected-type
propagation, `want: Option<Ty>`, with the operand-order rules of `in` at `lower.rs:3286-3300`).
Rev 2 decides that this algorithm *is* the definition of well-typedness; no declarative judgment
is written. Two theorems keep it honest:

- `elab_hasType`: if `check` accepts, every elaborated term is well-typed in TT+, so
  `type_soundness` and `wd_adequacy` apply. `Structs.lean` already proves this shape
  (`desugar_hasType`, `eval_desugar_bisim`) for the pair/sum encoding; this generalizes it and is
  S4's exit criterion.
- Determinism and invariance under renaming of locals, which the differential relies on.

Typing is in Lean because types decide meaning: `-` and `<=` on sets versus integers, `|`, `&`,
`^` on sets versus bit vectors, constructor resolution (`resolve_ctor(.., want)`), type domains,
and `Nat` coercions, which are structural over tuples, sets and maps and placed at declared
boundaries (`lower/nat.rs:1-8`, `lower.rs:1543-1560`), so their position decides when an error is
raised.

## TT+

### Closed terms, inlined calls

TT+ terms stay closed: `elab` inlines non-recursive `fn`s, methods and constants by `letIn`-bound
substitution, and action calls become a native `bind` over the callee's elaborated body. The
census measures full inlining over the corpus (`census/inline_size.py`): at most 2.4× the defined
size, 1.8× at the 90th percentile; the largest model is 2,402 IR nodes after inlining. So a
program context (function and action tables by id) is not needed for tiers 0–5, and every Typed
TLA theorem keeps its statement. Recursion (tier 6) is where a function table becomes necessary;
it changes every `eval` statement and is costed separately.

### Evaluation mode

TT+'s `eval` takes a mode record: F0018's short-circuit/exhaustive flag (its R1), extended with an
integer mode, `checked64` or `math`. Under `checked64`, `+ - *`, unary `-`, `/` and `%` (including
`i64::MIN / -1` and `MIN % -1`), `sum`, and `ToNat` raise an error outside i64, as RFD0001 and the
engine do (`SpockIR/Eval.lean:13`). A model's meaning is indexed by both flags: F0018's
symmetry-dependent short-circuit rule and the integer mode. Division and remainder already
truncate (`TypedTLA/Eval.lean:365-373`), matching Rust.

Consequence for M3: under `checked64`, integer operators get exact IR images, so `sim_e` can be
stated in both directions for them, and overflow verdicts become provable through the IR. Under
`math`, today's one-directional statement stands. The mode parameter is the statement change;
each operator's case changes locally.

### Constructs

Every spock_ir construct the corpus uses is mapped to exactly one treatment by
`census/allow.py`; there are no unmapped constructs at 4ebea0c. A native construct needs Typed
TLA definitions, `type_soundness`/`wd_adequacy` cases, an M3 case, and, for an action, a
`Composed.denote` case and its `toTransition_ofAction` step.

| Construct | Treatment | Models |
|---|---|---|
| structs, tuples, enums with payloads (incl. `Option`), field/component access, field update paths, `match`, patterns | **native `record`/`variant`**: `record`, `field i`, `setField i`, `ctor i`, `isCtor i`, `payload` | 249 |
| action call in a step (`Step::Bind`) | **native** `Action.bind x a k` (closed `a`) | 207 |
| map literal with a repeated key, `Nat` boundary, `ToNat` of a negative | **native** `Expr.assert c e` | 10 |
| `len` of a set or map | **native** `card` | 102 |
| non-empty sequence literal, `push` | **native** `seqLit` | 61 |
| path update through a sequence index | **native** `seqUpdate` (error out of range) | 3 |
| map comprehension | **native** `mapOf` (on M3 already) | 138 |
| `maps(s, t)` | **native** `maps` | 53 |
| `subsets`, `x: Set<T>` domains | **native** `subsets` | 33 |
| `union_all`, multi-binder set comprehension, domains over enums with payloads | **native** `unionAll` | 45 |
| `slice` | **native** `slice` (error unless `0 <= i <= j <= len`) | 22 |
| `remove` | **native** `mapRemove` | 1 |
| user `enabled(a)`, `steps_to(a, t)` | **native**, first-success (below) | 21 |
| recursive `fn` | **native** function table + fuel | 43 |
| `random` | rejected | 5 |
| non-recursive `fn`, methods, `impl`, `const`, `use` with givens, model `..base`, `spec` items, named arguments, closures in properties | elaborated (inlining, substitution) | |
| `if` step | elaborated: `any [req c A, req (¬c) B]`; `if` without `else` lowers to `Stop` (`lower.rs:5611`), elaborated as `any []` | |
| pattern matching | elaborated, first matching arm in order: an arm is a test (`isCtor`, equality on literals, tuple/record components, or-patterns as a disjunction) and a binding of `payload`/`field` projections taken only under the test. Exhaustiveness is static (`spock_ir/src/lib.rs:300`), so there is no runtime no-match case. | |
| type domains | elaborated to the type's values in RFD0001 order: `Bool`, ranges and atom types as literals/`rangeSet`; enums without payloads as literals; enums with payloads and structs via `unionAll` of comprehensions; `Set<T>` via `subsets`; `Map<K,V>` (any set of keys, RFD0001) via `subsets`, `maps`, `unionAll`; `Int`/`Nat` domains rejected | |
| `!=`, `>`, `>=`, `subset`, `has_key`, exclusive ranges, `elements`, `min`/`max` (only on `Set<Int>`, `lower.rs:2981`), multi-binder quantifiers, non-empty map literal (with `assert`) | elaborated | |
| range-typed fields | elaborated to synthesized `type_ok` invariants checked before the model's own (RFD0001 "Types") | 113 |
| `require let` | elaborated: `req (isCtor ..)` plus projections | 12 files |
| fixed-width integers | Typed TLA `bv*` (no D1 or M3 route yet: `SpockIR.eval` and M3 `lowerE` refuse them) | 4 |
| user effects (`interface`, handlers; user-effects rev 9) | see "Effects" | 0 |
| derived fields (F0012) | elaborated as the defining expression at each use | 0 |
| `within(k)` | rejected in phase A | 4 files |

### `enabled` and `steps_to`

The engine's `enabled` stops at the first successor; an error after it is not raised
(`SpockIR/Eval.lean:14-17`, `firstOk`; `compile.rs:1299`). `evalAction`'s error flag is OR-ed over
all branches (`Actions.lean:69-72`), so `enabled` is a separate ordered evaluator `firstOk : Mode →
Env → Action → Res Bool`, with a lemma relating it to `evalAction` (they agree when neither errs).
`steps_to(a, t)` is `firstOk` of `bind x a (req (x = t) (ret x))`, as `lower.rs:2838-2858`
synthesizes it. Neither is `TypedTLA.Temporal.Enabled` ("some distinct successor exists",
`Temporal.lean:40`); the names stay separate.

Because `enabled` puts actions inside expressions, `Expr` would become mutual with `Action`. TT+
avoids that by stratification: `Expr` gains a leaf parameter, `Expr L` with `ext : L → Expr L`;
level 0 is `Expr Empty`, and level n+1 has leaves `enabled (a : Action (level n))`. Existing
theorems generalize once over `L` with a leaf evaluator (non-local but mechanical); no induction
becomes mutual.

### Model entries and refinement

`init`, `next`, `invariants`, `assumptions`, `deadlock` map to F0018's `Model`. `constraints`,
`step_constraints`, `step_properties` and `terminal` (19 models at 4ebea0c; F0018's "no corpus
spec sets it" is stale) need `Model` and `Safe` extensions (F0018 cost table: 50–100 lines each).
Temporal properties and weak/strong fairness, including `changes:` views, map to
`TypedTLA.Temporal`, with RFD0001's `[P]`/`<<P>>` rule for step predicates.

Refinement (`refines s via f`, 28 models) is defined as Spock checks it, on reachable steps: the
mapped initial states are initial states of `s`; for every reachable step `u → v`, `f v = f u` or
`f v` is a successor of `s.next` at `f u`; and `s`'s fairness holds of the mapped behaviour. One
deliberate difference: the engine checks the step through a synthesized action under `enabled`'s
first-success rule (`lower/refine.rs:72-80`), so an abstract action that errs after a matching
successor passes there; TT+ reports that error (decision 8). `Refinement.lean` states a mapping
over all states (`:27-30`); the reachable-step version implies behaviour inclusion by restricting
to the reachable set. That lemma is proved in S7, not assumed.

### Effects

`elab` has two stages. `elabP` produces a Composed `Prog` over TT+ actions whose `op` nodes are
the surface interface operations (user-effects rev 9: `interface` declarations, handler structs,
`type Net = Bag;`). The model's handler choice is applied by `handle` (proved: `handle_bind`,
`Refines`/`soundness` in `Composed/Effects`), giving an effect-free TT+ action, which is what M3,
the checker and the differential consume. Effect-free models skip the second stage. TT+ actions
reach Composed by `ofAction`; each native action constructor (`bind`) needs its `denote` case and
`toTransition_ofAction` step. Effects are designed here and built after they land on spock trunk
(0 corpus models use them today).

## Semantic decisions made explicit

Rev 2 follows RFD0001, and the engine where RFD0001 is silent; each is a recorded choice.

1. `Int` is checked i64 (RFD0001 "Types"); `math` mode is available for F0018 runs and labelled.
2. `&&`, `||`, `==>` short-circuit left to right (RFD0001 "Meaning"); quantifiers short-circuit in
   value order, except F0018's exhaustive mode over atom-holding domains in symmetric models.
3. An error in any successor makes the step an error (the engine drops partial successors; checked
   at spock 90e1827, `search.rs:1832-1876`, to recheck at the pin).
4. Errors (RFD0001's list plus the ones `lower.rs` adds): overflow, division by zero, missing map
   key, sequence index out of range, `head`/`tail` of empty, `choose` with no element, `min`/`max`
   of an empty set (via `choose`; RFD0001's list omits it), duplicate map-literal key, `slice` out
   of bounds, `update` of a sequence out of range, `ToNat` of a negative, bit-vector traps.
5. Deadlock is judged before constraints; a constraint-failing state is checked but not explored.
6. Type domains enumerate in RFD0001 value order, which fixes `choose` over them.
7. Recursion has no depth bound in the meaning: a recursive call means its value at any
   sufficient fuel. The engine's 100,000-frame bound (`vm.rs:497-498`) is a limit, and the
   differential treats it as inconclusive, as the walk diff does.
8. Refinement reports an abstract-step error even after a matching successor (above).

The review asks for further implicit choices in `lower.rs`.

## The differential

Phase A (no M3 dependency):

- **D0, acceptance (one-sided).** On the corpus, Rust accepts ⇒ `check` accepts. Rust's other
  rejections (about 257 sites) are classified as typing, static semantics, or lint (an irrefutable
  `require let`, `lower.rs:4136-4141`; the temporal level check; symmetry validity); only the
  first two are gates, checked on the 102 tests in `crates/spock_types/tests` plus type-directed
  mutants of corpus models (swapped operand types, a dropped field, a wrong constructor).
- **D0.5, types per span.** Every IR expression carries its type and span. For each span, the
  type `check` assigns must equal the IR's (modulo the `Ty` encoding). This checks overload and
  constructor resolution directly.
- **D1, pointwise meaning.** On the states the engine's walks reach (`walk_dump`) plus sampled
  well-typed states: initial sets, successor sets, error flags, invariants (including synthesized
  range invariants), step properties, and refinement's step condition, compared between TT+
  `eval` of `elab(model)` and `SpockIR.eval` of Rust's IR through `enc`. `elab` keeps field order,
  so the state map is the identity on names. A disagreement is in `lower.rs`, `check`, `elab`, a
  TT+ native's `eval`, the decoder, `ast_dump`, or `enc`; the triage records which.

Phase B (needs M3 cases for the natives):

- **D1b, whole graph.** Lower `elab(model)` with M3's `lowerE`/`lowerA`, serialize with SpockIR's
  JSON codec (round trip 248/248 on main), load it into the pinned engine through a small loader
  next to `ir_dump`, and run both programs: verdicts (temporal included), distinct and generated
  counts, and reachable-state fingerprints must agree. This covers whole reachable graphs,
  temporal properties and symmetric models at engine speed, and runs the proved lowering on real
  models. It is "lower that and compare the IR", compared by behaviour rather than text.
- **D2, translation validation.** For models within F0018 `verify`'s reach, a theorem that Rust's
  IR and M3's lowering of `elab(model)` have the same reachable graph under `enc`. This needs M3's
  simulation exact (two-directional) on the model's constructs, which `checked64` supplies for
  integers.

A syntactic IR diff is not a gate: M3 already emits guards `lower.rs` never does
(`m3:Lower.lean:106-111`), and equality would force M3 to copy `lower.rs`'s choices. A normalized
structural diff may help localize a D1 disagreement.

Unchecked, by design or for now: CTL, past-time and probabilistic properties; `random`; bit-vector
models (until `SpockIR.eval` and M3 cover them); temporal verdicts and symmetric models until D1b;
models where `SpockIR.eval` is not validated by the walk diff (D1 then compares two Lean
evaluators); which error a failing evaluation raises (D1 compares the flag).

## Corpus fit

252 models (216 `specs/`, 36 `examples/`) at 4ebea0c, from an allowlist over every IR construct
(`census/allow.py`, `tiers.py`, `modelfeat.py`; output `census/allowlist-output.txt`). A model
fits a tier when every construct it uses is in Typed TLA, an `elab` clause, or a native of that
tier or below. "Fits" covers the state machine, invariants and assumptions; properties are
counted separately.

| Tier | Adds | Models | `specs/` |
|---|---|---|---|
| 0 | Typed TLA + `elab` | 0 | 0 |
| 1 | `bind` (with inlined calls) | 1 | 1 |
| 2 | records/variants | 62 | 41 |
| 3 | `assert`, `card`, `seqLit`, `seqUpdate` | 77 | 43 |
| 4 | collections: `mapOf` 132 → `maps` 153 → `subsets` 170 → `unionAll` 180 → `slice` 186 (`remove` +0) | **186** | 152 |
| 5 | `enabled`/`steps_to` | 204 | 170 |
| 6 | recursion | 247 | 213 |
| — | `random`, not covered | 5 | |

Of the 186 tier-4 models, 56 have only invariants, deadlock and assumptions; 16 use constraints,
41 step properties, 19 `terminal`, 13 symmetry, 83 temporal properties, 57 fairness (5 strong),
17 refinement, 4 bit vectors; 22 use CTL or past-time properties (out of scope), so 164 have every
property within TT+.

## Plan and cost

Supersedes F0018 M5 (its premise of a resolved AST in Rust does not hold) and takes the
census-ordered part of M6. Estimates are judgement, not measurement.

| Step | Content | Days |
|---|---|---|
| S1 | `ast_dump` + file set, Lean `Surface` AST and decoder, round trip on 252 models | 2–3 |
| S2 | `check`: modules and givens, names, typing, `Nat` coercions, exhaustiveness; D0, D0.5 | 8–12 |
| S3 | TT+ eval mode (`checked64`), records/variants (with `cmp_enc` order cases), `bind`, `assert`, `card`, `seqLit`, `seqUpdate`, with metatheory | 7–10 |
| S4 | `elab` to tier 3, model entries, `elab_hasType`; D1 in CI on the walk-diff harness | 6–8 |
| S5 | collections (tier 4) | 3–5 |
| **Phase A to tier 4** (186 models with D0, D0.5, D1) | | **26–38** |
| S6 | M3 cases for the TT+ natives (about 12), D1b loader and job | 10–15 |
| S7 | refinement definition and its inclusion lemma; `Model` safety entries | 4–6 |
| S8 | `enabled` stratification (tier 5) | 4–6 |
| S9 | recursion: function table, fuel (tier 6; F0018 table: 600–1,000 lines) | 6–10 |

S6 is on F0018's critical path too (M3 is its long pole); it is budgeted here so it is not
orphaned, and is done with that thread.

Stop rule: after S4, if triaging D1 disagreements on the 62 tier-2 models takes more than 5 days,
or more than 20 `elab` clauses change after first green, stop and revise the design before S5.

## Maintenance

- The spock pin moves deliberately. A CI job builds `ast_dump` at the pin and runs D0, D0.5 and
  D1. The number of models `check` accepts is a ratchet: it may not fall without an explicit
  change to the expected count. Any D1 disagreement fails the job.
- A new surface construct costs an `elab` clause when it is sugar (tens of lines), or a TT+ native
  (about 100 lines with an analogue, 250–400 without) plus an M3 case.
- A meaning change in `lower.rs` appears as a D1 disagreement at the next pin bump and becomes a
  recorded decision, which is the point.
- Cost: a second front end for a language that changes weekly. The AST is 804 lines of Rust types;
  most churn is sugar.

## Risks

- `check` is the largest unknown: `lower.rs` interleaves inference with lowering, so its rules are
  read out, not ported.
- Records/variants change the value representation, which F0018 lists as non-local (`Order.lean`,
  `cmp_enc`, `Canon`, `evalX_equi`).
- Kernel-sized terms: `checked64` adds a check per arithmetic node, and inlining grows terms up to
  2.4×. F0018 may run `math` mode when an M1 run shows no overflow.
- `elab` remains a definition; `elab_hasType` and the differential are its checks.

## Questions for Josh

1. When Lean and Rust disagree, which is normative by default? Recommended: the Lean definition
   plus RFD0001, amended together; `lower.rs` fixes go to spock as separate PRs you approve.
2. `Int` as checked i64 in the meaning (recommended, RFD0001), with `math` as a labelled mode?
3. Compare behaviour (D1 now, D1b once M3 covers the natives) rather than IR text, as recommended?
4. Effects: designed now, built after `interface` lands on spock trunk (recommended)?
