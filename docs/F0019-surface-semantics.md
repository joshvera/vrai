# F0019: A semantics for the `.spock` surface language

Design note, rev 1. Dec 9, 2026. Pins: spock trunk `test-generation` 4ebea0c (corpus census),
spock-composed-semantics main efdf93b, Pipeline M3 branch `claude/project-thread-yjr7wr-m3` cb3f743.
Status: proposal. Nothing here is built.

## Problem

A `.spock` model means whatever `spock_types::lower` (7,101 Rust lines) turns it into, run by the
engine. `lower.rs` type-checks and lowers in one pass ("The checker and the lowering, in one pass
over a file and one of its models", `crates/spock_types/src/lower.rs:1`); there is no resolved or
typed AST between the parser and the IR. RFD0001's "Meaning" section is an informal, partial
statement. So the surface semantics is implicit: a lowering bug is not a disagreement with
anything, it silently becomes the language.

The work in this repo checks everything below the lowerer and nothing above it:

| Layer | Checked by |
|---|---|
| spock_ir semantics | Lean mirror `formal/SpockIR`, walk diff vs the engine (190 agree, 0 disagree) |
| Typed TLA → spock_ir | F0018 M3, proved once in Lean (in progress) |
| Typed TLA → Composed → Velvet / Veil / Lentil | proved embeddings (F0013, interop packages) |
| `.spock` → spock_ir | nothing |

## Goal

Define the meaning of a `.spock` model in Lean, as a typing judgment plus an elaboration into
Typed TLA extended with the constructs the corpus needs ("TT+"). Then:

1. `lower.rs` is checked by a differential against that definition (this note).
2. F0018's verified verdicts become theorems about `.spock` files, not hand-written terms.
3. `.spock` models reach Velvet, Veil and Lentil through the existing embeddings.
4. Later, per-model translation-validation theorems about `lower.rs` (D2 below).

Non-goals for rev 1: a Lean parser, proving `lower.rs` itself, CTL, past-time and probabilistic
properties, `random`, test-generation entries (`hidden`, `inputs`, `log`), engine flags.

## Architecture

```text
.spock ──Rust parser (trusted)──▶ AST JSON ──Lean decode──▶ Surface.File
   (tools/spock/ast_dump.rs, copied into the pinned spock in CI; no spock push)
Surface.File ──check (Lean typing)──▶ typed AST ──elab (Lean)──▶ TT+ model
TT+ model ── TypedTLA.eval / evalAction ──▶ the semantics (executable)
          ── F0018 M3 lower (proved) ──▶ spock_ir ──▶ verify (proved) ──▶ verdict theorems
          ── Composed.ofAction (proved) ──▶ Velvet / Veil / Lentil
```

The definition of the language is `check` + `elab` + TT+'s `eval`. The parser stays trusted in
rev 1: it is syntax only, and the AST export is a mechanical walk. A Lean parser can replace it
later without changing anything downstream.

### Why elaborate into Typed TLA instead of a separate surface calculus

- One semantics. F0018 already proves Typed TLA → IR and is extending Typed TLA (`mapOf`,
  `choose` landed on M3). A second calculus would need its own lowering proof and its own bridges.
- Elaboration is a definition, not a theorem. Surface sugar costs no proof: a non-recursive call,
  an `if` step, a type domain or a map literal is a clause of `elab`.
- Measured per-construct cost: `mapOf` added 96 Lean lines and 0 edits to Typed TLA
  (`research/vrai-pipeline/add-construct.md`), plus one M3 simulation case.

### Why the typing lives in Lean

Types decide meaning in `.spock`: overloaded `in` and `+`/`-` on sets, constructor resolution
(`resolve_ctor(.., want)`), type domains (`exists x: T`), `Nat` checks, and refinement mappings.
A semantics that took types from the Rust checker would inherit its bugs. `check` is a
bidirectional checker in the style of `lower.rs` (`want: Option<Ty>`), written from RFD0001's
"Types and checking", so the Lean side decides which programs are well-typed. The differential
compares that decision with Rust's (D0).

## TT+: what Typed TLA gains

Each native construct needs Typed TLA definitions, the `type_soundness` and `wd_adequacy` cases,
an M3 `sim_e`/`sim_a` case, and (for actions) a `Composed.denote` case. Elaborated constructs need
only an `elab` clause.

| Surface construct | Treatment | Reason |
|---|---|---|
| structs, tuples, enums with payloads, `match`, patterns, field/component update | **native** n-ary `record` and `variant` (`ctor i`, `isCtor i`, `payload`, `field i`, `setField i`); `match` elaborates to them | Pair/sum encoding (`Structs.lean`) works for values but makes `enc` to IR structs type-directed and loses names in counterexamples. RFD0001 orders constructors by declaration position, then fields; native variants keep that order directly. |
| action call (`self.a(x)` in a step, IR `Step::Bind`) | **native** `Action.bind x a k` | Inlining by substituting the continuation into every leaf is a correct definition but multiplies sizes; Composed already has `bind`. |
| map comprehension, `maps(s, t)`, `subsets`, `union_all`, multi-binder set comprehension, `remove`, `slice`, `elements`, `sum`, seq comprehension | **native** (`mapOf` exists on M3) | no expression of current Typed TLA states them without folds |
| `enabled(a)` written by the user | **native** `Expr.enabled a args` | needs actions inside expressions |
| recursive `fn` | **native**, fuel in `eval` (F0018 cost table: 600–1,000 lines, one-time) | tier 5 |
| `Int` overflow | **native** `Expr.chk64 e` (error outside i64), inserted by `elab` on `+ - *` and unary `-` | RFD0001: `Int` is 64-bit, overflow is an error in `spock check`; Typed TLA integers are unbounded |
| non-recursive `fn`, methods, `impl`, `const`, `use` with givens, model `..base` | elaborated: let-bound inlining, substitution | definitions only |
| `if`/`match` in steps | elaborated: `any [req c A, req (¬c) B]`; arms via `isCtor` | `req` on an erroring condition errs, as the engine does |
| type domains (`x: T`) | elaborated to the type's finite value set in RFD0001 order (atoms, ranges, `Bool`, enums and structs of finite types by comprehension) | |
| `Nat`, `ToNat` | elaborated: `Int` plus a range check | |
| map literal, `has_key`, `keys`, `push`, `++`, `min`/`max` | elaborated (`mapUpdate` chain with a duplicate-key error, `mem`/`mapDom`, `seqAppend`, `choose` with a minimality predicate) | |
| fixed-width integers | already in Typed TLA (`bv*`) | |
| user effects (`interface`, handlers; F0014/user-effects rev 9) | elaborated to Composed `Prog` `op` nodes | not on spock trunk yet; 0 corpus models |
| `random`, CTL, past, probability | rejected by `check` | out of scope |

Model entries: `init`, `next`, `invariants`, `assumptions`, `deadlock` map to F0018's `Model` as
they are. `constraints`, `step_constraints`, `step_properties` and `terminal` need small `Model`
extensions (~50–100 lines each in F0018's `Safe`, per its cost table). Temporal properties with
weak/strong fairness map to `TypedTLA.Temporal`. Refinement (`refines s via f`) is stated
directly as behaviour inclusion through `f` (`Refinement.lean`), not as `lower.rs` states it
(`enabled` of synthesized actions plus step properties, `lower/refine.rs`); that is a translation
the differential then checks.

## Semantic decisions the note makes explicit

These are places where today only Rust answers. Rev 1 takes RFD0001's answer; where RFD0001 is
silent, the engine's, recorded as a deliberate choice.

1. `Int` is checked i64 (RFD0001). F0018 verdicts labelled "mathematical integers" stay valid for
   models with no overflow error, which the checked semantics now states rather than assumes.
2. `&&`, `||`, `==>` short-circuit left to right (RFD0001); quantifiers short-circuit in value
   order, except where F0018's exhaustive mode applies (symmetric atom-holding domains).
3. An error in any successor makes the whole step an error (the engine drops partial successors,
   `search.rs:1832-1876` at spock 90e1827); Typed TLA's `(successors, errored)` pair already says this.
4. A map literal with a repeated key, `choose`/`min`/`max` of nothing, a missing key, an index out
   of range, `head`/`tail` of empty: errors (RFD0001 list).
5. Deadlock is judged before constraints; a constraint-failing state is checked but not explored
   (RFD0001 "Meaning").
6. Type domains enumerate in RFD0001 value order, which fixes `choose` over them.
7. Recursion depth: the engine errors past 100,000 calls; TT+ fuel errors at the same bound, so
   the bound is part of the meaning rather than an engine limit.

The review should check this list against `lower.rs` for further implicit choices.

## The differential

Two independent implementations of one meaning, compared on the corpus:

- **D0, acceptance.** For every corpus model and every rejection test in
  `crates/spock_types/tests`, Lean's `check` and Rust's `lower` agree on accept/reject. Rust
  accepting what Lean rejects is either a missing Lean rule or a Rust bug; each case is decided
  and recorded.
- **D1, pointwise meaning.** For each model, on the states the engine's walks reach
  (`walk_dump`, already in CI) plus sampled well-typed states: initial-state sets, successor sets
  per state, error flags, invariant and step-property values, compared between TT+ `eval` of
  `elab(model)` and `SpockIR.eval` of Rust's IR, through `enc` (values) and the state-field map
  (`elab` keeps field order, so the map is the identity on names). `SpockIR.eval` is already
  validated against the engine (walk diff), so a D1 disagreement is in `lower.rs` or in `elab`;
  either way it is a decision about the language, made once and recorded.
- **D2, translation validation (later).** For models small enough for F0018's `verify`, a theorem
  that the reachable graph of Rust's IR equals the graph of `elab(model)` under `enc`. This is a
  per-model proof about `lower.rs`'s output, the most a Rust lowerer can get without verifying
  Rust.

Why not compare IR syntactically, as "lower both and diff the IR" suggests: equality would force
the Lean lowering to copy `lower.rs`'s implementation choices (synthesized `enabled` actions for
refinement, let placement, guard order), making it a second implementation of the lowerer rather
than of the language. Since M3 proves the Lean lowering preserves TT+'s meaning, comparing
meanings (D1) is the same check without that constraint. A normalized structural IR diff may
still help localize a D1 disagreement; it is a debugging aid, not a gate.

## Corpus fit

252 models (216 in `specs/`, 36 in `examples/`) at spock 4ebea0c, from the IR census
(`ir_dump`) plus a source scan for user-written `enabled`. "Fits" means the state machine,
invariants and assumptions elaborate. Script and data: `research/surface-semantics/census/`.

| Tier | Native additions | Models that elaborate |
|---|---|---|
| 0 | none (Typed TLA + elaboration only) | 1 |
| 1 | + records/variants | 23 |
| 2 | + action bind | 76 |
| 3 | + collections (map comprehension, `maps`, `subsets`, `slice`, multi-binder comprehension, `elements`, `union_all`, `remove`) | **192** |
| 4 | + user-written `enabled` | 204 |
| 5 | + recursion | 247 |
| — | not covered: `random` | 5 |

Within collections, the greedy order is map comprehension (76 → 128), `maps` (149), `subsets`
(166), `slice` (176), multi-binder comprehension (186), `elements` (190), `union_all` (192).

Properties of the 192 tier-3 models: 47 have only invariants, deadlock and assumptions; 21 use
constraints, 41 step properties, 19 `terminal`, 13 symmetry, 89 temporal properties, 63 fairness
(5 strong), 35 refinement; 22 use CTL or past-time properties, which stay out of reach. So 170 of
192 have every property within TT+'s reach once F0018's `Model` gains the four safety entries
and M6a's refinement.

## Plan and cost

Supersedes F0018 M5 ("resolved-AST export ... `elab`", 7–12 days), whose premise of a Rust
resolved AST does not hold, and absorbs part of M6.

| Step | Content | Days |
|---|---|---|
| S1 | `tools/spock/ast_dump.rs` (hand-written JSON walk of `spock_syntax::ast`, no spock change), Lean `Surface` AST + decoder, round trip on 252 files | 2–3 |
| S2 | `check`: names, modules/givens, bidirectional typing per RFD0001; D0 on the corpus and the rejection tests | 4–6 |
| S3 | TT+ records/variants, `bind`, `chk64` with metatheory; coordinate the M3 sim cases with F0018 | 4–6 |
| S4 | `elab` for tier 0–2 constructs and model entries; D1 in CI on the walk-diff harness | 4–6 |
| S5 | TT+ collections (beyond `mapOf`) | 2–3 |
| Tier-3 total (192 models elaborate, D0 + D1 green or every disagreement decided) | | **16–24** |
| S6 | user `enabled`; safety `Model` entries | 3–4 |
| S7 | recursion with fuel | 5–8 |

Kill criterion: if D1 after S4 shows more than 10% of tier-2 models (76) disagreeing for reasons that
are not `lower.rs` bugs or decided choices, the elaboration is too far from Spock's meaning and
the design is revisited before S5.

## Maintenance

- The pin moves deliberately. A CI job on this repo builds `ast_dump` at the pinned spock, runs D0
  and D1, and reports models `check` rejects as "unsupported" (a count, not a failure); any
  disagreement fails the job.
- A new surface construct costs an `elab` clause when it is sugar (tens of lines), or a TT+
  construct when it is not (~100 lines with an analogue, 250–400 without, plus an M3 case).
- A meaning change in `lower.rs` shows up as a D1 disagreement at the next pin bump. That is the
  point: it becomes a recorded language decision instead of a silent one.
- The cost is a second front end to keep in step with a language that changes weekly (F0012
  added folds and seq comprehensions this month). Mitigation: the AST is small (804 lines of Rust
  types); most churn is in sugar, which is cheap in `elab`.

## Risks

- **Typing effort.** Reimplementing the checker is the largest unknown; `lower.rs` interleaves
  inference with lowering, so its rules must be read out, not ported.
- **i64 everywhere.** `chk64` on every arithmetic node grows terms and F0018's kernel proofs.
  F0018 can elaborate with checks off when an M1 run shows no overflow, if the review prefers.
- **Value order.** Native records/variants need `cmp_enc` extended; RFD0001's per-type order and
  Typed TLA's `tagRank` must agree on the new kinds (F0018 already renumbers `tagRank`).
- **Elaboration is trusted.** It is a definition. D1 tests it against an independent
  implementation, which is the strongest check available for a definition.

## Questions for Josh

1. Native records/variants and native `bind` in Typed TLA (recommended), or keep pair/sum
   encodings and inline action calls (no metatheory cost, worse IR correspondence)?
2. `Int` as checked i64 in the semantics (recommended, matches RFD0001), or mathematical integers
   with overflow treated as an engine limit?
3. Parser trusted in rev 1 (recommended), or a Lean parser from the start (+3–5 days)?
