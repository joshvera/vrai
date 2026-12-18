# AnTT beside Lean for vrai: a review of the routes

- Date: 2026-12-18. Commits: vrai `72f99b7` (branch `claude/project-thread-wrsou6`), rattle
  `3237c1496bb7`, Lean 4.37.0. No TLC, Apalache, fuzztla or generic checker is involved.
- Scope: whether and how vrai should use AnTT (rattle's cubical proof checker) beside or instead
  of Lean: two kernels, unbounded claims, where AnTT code should live, readability, Lean's heavy
  tactics, speed, risks. It ends with one route and its milestones.
- Marking: **[measured]** run for this review or by the earlier experiments (`research/antt-*`,
  `research/lean-profile`); **[argued]** reasoning from code and docs; **[proposed]** a plan.
  New experiments are in `experiments/` beside this file, with a README for rerunning them.
  Container timings are single runs on 4 cores; treat differences under 2x as noise.

## Summary

Use AnTT as a second kernel and as the evaluator for certificate checks. Keep Lean as the place
where statements and the proof library live. Change how per-model proofs are made: today they
search for a proof when they are checked (`sym_eval`, `grind`). They should become finite
certificates, checked by checkers that are proved sound once. That change is also how vrai gets
past finite models: the soundness theorem does the induction over all N, and the certificate is
finite data that the kernel evaluates. AnTT's speed shows up at exactly that evaluation: 87 ms
against Lean's 27.5 s on the same check, and Lean runs out of memory at the next size. Its
tactics do not replace Lean's: on vrai's own generated VCs, AnTT's `grind` closed 4 of 24 where
Lean's closes all. The first milestone is a hard gate: vrai's semantic types are nested
inductives, which AnTT cannot represent, so nothing vrai actually states translates today.

## 1. Evidence

| question | result | mark |
|---|---|---|
| Kernel evaluation, BFS checker (flat Paxos proxy, runner) | Lean `decide +kernel` 2.37 s / 748 MB at 145 states, 47.4 s / 8.65 GB at 1,501, killed at 3,921. AnTT 48 ms, 0.69 s, 2.92 s; proved kernel 3.12 s at 3,921 | measured (`research/antt-kernel`) |
| vrai's real `verifyK` in Lean's kernel | 25 states 3.1 s, 81 in 18.5 s, 145 out of memory near 9.8 GB | measured (earlier) |
| AnTT's ceiling in one declaration | 14,881 states in 16 s; 68,921 refused when the value table fills (~5.2 GB) | measured (earlier) |
| **Reflection, for every N** (coverability certificate, `experiments/reflect`) | Lean `decide +kernel`: k=8 2.37 s / 779 MB, k=12 9.17 s / 2.3 GB, k=16 27.5 s / 6.1 GB, k=24 killed at 12 GB after 52.6 s. AnTT on the translated checker: k=16 87 ms, k=24 357 ms, k=32 1.08 s, k=48 5.25 s / 126 MB. On a hand-written AnTT checker: 67 ms, 279 ms, 0.78 s, 3.78 s. Lean `native_decide` (trusts the compiler): k=16 1.8 s, k=32 2.3 s | measured |
| Translating a Lean checker and its soundness | `mathlib/tools/translate`: 1,878 items, no failure, 10.3 s; AnTT accepts all 1,756 declarations in 3.4 s; proved kernel rechecks 6,385 items in 0.67 s | measured |
| What translated items rest on | `Prim.Axiom.lem` and `ml.Base.Choice.eps`, even `K16-ok`, which is pure evaluation. The hand-written AnTT checker rests on no axiom | measured (`antt-core --show`) |
| **Tactics on vrai's generated VCs** (ewd998 N=4 consecution, `experiments/ewd-vc`) | Lean: one generic script (`simp only` on the definitions, then `grind`) closes all 96 goals in 4.6 s (kernel 2.0 s, `grind` 2.3 s). AnTT: `grind linear` on each field closes 4 of 24 VCs. Adding `omega` for the linear fields, case splits on the old disjunct and the token position, and 12.8M steps raises that to 10 of 24. Every refusal was a step limit, not a counterexample | measured |
| Elaborator on hand-ported easy slices | StutterMap lemmas 230–270 ms (Lean) against 29–30 ms; `Trace.lean` 290–390 ms against 19 ms | measured (`research/antt-elab`) |
| Hot tactic proofs from the profile | `Surface/Tr/Fuel.lean:270` (`partial_fixpoint` monotonicity, `conv`, a custom macro) and `Surface/Tr/FragmentGuardSequence.lean` (500 theorems) are about the surface translator over the Surface AST. `Proofs/Ewd998/Live.lean:529` needs `Val` and `sym_eval` over `evalM`. None can be isolated without re-encoding a nested AST | argued from code |
| Nested inductives | In all three semantic layers: `TypedTLA.Val` (`set : List Val`) and `Action`; the Surface AST (`ExprKind` holds `List Expr`, `Option Expr`, `List (Expr × Expr)`); `SpockIR.Expr` and `Pattern`. 263 of the 2,838 declarations in `verifyK`'s closure are refused | measured (earlier), read |
| Readable porter on a non-Mathlib project | Not runnable. `run.sh` requires Lean 4.35.0. `tables.sh` checks a hash of Mathlib's roots. `base/notation/TrNote.lean`, `base/inst/TrVia.lean` and 22 of the 25 `base/ov/*.lean` start with `import Mathlib`. Run on vrai's dump, `tr run` stops at the first missing table | measured |
| Tactic use in vrai's Lean (229,404 lines) | Lines that mention: `simp` 10,992; `omega` 2,933; `decide` 2,350; `split` 1,682; `induction` 1,350; `grind` 154; `native_decide` 296; `partial_fixpoint` 10; `conv` 18. There are 38 macro, `syntax` or `elab` declarations | measured (grep) |

## 2. Two kernels: what it buys, what it costs, what each is trusted for

**Buys [argued].** (1) Diversity. A claim that both kernels check is wrong only if both are
wrong on the same term. Lean's own record shows why that is worth having: 8 soundness fixes in
its Aug–Sep 2026 releases (AnTT `docs/overview.md`). (2) A way past Lean's evaluation ceiling
that does not go through `native_decide`, which trusts Lean's compiler and runtime
(`Lean.ofReduceBool`, 296 lines that use it). Certified runs already trust compiled Lean today
(`docs/certified-run.md`: "Evidence from this command uses compiled Lean"). (3) A kernel with a
consistency theorem, `antt-core --kernel proved`. That theorem covers only definitions that rest
on no axiom.

**Costs [measured, argued].**
- A translation seam. The exact translator writes encoded text (`El`, `Ω`, codes,
  `Cover-le-sparse_cases_on_2-aux1`). Nothing proves that an AnTT statement means what its Lean
  source means (`mathlib/TRUST.md`); a reviewer has to read it.
- Every translated item rests on `lem` and `eps`, so the proved kernel's theorem does not cover
  them. AnTT's docs also say that `lem` and `ac` are "expected, not proved" consistent with its
  rules.
- Nested types block every statement vrai makes today.
- A vendored ~500k-line Rust toolchain: nightly Rust 1.99; a build of 15–18 min and 9 GiB.
  Hosts must set `overflow-checks = true`.

**What each core is trusted for [proposed].**

| claim | checked by | rests on |
|---|---|---|
| Library theorems: semantics, checker soundness, refinement and temporal theory | Lean, which authors them; AnTT rechecks their translations | Either kernel for the proof. Lean's statement is the one of record |
| A per-model certificate, small | Lean `decide +kernel` and AnTT | both kernels |
| A per-model certificate, large | AnTT main kernel, then the proved kernel; optionally Lean `native_decide` as a third implementation | AnTT, plus a reading of the translated statement |
| Source → model (`elab`) | Lean (`native_decide` today, over `String` hash maps) | Lean's compiler, until this link is moved into the portable core (§9) |

## 3. Beyond finite models: what evaluation can and cannot do

**What `refl` and `decide` establish [argued].** They prove closed propositions: a function
applied to concrete data computes to `true`. They cannot prove anything with a free variable,
such as `∀ n, P n`, unless the claim is first reduced to a closed computation. Two reductions
exist:

1. **Reflection with a certificate.** Prove once that `check cert = true → ∀ N, ∀ s reachable,
   safe s`. The induction over `N` and over executions sits in that theorem. Each model then
   needs only a finite certificate and one evaluation. `experiments/reflect` does this for
   counter-abstracted protocols (any number of identical processes). The certificate is a basis
   of an upward-closed set; the soundness proof is 163 lines of Lean, or 272 of AnTT. Other
   certificate families fit the same shape:
   - inductive invariants and rankings whose VCs a proved VC generator reduces to a decidable
     fragment;
   - Farkas multipliers, or case trees of them, for linear arithmetic;
   - LRAT proofs for VCs over checked 64-bit integers, which are finite-domain and so complete
     at fixed N;
   - post-fixpoints of abstract domains (intervals, octagons);
   - cutoff instances, where a theorem proved once says that N ≤ c suffices.
2. **Symbolic proof by tactics.** This is what vrai does today. `sym_eval` (`simp` with lemma
   lists) and `grind` discharge VCs over symbolic states. M2b proves ewd998 `four` to `six`
   (219 million states at N = 4) with nothing enumerated but the initial states, in 23–100 s
   per model (F0017 §9). The data is unbounded but N is fixed. Proof search runs on every check.

**What AnTT speeds up.** Only closed evaluation [measured]:

- BFS: 30–70x, and Lean's kernel runs out of memory where AnTT does not.
- Certificate checking: about 300x at k=16 (87 ms against 27.5 s). AnTT checks k=48 in 3.8–5.3 s;
  Lean's kernel fails at k=24.
- In-kernel search: AnTT's `lib/solver` already runs a simplex search inside the kernel and
  checks what it finds with a proved `Linear` (`Linarith.antt`, `Simplex.antt`). So a
  linear-arithmetic decision step can stay inside the kernel with no external solver.

AnTT does **not** speed up:

- finding certificates (a generator, outside any kernel);
- proving the checker sound (once, and Lean's tactics do it well);
- symbolic VC discharge by tactics. On the ewd998 VCs AnTT's tactics are weaker (§1), and
  translation carries finished terms, never tactic calls.

So Josh's main motivation, unbounded N and inductive data, does not come from AnTT. It comes
from switching per-model proofs from tactics to certificates. AnTT matters once certificates are
large, which LRAT and big bases will be.

## 4. Where AnTT code should live

**Port the semantics layer by hand: no [argued].** It would give two semantics to keep equal.
Nested types need mutual copies. 229k lines of tactic proofs do not port: measured, 4–10 of 24
generic VCs close in AnTT against 24 of 24 in Lean. The statement of record would move into a
research preview that is "not maintained".

**AnTT as an invisible back end for computed checks: yes, first [measured].** Lean is the only
place statements live. The translator carries the checker and its soundness. A vrai binary, not
`spock`, emits each instance as AnTT text over the translated names, as
`experiments/reflect/tools/emit.py` does, and AnTT checks it. Lean never sees large instances,
and that is necessary: Lean cannot even compile the k=24 instance file to hand it to the
translator.

**New hot spots written in AnTT: later, and only for a reason [measured, argued].** The
hand-written checker is 25% faster than the translated one and rests on no axiom, so the proved
kernel's theorem covers it. But its statement has to mention vrai's semantics. If those
definitions are translated, they bring `lem` and `eps` back with them. Proved-kernel coverage
therefore needs the semantics native in AnTT, which is the port rejected above.

**Nested types, Josh's earlier question [read].** AnTT's overview lists nested types under
"absent, with a way round" (a mutual copy, or a fixed point from `std.Mu`), not "absent by
design". It is a gap, not the source of speed. The speed comes from the bytecode-compiled
evaluator, value tables and native numbers. Lean's own kernel reduces nested inductives to an
auxiliary mutual block while checking them, so the encoding is known. Upstream will not add it
("not accepting contributions"). vrai would have to add it itself: in a fork of the translator,
which emits the mutual copy and the conversions, or in Lean, with nested-free mirrors of `Val`,
`Action` and IR `Expr` and a proved bijection to the originals.

## 5. Readability: the porter, a facade, or both

The porter (`mathlib/tools/port`, 31,955 lines of Rust) is Mathlib's porter, not a general one.
It is pinned to Lean 4.35.0 and one Mathlib commit, and its base tables import Mathlib (§1). To
point it at vrai means rebuilding its tables for a Lean 4.37 world without Mathlib, in a fork:
weeks, for output that nobody would read yet. Under the Dec 11 direction users write `.spock`
plus invariants and rankings; neither Lean nor AnTT. So: **neither now**. When users do write
lemmas, for example to help a VC that does not close, the cheaper route is a small hand facade
(`Val`, `Model`, `Inv`, the soundness statements), each tied to its translation by `refl`, as
the porter's `held` pass does [proposed]. The earlier position, that the readable layer may be
unnecessary, holds.

## 6. Lean's heavy tactics

**In the library, keep them [measured].** They are the productivity of 229k lines: 10,992
lines with `simp`, 2,933 with `omega`, 1,682 with `split`, plus `partial_fixpoint` with
`monotonicity`, `conv` and 38 custom tactic declarations. AnTT has no tactic scripts, no macros,
no user tactics, no `induction` tactic and no general recursion (fuel or well-founded only).
Every ported proof becomes a term. That works for easy slices (`Trace.lean` ported in a session)
and fails for the hard ones (§1).

**In generated per-model proofs, drop them [argued].** Today `Gen/Ewd998Four/Safe.lean` calls
`sym_eval` (a macro over `simp`), `omega` and `grind` on every goal, and `native_decide` for
`elab`. That costs:

- proof search on every recheck: 23–100 s per model, about doubling per node;
- brittleness across Lean releases, because `grind` and `simp` change;
- a dependence on Lean's elaborator that no second kernel can share.

A certificate design moves the search into an untrusted generator and leaves evaluation.

**What AnTT's tactic set would cost if we did use it [measured].** On ewd998 the generic
`grind` failed on the disjunctive invariant step. The best fixed shape (`omega` on the linear
fields, splits on the token position and the old disjunct) admitted 10 of 24 VCs in 43 s. A
search over the remaining choice (16 leaf lemmas per VC, 4 injections each, `grind` at 12.8M
steps per attempt) did not finish its first round of 384 leaves in 21 minutes of CPU; I stopped
it. Lean's `grind` makes that choice itself: one script, 96 goals, 4.6 s.

## 7. Speed on the two critical paths

**End users (certify or prove one model) [measured, argued].**

- Finite verdicts: in Lean's kernel, `verifyK` runs out of memory at 145 states. The translated
  flat proxy checks 14,881 states in AnTT, and an embedded check costs 3.7–4.6 s cold for 3,921
  states (`research/antt-kernel/probe`). Larger models need per-level declarations or symmetry.
- Fixed-N and all-N proofs: a certificate check should cost milliseconds to seconds in AnTT,
  going by the coverability measurements. That is not measured on a vrai model; M2 measures it.
  Today's tactic proofs take 23–100 s.
- `spock`'s search is untouched: everything runs after the search, in a separate binary.

**Library authors (build and change the library) [measured].** AnTT does not speed up the
library unless the library is ported, which §4 rejects. What it can remove from `lake build`:

- the per-model verdict modules: compiled verdicts at 33–41 s each, kernel verdicts at 15–25 s
  each, and interpretation at 332 s summed;
- per-model `grind` proofs, once they become certificates checked outside the Lean build.

Independent of AnTT, the profile names cheap Lean-side wins:

- the 57 s linter run at `Surface/Check/Expr.lean:295`;
- splitting `FragmentGuardSequence` (9,492 lines, 206 s), which serializes the build.

The translated recheck adds little (Cover: 3.4 s for 1,756 declarations).

## 8. Risks

| risk | evidence | mitigation |
|---|---|---|
| Kernel maturity | Main kernel "days of attack". 591 wrong yeses on AnTT's trunk since Aug 31 (a lower bound), 31 of them false statements checked, 8 open, 4 in the main kernel | Never the only kernel for a statement of record. Library theorems are Lean's. Instance checks run main plus proved kernel, with Lean cross-checks at small sizes |
| Not maintained | "Research preview. Not maintained and not accepting contributions" | Vendor at a pinned commit and own the fork. Budget for the nested-type pass and for Lean version bumps in the translator's dump (it is pinned to 4.35 upstream; the dump built with 4.37 here) |
| Elaborator and cache | 410k lines decide which statement is meant. "Stale yeses over a kept cache are known" | Verdicts of record use an empty cache or `--no-cache`, then `antt-core`. Statements stay small and are pinned by hash in the run report (#520) |
| Axioms through translation | Translated items rest on `lem` and `eps`; the proved kernel's theorem does not apply | State this in the claim. Hand-native checkers only where the semantics is native |
| Translation fidelity | Not proved (`TRUST.md`) | A small portable core and a hand facade tied to it by `refl` |
| Step and memory limits | Default 50M steps per declaration (k=48 needed a raise). Value table ~5 GB, nothing freed inside one declaration | Split certificates per declaration; bound runs with `--process-memory` |
| Platform | Vouched only on x86-64 Linux; macOS untested, without cache or proved kernel | Certified runs on Linux runners |

## 9. Recommended route: certificates over a portable core

Lean remains the home of statements and the library, with its full tactic set. Per-model proofs
become certificates checked by checkers proved sound once in Lean. The checkers, their soundness
and the semantics they mention form a **portable core**: nested-free, no `native_decide`,
translated to AnTT and rechecked there. AnTT evaluates instance certificates emitted directly as
AnTT text by a separate vrai binary. Lean's kernel cross-checks small instances. [proposed]

| milestone | work | exit criterion | change course if |
|---|---|---|---|
| **M1. Portable spine** (2–3 weeks; the gate) | Spike both nested-type fixes: (a) a nested→mutual pass in a fork of `translate`; (b) nested-free Lean mirrors of `Val`, `Action` and IR `Expr` with proved bijections. Keep the cheaper | `verifyK`'s closure, and the statement closure of `ElabSafeC` for one corpus model, translate with 0 refused. AnTT's main and proved kernels accept them. Translated `verifyK` checks Paxos at 145 and 1,501 states, where Lean ran out of memory at 145 | Over 3 weeks, or the frontend (`Tr.Frontend.ofJson`, `String` hash maps) will not translate: restrict the core to post-elaboration IR statements and keep source→IR as a Lean-only theorem. If neither fix works, take the runner-up |
| **M2. Certificates at fixed N** (3–4 weeks) | Replace `sym_eval` + `grind` in the generated proofs with symbolic-evaluation results as data, plus VC certificates (a case tree with Farkas multipliers over checked Int64, or LRAT after bit-blasting). One proved checker. A Rust producer with no SMT | ewd998 `four`–`six` and `lock_hs/two_procs` regenerated as certificates. Check times in Lean and AnTT reported against today's 23–100 s. A non-inductive mutant rejected with its failing obligation | The producer needs an SMT solver, or certificates pass ~10^8 kernel steps per model in AnTT: keep tactics for those VCs and certificates for the rest |
| **M3. Every N (#517)** (6–10 weeks) | Parametric elaboration (constants as variables). A VC reduction for `∀ i` and sums over updates, proved once, down to M2's fragment. A coverability-basis checker (`experiments/reflect`, generalized) for counter-abstracted models | #517's acceptance: ewd998 for all N, and the mutant rejected with its obligation, checked by both kernels | The sum-over-update VCs do not reduce to M2's fragment on ewd998: prove that model family's VCs once with Lean tactics, and keep certificates for the instance checks |
| **M4. Certified runs on AnTT** (2–3 weeks) | A `vrai-certify` binary embedding `antt-elab`, never `spock`. Verdicts of record from an empty cache plus `antt-core`. Run report with statement hashes (#520) | Corpus certified-run gate green. AnTT vendored at a pin with `overflow-checks = true` | A new AnTT kernel wrong yes appears on our patterns, or the fork's upkeep exceeds the time saved: fall back to Lean `native_decide` for large instances |

**Runner-up: certificates in Lean only.** Same M2 and M3, with Lean `decide +kernel` for small
instances and `native_decide` for large ones; no AnTT. It lost on scale and trust: Lean's kernel
fails at instance sizes vrai already has (`verifyK` at 145 states; coverability at k=24 above
12 GB), so large instances fall back to `native_decide`, which trusts the compiler, and there is
no second kernel. It wins if M1 fails, and it keeps M2 and M3 useful either way. That is why
they are built Lean-first.

**Rejected.**
- AnTT as the primary core, or a hand port of the semantics: the tactic gap, nested types,
  229k lines and maturity (§4, §6).
- The readable porter: Mathlib-bound (§5).

**Positions tested.**
1. "Lean states; AnTT is a second kernel and fast evaluator; soundness translated" holds, with
   three corrections:
   - it is blocked by nested types until M1;
   - instances must be emitted as AnTT text, not translated from Lean;
   - translated material rests on `lem` and `eps`, so it falls outside the proved kernel's theorem.
2. "Tactic speedup exists only for proofs written in AnTT" holds, and is stronger than stated:
   on vrai's hard goals AnTT's tactics also close less.
3. "A readable layer may be unnecessary" holds for now.

## 10. leap (zksecurity/leap): a faster Lean kernel instead of a second core

Added after the review at Josh's request; measured by the thread, not the reviewer. leap
`a2de301` (Dec 18): a Rust rewrite of Lean's toolchain (`leap build` replaces `lake`) with its
own kernel, `leap-kernel`, in safe Rust. Its README claims a machine-checked soundness and
consistency proof of the checking engine (metalean, extended to nested inductives and structure
eta) and >50x over Lean's kernel on the Lean Kernel Arena. It supports Lean 4.35 and 4.36; 4.37
is "coming soon". Apache-2.0, "100% written by LLMs".

**Method [measured].** Lean 4.37 elaborates each claim with `debug.skipKernelTC true` (so Lean's
kernel does no work), `lean4export` (built for 4.37) writes the closure as NDJSON, and
`leap-kernel` (built with stable Rust in 67 s) checks it. Container, 4 threads (one thread gives
the same times: each claim is one declaration). Memory cap 11 GB.

| check | Lean kernel | leap kernel | AnTT kernel |
|---|---|---|---|
| vrai's real `verifyK`, 25 states | 3.1 s | 1.27 s, 449 MB | does not translate |
| `verifyK`, 81 states | 18.5 s | 7.2 s, 1.2 GB | does not translate |
| `verifyK`, 145 states | out of memory near 9.8 GB | 22.1 s, 3.9 GB | does not translate |
| `verifyK`, 1,501 states | not run | over 11 GB after 88 s | does not translate |
| `verifyK` controls (`p3 = false`; broken twin `= true`) | | both refused | |
| flat Paxos proxy, 1,501 states | 47.4 s / 8.65 GB (runner) | 24.6 s, 3.4 GB | 0.69 s |
| flat Paxos proxy, 3,921 states | over the cap | 94.5 s, 12.8 GB | 2.92 s |
| coverability certificate k=16 (§1) | 27.5 s, 6.1 GB | 14.9 s, 1.9 GB | 87 ms |
| coverability certificate k=24 | killed at 12 GB | 66.4 s, 6.6 GB | 357 ms |
| coverability certificate k=32 | not run | over 11 GB after 103 s | 1.08 s |

Elaborator (`leap build`, leap 4.36-0.10, against `lake build` with Lean 4.37, whole modules,
three runs each): StutterMap slice 99–106 ms against 360–447 ms; `Trace.lean` 169–192 ms
against 345–407 ms. That is 2–4x, without porting a line.

**Reading [argued].**
- leap's kernel is 2–2.5x faster than Lean's on evaluation and uses about 2.5x less memory.
  AnTT's is 30–300x faster. So leap moves the finite ceiling from about 145 `verifyK` states to
  a few hundred; AnTT to the low tens of thousands, and certificates much further.
- leap needs no translation, so the review's M1 gate (nested types) and its trust costs
  (translated items on `lem` and `eps`, an unproved translation) do not arise. Its consistency
  theorem covers environments whose axioms are Lean's three, which is what vrai's library uses
  apart from `native_decide`. It checks vrai's real terms, nested types included, today.
- Lean 4.37 is not supported yet, so `leap build` cannot build vrai; the kernel alone already
  reads 4.37 exports.
- Together they are not exclusive: leap as the fast, verified second kernel for everything Lean
  writes (library and small instances), AnTT for the large instance and certificate checks.

**Effect on the route [proposed].** Add to M1 a cheap step that runs before the nested-type
work: recheck the whole library and the corpus verdicts with `leap-kernel` from `lean4export`,
in CI, as the second kernel. That gives two kernels for every Lean statement at no translation
cost, and one of them with a soundness proof. AnTT stays the route for instance sizes beyond
leap's ceiling, gated on M1 as before. If leap's kernel later gains AnTT-class evaluation, the
AnTT leg can be dropped.

## Surprises

- A pure evaluation (`K16-ok`), once translated, rests on `lem` and `eps`, because of the
  encoding.
- AnTT's lead on certificate checking (about 300x) is larger than on BFS (30–70x). Lean's
  kernel cannot even build the k=24 instance file for the translator, so the instance path has
  to bypass Lean.
- Every semantic layer in vrai (TypedTLA, Surface, SpockIR) uses nested inductives.
- On 4-node ewd998 VCs, AnTT's `grind` stopped at its step limits; Lean's closes all 96 goals
  in 4.6 s with one script.
