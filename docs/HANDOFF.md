# Vrai handoff, 2026-12-12

Snapshot of what lives outside the repository: goals, decisions and their reasons,
unfinished work and the next steps. Written at main `6a01069` (plus open PRs listed
below) for an agent that has repository access but none of the earlier conversations.
[AGENTS.md](../AGENTS.md), [STATUS.md](STATUS.md) and [DECISIONS.md](DECISIONS.md) from
[#129](https://github.com/joshvera/vrai/pull/129) are the live process documents; this file
is the one-time transfer of context behind them. Where this file and the code disagree,
the code wins: re-check any number here before relying on it.

**Recovery note (2026-12-12 UTC).** [#151](https://github.com/joshvera/vrai/pull/151)
preserves the inference plan and a partial L0 corpus table.
[#140](https://github.com/joshvera/vrai/pull/140) preserves two lowering diagnostics,
`Explain.lean` and `WhyA.lean`. The inventory below describes the original snapshot.

Labels used below:

- **Decided (Josh, date)**: an explicit decision by Josh. Do not reopen without asking him.
- **Recommended**: what the previous agents advised; not confirmed.
- **Speculative**: an idea with no evidence or decision behind it yet.

Per-workstream handoff issues written by the threads that owned them are listed in
[Handoff issues](#handoff-issues). This file links them rather than repeating them.

## Contents

1. [Project vision](#1-project-vision)
2. [Current priorities](#2-current-priorities)
3. [Active workstreams](#3-active-workstreams)
4. [Unpublished plans](#4-unpublished-plans)
5. [Architectural decisions](#5-architectural-decisions)
6. [Known weaknesses](#6-known-weaknesses)
7. [Research agenda](#7-research-agenda)
8. [Infrastructure](#8-infrastructure)
9. [Related repositories](#9-related-repositories)
10. [Josh's preferences](#10-joshs-preferences)
11. [Recommended next ten tasks](#11-recommended-next-ten-tasks)
12. [Handoff issues](#handoff-issues)
13. [Branches and work outside GitHub](#13-branches-and-work-outside-github)

---

## 1. Project vision

**Goal (Decided, Josh, Dec 9):** "you can rely on this model checker implementation up to
the limitations of the documented semantics of the frontend and backend languages."
Concretely:

- Theorems must cover what spock actually produces (the IR it exports, the verdicts it
  prints), not hand-written Lean terms that resemble a model.
- Modelling should be complete up to Vrai's documented limitations: Lean must not refuse
  features of our own language (see §10).
- **Rust performance is a hard requirement.** Nothing may slow the engine or search. Proof
  work lives in Lean and CI; the binary stays fast (§5).

Vrai has two parts (see [README](../README.md)):

1. **Effects.** Models talk to their environment through traits bound per model; vrai adds
   opacity, linearity and a commit rule so that swapping a handler does not change the
   rest of the model's meaning. Design: [F0014](F0014-effects-and-certificates.md).
2. **A Lean meaning.** The `.spock` surface is given a semantics in Lean
   ([F0019](F0019-surface-semantics.md)); Lean computes and proves verdicts; CI diffs
   spock's verdicts, counts and lowering against Lean.

**Success criteria (Recommended reading of the goal):**

- Every model spock accepts has a Lean meaning (no Lean refusals of spock features).
- Every spock verdict on the corpus agrees with Lean, checked in CI, with refusals counted.
- spock's lowering (`lower.rs`) is validated per model against the typed translation (F0020).
- Headline claims in [REVIEW.md](../REVIEW.md) are signed off by a human (#86).
- Scale-free proofs (F0017) for models too big to enumerate.

**Audience.** Engineers who write specs for distributed systems and want answers they can
trust; formal-methods researchers (a paper exists under `paper/`). Leo Stera, upstream
spock's author, is a collaborator; vrai's `spock/` is a vendored copy of his repository.
The repository has been public since Dec 11.

**Direction (Decided, Josh, Dec 11):** Lean is the only dependent core. The surface stays
plain (no dependent or refinement types for users). Tools generate proofs; users supply
invariants and rankings. Certified runs are opt-in.

## 2. Current priorities

Ranked as previous agents understood Josh's wishes on Dec 11-12. Verify with Josh.

1. **Close Lean refusals of spock's own language** (F0019, "Lean must not refuse our own
   features"). Includes Leo's upstream 0.16 language once merged
   ([#131](https://github.com/joshvera/vrai/pull/131), [#135](https://github.com/joshvera/vrai/issues/135)).
2. **Typed front end as the only meaning** (elab deleted in `7f04ab1`); land
   [#127](https://github.com/joshvera/vrai/pull/127) (one-pass acceptance, Josh picked it
   Dec 12). See [#134](https://github.com/joshvera/vrai/issues/134).
3. **Lowering validation coverage** (F0020): 188 of 264 translator models proved at
   `6a01069`; widen. C5 tracking is [#130](https://github.com/joshvera/vrai/pull/130).
4. **Anti-"verification theater"** follow-through: human sign-off (#86), remaining
   CI-gate rulesets on sibling repos, vacuity leftovers (§6).
5. **Unbounded liveness and `spock prove --infer`** (plan fully decided Dec 11, L0 started;
   §4.1).
6. **Effects language polish**: `effect` keyword soft rename
   ([#128](https://github.com/joshvera/vrai/pull/128), [#132](https://github.com/joshvera/vrai/issues/132)),
   generic/imported traits ([#70](https://github.com/joshvera/vrai/pull/70), [#136](https://github.com/joshvera/vrai/issues/136)).
7. **Remove SMT solvers eventually** (preference, §10): in-house LIA, solver-free inference.
8. Research items in §7, in the order listed there.

Parked by Josh: production monitor (#87, [#133](https://github.com/joshvera/vrai/issues/133)),
ambient effects ([#53](https://github.com/joshvera/vrai/pull/53)), Lean lowering as the
production front end (#40), filing raft-rs bugs upstream (#34-#37).

## 3. Active workstreams

Status at 2026-12-12 ~01:00 UTC. "Owner thread" means a Claude thread that may still
push; check the PR or issue for the latest head before touching its files.

| Workstream | State | PR / branch | Next step |
| --- | --- | --- | --- |
| F0019 typed translator, one-pass acceptance | PR open, mergeable, needs Josh's OK | [#127](https://github.com/joshvera/vrai/pull/127) `claude/project-thread-a1igml` | Merge on Josh's word. Caveat: models with properties the translator cannot give a meaning (about 20) are accepted without those properties rather than refused. [#134](https://github.com/joshvera/vrai/issues/134) |
| F0019 closing refusals | Ongoing; corpus accepted 288/288, cases ledger has `case0072` (recursive variant type) | ledgers `ci/elab_refused.txt` (empty), `ci/tr_refused_cases.txt` | Past-time properties via history fields; recursive types; properties without a meaning (`once`, `since`, branching, probabilistic). [#137](https://github.com/joshvera/vrai/issues/137) |
| F0020 lowering validation | 188/264 proved, merged (#121) | `ci/lowercheck_proved.txt` | Widen: `enabled` forms, sequence `elements` (needs a sequence length bound), `sum`, two-binder `setOf` with non-type outer binder, `random`, `toNat`. Recount lists with `ci/lowercheck.py`. |
| C5 review tracking | Codex PR | [#130](https://github.com/joshvera/vrai/pull/130) | Josh merges #129 then #130. |
| Upstream spock 0.16 merge | Draft, WIP | [#131](https://github.com/joshvera/vrai/pull/131) | See [#135](https://github.com/joshvera/vrai/issues/135). Upstream turns COI+POR on by default: pass `--exact` when comparing counts. |
| `effect` soft rename | PR open | [#128](https://github.com/joshvera/vrai/pull/128) | Decided (Josh, Dec 11): `trait` still accepted, effect-shaped `trait` warns with a mechanical fix; `trait` reserved for future plain traits; `effect` is contextual at item start, not a lexer keyword. [#132](https://github.com/joshvera/vrai/issues/132) |
| Generic/imported traits under effect checks | PR open (approved to merge when green) | [#70](https://github.com/joshvera/vrai/pull/70) | [#136](https://github.com/joshvera/vrai/issues/136) |
| Checks that pass on nothing (symreach, RQ2 floors) | Merged Dec 12 (#76) | — | Done. |
| Unbounded liveness, L0 | Started Dec 11 ~23:57Z | `claude/project-thread-cdc5v5` (not on GitHub at handoff time) | §4.1. |
| Nightly pipeline | Moved out of the PR gate (#117/#118), parallelised (#123) | `.github/workflows/pipeline.yml` cron 06:00 UTC | First nightly with the typed translator and `--jobs 4` is Dec 12 06:00 UTC: check it. |
| Production monitor F0021 | Parked | draft [#81](https://github.com/joshvera/vrai/pull/81), [#87](https://github.com/joshvera/vrai/issues/87), [#133](https://github.com/joshvera/vrai/issues/133) | Resume only on a trigger listed in #87. |
| Spockular skills | Results PR awaiting merge | joshvera/spockular#11, [#138](https://github.com/joshvera/vrai/issues/138) | Josh merges. All skills dropped by the pre-registered rule. |
| Headline claim sign-off | Waiting on a human | [#86](https://github.com/joshvera/vrai/issues/86) | Only a person signs. |
| FuzzTLA follow-ups | Open issue | [#116](https://github.com/joshvera/vrai/issues/116) | Record TLC outcomes for the 17 recursion-limit cases. |

## 4. Unpublished plans

These were designed in conversation and are not (or only partly) in the repository.

### 4.1 Unbounded liveness and `spock prove --infer`

- Origin: comparison with nuXmv/Spacer showed Spacer infers an unbounded bakery
  invariant with no hints while `spock check` never finishes. Josh chose to build
  `spock prove --infer` as milestone L1.
- **Decided (Josh, Dec 11):** L1 promise = "unbounded data, fixed process count"; any-N
  process models via a later spike (PC0) after L1. Non-vacuity obligation (NV0) for every
  model. Certificates live under `proofs/` beside the spec root. Process count: attempt
  and label (do not refuse). The Lean spike runs on Josh's Mac, not CI.
- Design: a solver-free learner is the default (mined qualifiers from guards and
  invariants, filtered on the engine's reachable states, phase-partitioned octagon hull,
  tiered Houdini). Spacer only as an optional `--oracle=spacer` after L1. Every
  certificate re-checked; z3 checks through plain `spock prove` until an in-house checker
  exists. Crash policy: retry once, re-prove cold, never commit a cache entry from a run
  that died. List runs use `--no-cache`.
- Spike evidence: the learner produced 34 certificates vs Spacer's 25 (a superset), 0
  false in 35; about 97% of checker queries were grounding plus simplex/branch-and-bound.
- Estimate: L0 about 4 days, L1 about 7 weeks. Machine closure for liveness is laid out
  as options (A/B/C/N), recommended NV0 plus option C at L2, not fixed.
- The full plan (index, L1 spec, L2+ including Lean and an in-house checker track,
  evidence, reviews) is in a private research folder and has not been committed. **Gap:**
  ask Josh whether to commit it as `docs/F00xx-unbounded-liveness.md`.

### 4.2 Removing z3 (in-house LIA)

- Spike on branch `claude/project-thread-wp5u5v` (`3d01cac`, no PR):
  `spock/crates/spock_lia` (no dependencies; reads captured z3 transcripts) and
  `formal/Lia` (Lean checker of Farkas/RUP certificates, `check_sound`, std axioms).
- Front end = sound relaxation of spock's SMT-LIB (arrays as finite maps, quantifiers
  instantiated at literal and symbolic keys). Unsat of the relaxation implies unsat;
  sat means unknown. The front end is trusted (not in Lean).
- Results on ewd998 obligations: closes all but 2-6 per model of the z3-unsat ones, 0
  wrong answers; about 3x slower than z3 end to end. All 1,976 certificates
  kernel-accepted (53-146 s kernel per model).
- Why slower: not the core. z3 wins through lazy quantifier instantiation (e-matching,
  relevancy, lazy array axioms). Ranked fixes: guard-limited keys (days), lazy
  instantiation (weeks), lazy array lemmas, then an e-graph (4-8 weeks).
- **Recommended next step:** `spock prove --solver=lia` with z3 fallback, certificates
  checked in CI. Not decided.

### 4.3 Claims, guarantees and routes

- Plan reviewed adversarially Dec 11: "every claim is a proposition; a dispatcher routes
  it to check, abstract interpretation or prove; Lean certificates on every route".
- Blockers found: routes prove different things (scope instance vs all N; the engine's
  `enabled` ignores constraints while Lean's constrained refinement does not); the
  enumerate route has no certificate at scale; Lean checking is 10-100x slower than z3.
- **Recommended:** the author picks the guarantee (scope, constraints, trust), the tool
  picks the method; implement RFD0009 `where` first with a perf gate; claims discharged
  by prove are skipped by check only if no action guard reads them (an erasure rule after
  Theocharis & Brady); a Lean VC generator from the typed translation is the missing
  piece. Keyword `with` vs `where` and an RFD0009 revision were left for Josh.
- Not owned by anyone: counting guard-dominated `where` obligations; a Lean statement of
  the erasure rule.

### 4.4 Surface-level errors over a Lean core

- Verdict: never show core terms. Every failure = span + `.spock` value + behaviour step.
- Ranked designs: (1) blame the false conjunct on the failure path, (2) a span on every
  failure, (3) typed holes, (4) one diagnostic schema (codes, spans, suggestions,
  guarantee/method/trust) with text and JSON renderers plus `spock explain`, (5) replay
  and validate solver models, (6) causal trace highlighting, (7) Lean failures as located
  tool faults. No LLM rewriting layer.
- Audit facts: invariant violations name the function, not the false conjunct; prove
  JSON failures have no location; "SMT does not support fixed-width integers" spans the
  whole model line; Lean refusals are bare strings.

### 4.5 Relational (2-safety) checks

- Case: S3-style bucket namespace vs Garage per-key aliases; noninterference of key A
  from key V. Branch `claude/project-thread-mgye5x` (`4e60a79`, `research/relational/`,
  no PR). Model follows Garage docs, not checked against Garage source.
- Costs: naive self-composition about 240x |R|^2 and OOMs at 3 names; a lockstep product
  costs |R| times the second copy's observable state; purge costs exactly |R| when NI
  holds (deterministic models only). Runs on today's spock.
- **Recommended:** a `relational` desugaring (observe fn + low actions to a lockstep or
  purge product), paired traces, and a Lean product definition. Liquid types: no static
  refinement typechecker; Nat plus RFD0009 `where` on aliases/fields fed to prove.

### 4.6 Pure traits follow-ups

Pure traits with laws merged (#109, `docs/pure-traits.md`). **Recommended** (not decided):
Rust surface plus coherence, C++20-concepts-style checking (monomorphise then check; the
Lean mirror reuses the checker), laws discharged by check or prove, body-once checking
later, no refinement type system.

### 4.7 Production monitor (parked)

Rev 3 design in draft #81. Experiments (in conformance-testbed draft PR 45): raft-rs
cluster with kill/partition faults, etcd 3.5.5 defrag bug (monitor caught it in about
1.2 s median vs etcd's own check at about 37 s, 0 false alarms after a slack amendment),
NATS JetStream truncation (caught a silent loss NATS does not report). Verdict so far:
latency gain, no new bug class. Resume triggers are in #87.

### 4.8 Engine proof and "Vrai in Vrai"

- Verifying the Rust engine in place (Verus/Aeneas) was judged not viable (about 38K lines,
  JIT). **Recommended** order: M0 a proved trace/lasso replayer for every "violated"
  answer; M1 safety checker over `SpockIR.Eval` diffed against the engine's reachable set;
  M2 liveness through verse-lab/Lasso (a proved Lean LTL checker) fed the engine's state
  set. Josh asked "is it worth it?": the answer given was only M0 now, since bugs found so
  far were in trace/cover/symmetry, not check verdicts. Not started.
- "Vrai in Vrai" passes modelled the engine's concurrent core, seen-set tables, symmetry
  and liveness in `.spock` (some with effects, per Josh's preference). Found and fixed: a
  grow-OOM hang, symmetry wrong answers (sequence comprehension and `sum` overflow over
  atoms), walks dropping properties, a false commit-rule error with fairness on op
  actions. All fixes merged in joshvera/spock or vrai.

## 5. Architectural decisions

| Decision | Status | Why / rejected alternatives |
| --- | --- | --- |
| Rust engine stays the production checker; Lean checks it from outside | Decided (Josh, Dec 9-10) | A Lean lowering replacing `lower.rs` was rejected as the default because Rust performance is a hard requirement; kept as option #40. Lowering validation is CI-only, depends on the Lean toolchain, and makes **no spock changes** (Decided Dec 10: no bundled checker binary, no `spock check --verify`, no always-emitted certificate). |
| Typed translator is the only Lean meaning of `.spock`; `elab` deleted | Decided (Josh, Dec 11, "full cutover") | Two typers would need a soundness proof of one against the other. One-pass acceptance (#127) chosen Dec 12 over proving "`check` accepts implies translation succeeds". |
| Lean reads the parser's raw AST; every Rust rewrite that decides acceptance or meaning is ported to Lean | Decided (Josh, Dec 11) | E.g. pure-trait desugar, effect `lift`. Avoids trusting Rust desugars. |
| Lean is normative on disagreement; Lean accepts a superset of Rust's effect checks; checked i64 | Decided (Josh, Dec 10) | Checked 64-bit integers project-wide (not math Int), matching spock. |
| Per-model certificates retired (M12) | Decided (Josh, Dec 10) | Replaced by proved checker + proved lowering + symmetry once for all models. Kept `spock check --certificate` JSON for the direct engine-graph-vs-TLC differential. |
| Strict machine closure | Decided (Josh, Dec 11) | spock errors (cause `fairness`) when a reachable state has no fair behaviour and the model has LTL properties and fairness. `possibly_fair` excluded on purpose. A first version costing 30-50% was rejected for perf; final uses a syntactic sub-action shortcut plus a lazy walk. Revisit with unbounded fairness. |
| Refinement under constraints; constrained enabledness | Decided (Josh, Dec 10) | Target models as spock checks them (ewd998 N=4). Rejected: K-guarded variants, math ints. |
| Erring spec images rejected in refinement, checked once per distinct spec state | Decided (Josh, Dec 10) | Old verdict depended on branch order. Caching keeps cost near zero. |
| Packing on by default; perf gated against upstream | Decided (Josh, Dec 11) | Re-measured as free. `spock-perf` job in the gate compares to upstream `e8cf703`. |
| Symmetric engine refuses at least what Lean's `evalS` refuses | Decided (Josh, Dec 9) | Engine may be stricter, never answer where `evalS` refuses. Lean symmetric mode widened "as wide as soundly possible". |
| Effects explicit form is the documented surface; ambient desugar parked | Decided (Josh, Dec 10) | Ambient adds no semantic reach and hides dropped results. |
| Several fields of one effect trait; n carrier fields in Lean | Decided (Josh, Dec 10) | Built (#71, #100) though motivation was thin; Josh: "nice convenience". |
| Nested effect carriers in components | Recommended against | Use sans-IO components with keyed handle maps on `State`. |
| Handler SROA only with `--coi/--por` and only when they act | Decided by measurement | Always-on SROA cost +27% on lamport_mutex. |
| No abort reasons in logs; one optional partial last line | Decided (Josh, Dec 8) | Two-valued verdict. |
| `effect` as a soft rename of `trait` | Decided (Josh, Dec 11) | §3. |
| Meaning by expected type, not keywords | Adopted (`docs/type-directed-syntax.md`, #107) | Unsuffixed literals take the expected fixed-width type. Casts stay explicit. |
| Fork RFDs use an `F` prefix; never amend Leo's RFDs | Decided (Josh, Dec 6) | Avoid number collisions with upstream. |
| Pipeline cross-check out of the PR gate, nightly only | Decided (Josh, Dec 11) | 75-minute build. Differential checks stay on PRs; power checks (seeded bugs, mutants) nightly; determinism subset on PRs. |
| No merge queue; ruleset requires the single `required` check, 0 approvals, not strict | Decided (Josh, Dec 11) | Merge queue is org-only. Josh declined required approvals. |
| Spock driven in-process like quint-connect (`spock_trace::drive`) | Built (#115/#119/#125) | Aligned with Leo's DST plugin names; Session demoted to hidden plumbing. |

Rejected outright: a refinement type system for users; an LLM layer rewriting errors;
user-defined literal syntax; Spacer (or any SMT) in the search hot path; Veil export
instead of a single-IR spock-native design (Dec 5).

## 6. Known weaknesses

Correctness and claims:

- Proofs cover a Lean checker and the Lean meaning, not the spock binary. The link is
  differential (verdict diff, VM diff, lowering check), not a proof. Lowering check is
  one-directional (IR safe implies typed model safe) and covers 188/264 models.
- Theorems about `.spock` files use `native_decide` (trusts Lean's compiler): the front
  end's hash maps don't reduce in the kernel.
- Liveness does not transfer across effect handler substitution (only safety does;
  liveness needs `Reflects`). Effect form does not read handlers: `ok_r_*` cases refused;
  `ok_same_iface` gap.
- About 20 models have properties the translator gives no meaning; under #127 they are
  accepted without those properties (warning needed).
- Fairness under constraints: the engine's enabledness ignores constraints, so liveness
  can pass vacuously (TLC does the same).
- Upstream spock 0.16 still gives 15 wrong answers that vrai fixes (symmetry hides
  violations, vacuous ok, erring spec refinements, commit drop through `any` over an
  empty type, `i64::MIN % -1`). Not reported upstream (needs Josh).
- `redb` model: crash safety only became meaningful after `store.spock` named the write in
  flight (testbed PR 44); `testbed specs/redb/redb.spock` needs a pre-traits spock build.
- Showcase vacuity (fixed or documented in #82): hand token ring safety was a range
  closure; remaining items: `paper/certs.tex` cites deleted certificate theorems,
  `ESimW` only on reachable states, `hStepAgree` unproved, TLC spec fairness unexercised,
  `tla2tools.jar` sha256 pin.
- Parser grammar gaps (no wrong trees): 1-tuple patterns/types collapse, range-type paren
  lookahead stops at commas, `type T = f(1)..3;` parsed as a variant, errors in range
  bounds swallowed, closure bodies ignore the no-struct restriction,
  `-9223372036854775808.abs()` fails, RFD0001 precedence table drift. u64 literals above
  `i64::MAX` unsupported (AST stores i64).
- `effects::visit::Subst` name capture fixed in #101; the rewrite fuzzer has an
  alpha-renaming mode (R16).
- Walk coverage credits a guard id in a weaker form (short-circuit under a unique-cause
  id, about 50 of 6,252). Symmetry `choose` emits a load-time warning; an encountered tie is refused at runtime with exit 150.

Process:

- No branch rulesets on conformance-testbed, model-checker-hardening, spockular
  (script exists; Josh applies). vrai's ruleset requires `required`.
- REVIEW.md sign-offs C1-C9 blank (#86).
- Many `claude/*` branches still have `runs-on: jog` in old workflow copies; pushing to
  them can bill the Jog runner service.
- About 491 older commits are Claude-authored with co-author trailers (not rewritten).

## 7. Research agenda

Ordered by previous agents' sense of value.

1. Unbounded liveness / `--infer` (§4.1).
2. Solver-free checking stack: CDCL bit-blasting with LRAT for Lean's `bv_check` (fixed N),
   an EPR prover (forall over atoms), octagon closure, then simplex+B&B with Farkas
   certificates (§4.2). Spacer only as an optional oracle. Staged: 0 certificate store and
   cache; 1 bounded inference (measures coverage); 2 octagons; 3 in-house LIA (removes z3
   from LIA-only prove); 4 oracles. Out of scope: parametric N, forall-exists beyond EPR,
   nonlinear.
3. Claims/guarantees/routes with `where` (§4.3); relational checks (§4.5).
4. Surface errors (§4.4).
5. Gaps from "limits of TLA+ for real programs": forall-forall hyperproperties via product
   models; qualitative probability via fairness; real time stays nondeterministic; weak
   memory/heap as effects.
6. Engine proof M0 (§4.8).
7. Cost/probability/time checkers (offered, unanswered; Munta port and Rust DBM zones for
   time were mentioned).

Dead ends and negative results worth knowing:

- Spockular agent skills: every skill failed the pre-registered rule (no control failure
  rate reached 25%); invest in spock docs instead.
- Learned walk weights: inverse weighting backfired in simulation.
- Wrapping typed nodes into the old elaborator broke nested patterns (256 refusals);
  replaced by the typed translator.
- Caching `~/.elan` in CI was no faster than downloading.
- The 2-safety naive self-composition OOMs at 3 names.
- Familiar syntax: no controlled study isolates it; user pain is semantics, errors and
  counterexamples.

## 8. Infrastructure

- **Build.** See [README build section](../README.md#build). Lean 4.36. In cloud
  containers `release.lean-lang.org` is blocked: download `lean-4.36.0-linux.tar.zst` from
  the GitHub releases page, extract with Python `zstandard`, `elan toolchain link`. Full
  `formal/Pipeline` build about 12-13 minutes on 4 cores; `Pipeline.Proofs.Big` is not in
  the default build: build it before `scripts/axioms.lean`. Never run two Lean builds at
  once on a 15 GB machine (OOM). `lake env lean` on `native_decide` files runs
  interpreted; use `lake build`.
- **Rust.** `cargo build --release --bin spock` in `spock/`. Do not run `cargo fmt --all`
  (the tree is not rustfmt-clean). z3 5.5.0 for prove tests (`pip install z3-solver`); one
  `spock_smt` progress triage test fails on main due to z3 unknowns.
- **CI.** `gate.yml` calls suites as reusable workflows; path filters only in `gate.yml`;
  final job `required` is the only required check. `ci/filters_check.py` verifies the
  filter lists; `ci/memo.py` skips suites whose inputs already passed. Every PR adding a
  suite conflicts on the `required: needs:` line. Runner: `vars.CI_RUNNER || 'jog'`.
  Pipeline (Lean vs spock corpus) runs nightly 06:00 UTC; `nightly.yml` 06:30 UTC with
  `full` inputs. `verdicts.yml` full set on push to main paths/dispatch on GitHub runners.
- **Runner policy (Decided, Josh, Dec 11):** no heavy mutant or eval load on Jog; heavy
  checks only on GitHub-hosted runners and only when necessary. Eval campaigns
  (`eval-redb.yml`, `eval-raftrs-ready.yml`) are dispatch-only and not required.
  Earlier, long eval runs went to Josh's Mac through a remote session.
- **Merging gotchas.** Repository disallows auto-merge. `paper.yml` no longer pushes PDFs
  to PR branches (#95). Stacked PRs retargeted to main need a push before `required`
  runs. Merge commits must be authored as Josh (use `git merge --no-commit` then
  `git commit --author`).
- **Expensive commands.** `ci/elabdiff.py diff`/`mutants` (minutes with `--jobs 4`;
  `inner_serial` and `game_of_life four_by_four` are slow, listed in `ci/elab_slow.txt`);
  raft-rs Ready mutant campaigns (hours per leg); FuzzTLA 1M campaigns (TLC about 139 h
  worker time).
- **Datasets.** Corpus: `spock/specs`, `specs.txt`; TLA+ pairs with recorded TLC answers
  (180) in `tlc/`; raft-rs Ready mutants (453) and redb faults (22) in
  conformance-testbed; FuzzTLA regressions (112 cases) in model-checker-hardening
  `script/spock/regressions/`.
- **Data outside GitHub.** FuzzTLA crash entries and corpora live only on Josh's Mac
  (`~/fuzztla-corpora`); redb Mac run outputs under the testbed checkout there.

## 9. Related repositories

| Repository | Purpose | Relation to vrai |
| --- | --- | --- |
| [leostera/spock](https://github.com/leostera/spock) | Upstream checker (Leo) | Vendored in `spock/`, last synced 0.15 `e8cf703` (+ COI/POR proofs `5e74e1c`); 0.16 merge in #131. Never file upstream issues/PRs without Josh's permission. |
| [joshvera/spock](https://github.com/joshvera/spock) | Josh's public fork, trunk `test-generation` | Test generation (`--cover`, walks, shrinking, trace). Engine fixes found by vrai work were landed here too. Do not name vrai's former private repo in it. |
| [joshvera/conformance-testbed](https://github.com/joshvera/conformance-testbed) | Drivers and specs for real systems (raft-rs, redb, Paxos, kvs...), mutant evals | redb and raft-rs Ready case studies; monitor experiments (draft PR 45). |
| [joshvera/model-checker-hardening](https://github.com/joshvera/model-checker-hardening) | FuzzTLA (TLC vs Apalache vs spock differential fuzzing) | Regressions replayed in CI; #116. |
| [joshvera/spockular](https://github.com/joshvera/spockular) | Agent skills for spock, ablation harness | Results PR #11; skills dropped. |
| verse-lab Lasso / Veil / Velvet / Loom | Lean verification frameworks | Transcriptions under `formal/` (Apache-2.0, see NOTICE.md); Lasso is the candidate engine for liveness M2. |
| pae-labs/Diffo | Differential testing standard | `ci/diffo/` target. |

## 10. Josh's preferences

- Rust performance is a hard requirement; prove things in Lean/CI, never slow the engine.
- When modelling spock's engine in Vrai, model step semantics **with Vrai effects** to
  stress-test the language.
- Lean must not refuse our own language features. Port every Rust rewrite that decides
  acceptance or meaning to Lean.
- Prefer no-dependency designs; hope to remove SMT solvers; no Spacer in the hot path.
- Lean is the only dependent core; the user-facing surface stays plain.
- "We need to unlock as many models and cut as many invalid models as possible."
- Strictness over vacuity: refuse instead of answering when unsure.
- Every property should ship with a model that breaks it.
- Do all Vrai work in this repository (not the spock fork).
- On GitHub: no review scores or letter/number grades; say what a test or check shows.
  Commits on vrai authored as Josh, no co-author trailers. Do not name the former private
  repo in joshvera/spock.
- Merges, external reporting (upstream issues, raft-rs bugs) and repository settings are
  Josh's. He often approves in batches ("merge those as they finish building").
- Long runs go on GitHub from a pushed branch; heavy runs only when necessary.
- Keep going through milestones without stopping to report; stop only for design
  decisions, and present those as a short choice with a recommendation.
- Writing style: plain, short sentences; distinguish implemented from proposed (see
  CLAUDE.md "Technical writing").

## 11. Recommended next ten tasks

1. **Merge sequence (Josh):** #129, #130, then #127, #70, #128. Acceptance: main green,
   `required` passes, review packet re-rendered (`tools/review/review.py`).
2. **Check the Dec 12 nightly pipeline** (first run with the typed translator and
   `--jobs 4`). Acceptance: elabdiff census/diff/mutants/lowercheck pass, timings recorded
   in the run summary; failures filed as issues.
3. **Warn on properties the translator drops** (#127 caveat). Rationale: silent omission is
   a vacuity risk. Acceptance: a counted ledger (like `ci/elab_refused.txt`) of dropped
   properties with a CI floor, and a user-visible note.
4. **Finish the upstream 0.16 merge** (#131/#135) and run the vrai-vs-upstream verdict diff
   with `--exact`. Acceptance: corpus verdicts unchanged except listed, intended
   differences; perf gate green.
5. **Close F0019 refusals for 0.16 features and past-time properties** (#137).
   Acceptance: `ci/tr_refused_cases.txt` shrinks; `ci/elabdiff.py census`,
   `ci/elabdiff.py trir` (check-case ledger), and `ci/elabdiff.py diff` (corpus) agree.
6. **Widen F0020 lowering check** (`enabled`, sequence elements, `sum`). Acceptance:
   `ci/lowercheck_proved.txt` grows; no new `differ`.
7. **Unbounded liveness L0** (§4.1). First commit the plan to `docs/` if Josh agrees.
   Acceptance: per the plan's L0 exit (certificate store, obligations, cache).
8. **`spock prove --solver=lia` behind a flag with z3 fallback** (§4.2). Acceptance: same
   prove answers on the corpus; certificates checked in CI on a small set; no change to
   `spock check` speed.
9. **Diagnostic schema, step 1: blame the false conjunct** (§4.4). Acceptance: invariant
   violations name the conjunct with a span; JSON carries the location.
10. **Remaining vacuity/theater items** (§6): rewrite or drop `paper/certs.tex` stale
    citations, exercise TLC spec fairness, fix the `tla2tools.jar` pin. Acceptance: each
    has a test that fails without the fix.

## Handoff issues

Issues titled `[Handoff] <workstream>`, written by the threads that owned the work:

- [#132](https://github.com/joshvera/vrai/issues/132) `effect` soft rename
- [#133](https://github.com/joshvera/vrai/issues/133) Production monitor (F0021)
- [#134](https://github.com/joshvera/vrai/issues/134) Typed front end (F0019 S4e)
- [#135](https://github.com/joshvera/vrai/issues/135) Upstream spock 0.16 merge
- [#136](https://github.com/joshvera/vrai/issues/136) Generic and imported traits
- [#137](https://github.com/joshvera/vrai/issues/137) F0019 surface semantics coverage
- [#138](https://github.com/joshvera/vrai/issues/138) Spockular skills
- [#139](https://github.com/joshvera/vrai/issues/139) redb case study
- [#141](https://github.com/joshvera/vrai/issues/141) F0020 lowering check

Filed with this document, for work whose threads had finished:

- [#142](https://github.com/joshvera/vrai/issues/142) Replace z3: in-house LIA (§4.2)
- [#143](https://github.com/joshvera/vrai/issues/143) Claims, guarantees, `where`, relational checks (§4.3, §4.5)
- [#144](https://github.com/joshvera/vrai/issues/144) Errors in `.spock` terms (§4.4)
- [#145](https://github.com/joshvera/vrai/issues/145) Proof certificates (F0017) after M2b
- [#146](https://github.com/joshvera/vrai/issues/146) Vacuity and theater leftovers (§6)
- [#147](https://github.com/joshvera/vrai/issues/147) Parser grammar gaps (§6)
- [#148](https://github.com/joshvera/vrai/issues/148) Engine proof M0 / Lasso (§4.8)
- [#149](https://github.com/joshvera/vrai/issues/149) Effects theory open gaps (§6)

Older open issues still current: #34-#37 (raft-rs bugs, held until Josh triages),
#40 (Lean front end option), #86 (sign-off), #87 (monitor, parked), #116 (FuzzTLA).
More `[Handoff]` issues may appear (unbounded liveness's owner thread was still active):
search issues for `[Handoff]`.

## 13. Branches and work outside GitHub

Branches with unmerged work and no open PR (all on origin; none deleted):

| Branch | Contents | Status |
| --- | --- | --- |
| `claude/project-thread-wp5u5v` | In-house LIA spike (§4.2) | Research; no PR by design. |
| `claude/project-thread-mgye5x` | Relational checks research (§4.5) | Research. |
| `claude/project-thread-k9lphj` | Old paper drafts (72 commits ahead) | Superseded by `paper/` on main. |
| `claude/project-thread-sxyykr` | raft-rs Ready eval results and Jog workflow | Results; workflow replaced by `eval-raftrs-ready.yml`. |
| `claude/project-thread-y9raim` | redb Jog workflow (#31 closed) | Superseded by `eval-redb.yml`. |
| `claude/project-thread-f65t4m` | User-effects doc rev 9.1 | Superseded by later revisions on main (check before deleting). |
| `claude/project-thread-8ejd8e` | #66 (closed, landed through #71) | Obsolete. |
| `claude/project-thread-t63a4d` | #92 (closed) | Check; determinism landed via #106. |
| `loop-core`, `leslie`, `lentil-tla`, `claude/project-thread-{kp865s,91cahs,5g3mah}` | Early transcription/import branches, 0 commits ahead of main | Obsolete. |

Most other `claude/*` branches are heads of merged PRs and are safe to delete (Josh's call).

Work not on GitHub at handoff time:

- Unbounded liveness L0 branch `claude/project-thread-cdc5v5` and plan files (private
  research folder).
- Lowering-check diagnostics (`Explain.lean`, `WhyA.lean`, `WhyT.lean`) and local CI
  mimics lived in ephemeral containers; recreate from `ci/lowercheck.py` if needed.
- In-house LIA z3 transcript captures (ephemeral); regenerate from `spock prove`.
- Upstream verdict-diff raw results (ephemeral); method in §6 and #135.
- FuzzTLA corpora and crash entries, redb run outputs: Josh's Mac.
- Research reports and design reviews from earlier conversations sit in a private project
  folder; the conclusions are summarised here and in the linked issues.
