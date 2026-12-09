# Pipeline: verified verdicts on Typed TLA models

A model is a Typed TLA term (`Model`: assumptions, init action, next action over `self`,
invariants, deadlock flag). `Safe M` says, in Typed TLA's semantics (`eval`, `evalAction`,
`Reachable`): the assumptions hold, an initial state exists, nothing reachable errs, every
invariant holds on every reachable state, and (if `deadlock`) every reachable state has a successor.

Trusted: Lean's kernel and Typed TLA's semantics. Then, for a verdict about a hand translation
(`TokenRing.lean`, `Paxos.lean`, `LostUpdate.lean`), that translation; and for a verdict about a
`.spock` file (`Surface/`, below), spock's parser, the exporter `tools/spock/ast_dump.rs`, the
decoder, and `elabModel` as the definition of the file's meaning.

- `Rep.lean`: `rep_sound`, the one safety theorem, over a representation relation. The identity
  instance is used now; IR lowering and symmetry are later instances (plan F0018).
- `Check.lean`: `checkTree M t`, a closure check of a state tree; `checkTree_sound : … → Safe M`.
  Needs no search-tree invariant.
- `Verify.lean`: the search runs inside the term, so there is no certificate. `verifyK` (structural
  BFS) is for `decide +kernel`; `verifyN` (`Std.TreeSet`) is for `native_decide`.
- `Replay.lean`: refutations. `refuteB_sound : refuteB M fuel = true → ¬ Safe M` (invariant
  violation, error or deadlock on a replayed trace).
- `Live.lean`: liveness under `WF(next)`, on `TypedTLA.Temporal`. `Stab M P` is `◇□P`, `LeadsTo M P Q`
  is `P ~> Q`. `stab_rep` and `leadsTo_rep` are the generic theorems; `stab_sound : checkStab M P t rk
  = true → Safe M ∧ Stab M P` and `leadsTo_sound : checkLeads M P Q t u rk = true → Safe M ∧ LeadsTo M
  P Q` hold for any trees and any rank. `verifyStabK`/`verifyStabN` and `verifyLeadsK`/`verifyLeadsN`
  compute the trees and the rank in the term. Sound only: completeness is not proved, so a
  rejection means nothing.
- `Search.lean`: untrusted search, used by `verifyN` and `scripts/counts.lean`.
- `Tree.lean`: the state tree and breadth-first search, generic in the element type and its order;
  used at `Val` (`verifyK`) and at `SpockIR.Val` (`verifyIR`).
- `IR/`: the lowering to the Lean mirror of `spock_ir` (`formal/SpockIR`), proved once for all
  models. See below.
- `Layout.lean`: records as right-nested pairs (`tup`, `fld`), shared by the hand translations
  and `elabModel`.
- `Surface/`: models from `.spock` files, not hand translations. See below.

## Verdicts through the IR (`IR/`)

`verifyIR M` lowers `M` to an IR program, searches the IR's states inside the term, and checks
closure on a tree ordered by `SpockIR.Val.cmp`. Short-circuit evaluation only; no symmetry.

| File | Content |
|---|---|
| `Values.lean` | `enc : Val → SpockIR.Val`; `Canon`; `cmp_enc : Canon a → Canon b → SpockIR.Val.cmp (enc a) (enc b) = Val.cmp a b`; `enc_inj : Canon a → Canon b → enc a = enc b → a = b` |
| `Inv.lean`, `Ops.lean` | inversion of `evalF` per IR construct; the IR's set, map and range operations on encodings |
| `Lower.lean` | `lowerE`, `lowerA : Nat → Scope → … → Option …`; `Scope`, `EnvRel`, `EnvRel.put_fresh` |
| `SimE.lean` | `sim_e : lowerE N σ e = some x → SimE N σ e x`, where `SimE` says: if `evalF` returns `w` under a related frame, then `eval` returns a canonical `v` with `enc v = w` |
| `SimA.lean` | `sim_a : lowerA N σ a = some st → EnvRel N σ ρ env → collect (outs (stepD (semAt n c fuel) env st)) = .ok l → Listed (evalAction ρ a) l`. `Listed r l`: no error; every Typed TLA successor is canonical and its `enc` is in `l`; every member of `l` is the `enc` of a successor |
| `Model.lean` | `lowerModel M N : Option Program`; `lowerModel_lowers : lowerModel M N = some P → Lowers M (ctxOf P)` |
| `Check.lean` | `checkIR_sound : Lowers M c → checkIR c t = true → Safe M`, an instance of `rep_sound` with `R s x := Canon s ∧ enc s = x`; `verifyIR_sound : verifyIR M frame fuel = true → Safe M` |

`lowerE` covers every Typed TLA expression constructor except the six bit-vector ones (`bvLit`,
`bvArith`, `bvDivRem`, `bvBitwise`, `bvNot`, `bvCmp`), which it rejects, as it rejects an unbound
variable and a binder depth above the frame size `N` (default 32). `lowerA` covers every action
constructor. Typed TLA's `tagRank` is renumbered to the IR's so that the two orders agree.

Strict lowerings, where the IR accepts what Typed TLA rejects: `mem x c` becomes
`subset (set [x]) c`; map index and update check `keys m` first; `seqLen` and `seqIdx` check
`concat s (seq [])` first. `mem_nonstrict_unsound` proves that lowering `mem` to the IR's `mem`
cannot satisfy `SimE` (the IR's `mem` answers on a map; Typed TLA's errs).

An IR error or a rejected lowering makes `verifyIR` false, which proves nothing. Typed TLA's
integers are unbounded and the IR's are checked i64, so `verifyIR` can be false where `verifyK`
is true; the converse is `verifyIR_sound`.

Not implemented: exhaustive evaluation and symmetry (plan M4); atom blocks (every atom encodes
with type 0); the pointwise diff of the hand terms against Spock's own IR dump.

## Verdicts about `.spock` files (`Surface/`)

Implemented (plan M5). `tools/spock/ast_dump.rs` writes the syntax tree `spock_syntax::parse`
returns, as JSON. `elabModel file model : Except String Model` turns one model of that tree
into a Typed TLA `Model`. A verdict is `OfElab file model P := ∃ M, elabModel file model = .ok M
∧ P M`, with the tree in the statement: the checker runs `elabModel` inside the closed term, so
the kernel (or the compiler) computes the model.

| File | Content |
|---|---|
| `Ast.lean` | `spock_syntax::ast`, constructor for constructor, without spans |
| `Decode.lean` | `decodeFile : Json → Except String File` |
| `Elab.lean` | `elabModel`, `elabFull` (the model, its `eventually(always(p))` properties, and the settings it ignored), `elabPred` |
| `Verify.lean` | `OfElab`, `ElabSafe`, `ElabStab`; `checkElab_sound`, `elabSafeK`, `elabSafeN`, `elabUnsafeK`, `elabStabN` |
| `Gen/*.lean` | the trees of `token_ring.spock`, `paxos.spock` and `lost_update.spock` as Lean terms, written by `pipeline lean`; CI fails if they are not what the exporter gives |
| `Diff.lean` | the pointwise diff of `elabModel` against spock's IR |
| `Cli.lean`, `Main.lean` | the `pipeline` executable: `census`, `diff`, `count`, `lean` |

spock has no resolved or typed tree: `spock_types` goes from the parser's tree to `spock_ir`
in one pass. So `ast_dump` exports the parser's tree and `elabModel` resolves names and infers
the types it needs itself (which field a name is, set or map, the constructors of a variant).
Spock's resolver, type checker and lowering are therefore not trusted; `elabModel` does not
type-check, and is meant for files spock accepts.

What `elabModel` does: records are right-nested pairs; constructor `i` of an `n`-constructor
variant is `inr^i (inl payload)`, the last `inr^(n-1) payload` (`Option` is `None | Some`);
atoms are `atomLit` by index; calls are inlined, a parameter `p` of `f` bound as `f.p`;
constants are inlined; the ranges in the state's declared type become the first invariant;
`let x = one_of(maps(D, R))` is one `oneOf` per element of the closed set `D`; `len` of a set
or map over an enumerable type is a sum of membership tests; `min` and `max` are `choose`.
It rejects, with a message, everything else: sequences, set comprehensions with several
binders, `subsets`, `match` in an action, patterns in binders and `let`, recursion, closures,
bit vectors, names of another file, and the settings `constraints`, `step_properties`,
`terminal`, `inductive`, `hidden`, `log` and effect handlers. It accepts and ignores
`refines`, `symmetry`, `expect`, and `properties` and `fairness` other than
`eventually(always(p))` under `weakly_fair(next)`: `Elabd.ignored` lists them.

**The diff.** `elabModel` is a definition and is tested, not proved. `pipeline diff` runs the
IR that spock's own front end lowers the same file to (`tools/spock/ir_dump.rs`) with the
reference evaluator `SpockIR.Ctx`, breadth-first from its initial states, and at each state
`x`, with `back x` the state in `elabModel`'s layout, compares: the successor sets (as sets,
under `back`) and whether the step errs; the value of every `fn f(self) -> Bool` of the state
on both sides, the invariants among them; the declared-types invariant against the IR's
types. It compares the same at typed states drawn at random, reachable or not, and once per
model the initial states, the assumptions, the invariants' names and the deadlock setting.
`ci/elabdiff.py` runs it on every model `elabModel` accepts and on source mutants.

Measured on the in-tree `spock/` (150 files, 255 models):

- Census: `elabModel` accepts 43 models (24 with nothing ignored), in 33 files. Most frequent
  first rejections: `step_properties` 32, `constraints` 30, a sequence 20, a call of a builtin
  or of another file 19, `match` in an action 16, `terminal` 15, a type of another file, `Nat`
  or a bit vector 13, a set comprehension with several binders 12.
- Diff: 43 of 43 accepted models agree (5,783 reachable states at most 300 a model, 8,600
  sampled states, 48,007 comparisons, none inconclusive; 70 s, of which 60 s is the reference
  evaluator sorting token ring's 46,656 initial states).
- Mutants: 119 one-token mutants of the functions and actions of the three specs. spock
  rejects 17. Of the other 102 the diff kills 96, 71 of which leave the state and transition
  counts unchanged. The 6 survivors are listed in `ci/elab_mutants_expected.txt`: 5 change an
  assumption without changing its value for the model's constants, 1 changes the refinement
  mapping, which `elabModel` ignores. 106 s.
- Seeded bugs in `elabModel` (run by hand, not in CI): exclusive ranges taken as inclusive,
  `>` as `>=`, a struct update reading the wrong field, `Some` built as `None` are each
  reported; "a match takes its last matching arm" is not, since no match in the three specs
  has overlapping arms.
- `elabModel`'s state and transition counts equal `spock check`'s: token ring `six`
  46,656 / 248,832; Paxos 25 / 82, 3,921 / 23,467 and 185,369 / 1,350,916.

Not implemented: the diff against the engine itself (it goes through `SpockIR.Ctx`, which
`ci/walkdiff.py` compares with the engine at the pinned `SPOCK_REV`, while this diff uses the
in-tree `spock/`, whose syntax tree is newer); verdicts through the IR (`verifyIR`) or under
symmetry for elaborated models; refinement; a type check in `elabModel`.

## Theorems

| Theorem | Model | States | Checked by | Time |
|---|---|---|---|---|
| `tokenRing33`, `tokenRing44` | token ring 3x3, 4x4 | 27, 256 | kernel | 57 s for `Proofs/Kernel` (45 s before the liveness proofs; 4 shared CPUs) |
| `tokenRingStab33` (`◇□unique_token`), `tokenRingLeads33` (`c[0] = c[2] ~> c[0] ≠ c[2]`) | token ring 3x3 | 27 | kernel | |
| `paxosOne` | Paxos one_acceptor | 25 | kernel | |
| `lostUpdateOne`, `lostUpdateTwo` (refuted) | lost update | 3, violation at depth 5 | kernel | |
| `tokenRing55`, `tokenRing66` | token ring 5x5, 6x6 | 3,125, 46,656 | `native_decide` | 27 s for `Proofs/Native` (5 s without `tokenRingStab66`) |
| `tokenRingStab55`, `tokenRingStab66` (`◇□unique_token`; 6x6 is spock's `six` with its property `stab`) | token ring 5x5, 6x6 | 3,125, 46,656 | `native_decide` | |
| `paxosThree` | Paxos three_acceptors | 3,921 | `native_decide` | |
| `paxosThreeBallots` (`Proofs/Big`, not in default build) | Paxos three_ballots | 185,369 | `native_decide` | 1m7s |
| `tokenRing33IR`, `paxosOneIR`, `lostUpdateOneIR`; `lostUpdateTwo_ir` (`verifyIR` false) | through the IR | 27, 25, 3 | kernel | 60 s for `Proofs/IR` |
| `memOnMap_rejected`, `lenOfSet_rejected`, `chooseEmpty_rejected` | models whose Typed TLA run errs: `verifyIR` false | | kernel | |
| `tokenRing44IR`, `tokenRing55IR`, `paxosThreeIR` | through the IR | 256, 3,125, 3,921 | `native_decide` | ~5 s for `Proofs/IRNative` |
| `Elab.paxosOneAcceptor`, `Elab.lostUpdateOneProc` : `ElabSafe file model`; `Elab.lostUpdateTwoProcs` : `OfElab file "two_procs" (¬ Safe ·)` | `paxos.spock` `one_acceptor`, `lost_update.spock` | 25, 3, violation | kernel | 10 s for `Proofs/Elab` |
| `Elab.tokenRingSix` : `ElabSafe`; `Elab.tokenRingSixStab` : `ElabStab Gen.tokenRing "six" "stab"`; `Elab.paxosThreeAcceptors` : `ElabSafe` | `token_ring.spock` `six`, `paxos.spock` `three_acceptors` | 46,656, 3,921 | `native_decide` | 27 s for `Proofs/ElabNative` |
| `Elab.paxosThreeBallots` (`Proofs/Big`) | `paxos.spock` `three_ballots` | 185,369 | `native_decide` | |

`Proofs/IR` and `Proofs/IRNative` also check `verifyIR M = verifyK M` (token ring 3x3, Paxos
one_acceptor, lost update with one and two transactions) and `verifyIR M = verifyN M` (Paxos
three_acceptors).

Negative tests in `Proofs/Kernel`: a token ring where node 0 may create a token at any time is safe
but its `◇□unique_token` is rejected; `◇□(c[0] = 0)` and `unique_token ~> ¬unique_token` are rejected.

`native_decide` trusts the Lean compiler and adds one axiom per theorem
(`<thm>._native.native_decide.ax_1_1`). `scripts/axioms.lean` fails on any other axiom.
`precompileModules = true` makes the compiled verdicts run natively, not interpreted.

`lake env lean --run scripts/counts.lean` checks that the hand translations and the elaborated
models produce `spock check`'s distinct and generated counts. Matching counts are weak evidence:
they missed 9 of 13 invariant mutants of the hand translations, and miss 71 of the 96 source
mutants the diff kills.

Plan: `docs/F0018-verified-pipeline-plan.md`.
