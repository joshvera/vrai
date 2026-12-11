# Relational (2-safety) checks and liquid types: is there a case?

Status: research note, Dec 11 2026, vrai main 629495b. Nothing here is implemented; the model
runs on today's spock (`spock/`, built from main) with no engine change.

Two questions (Josh, after the pure-traits thread):

1. Is there a real model that needs execution-level relational properties (comparing two runs),
   and what does checking it cost in states, with lockstep product construction versus naive
   self-composition?
2. Would Flux-style liquid types add much ergonomics on top of pure traits with laws and RFD0009
   `where`/`requires`/`ensures`?

Short answers:

1. Yes: noninterference of an S3-style bucket namespace with per-key aliases (Garage). It is a
   2-safety property, no invariant or refinement of one run states it, and a lockstep product
   checks it at 1x to 8x the states of one copy, while naive self-composition costs 2,900x to
   49,000x and runs out of memory at three names. The engine needs nothing new; the language
   needs a desugaring that builds the lockstep product.
2. Mostly no. Two thirds of the corpus's leftover `type_ok` invariants go away with `Nat` and
   RFD0009 `where` on type aliases, with no solver and no subtyping. The other third are
   dependent facts between fields, which are invariants however they are spelled; the help there
   is inference (`prove --infer`), not a type system.

## 1. A model that needs two runs: bucket namespace noninterference

### The system

S3 bucket names are one global namespace. `CreateBucket` on a name someone else holds answers
`BucketAlreadyExists`, and `HeadBucket` answers 403 where the bucket exists but the caller has
no access and 404 where it does not exist. So every account can learn which names other
accounts hold. Garage (the Rust S3 store from the pure-traits note) adds per-key local aliases:
a name that only one access key resolves, next to the global aliases every key sees.

The security question a multi-tenant operator asks: does anything another tenant does change
what my tenant observes? Formally (Goguen-Meseguer noninterference): for any two runs that make
the same requests from key A, A gets the same answers, whatever other keys (V) do.

`bucket_ni.spock` models one store, A's requests (`Create`, `Head`, `List`, answered
deterministically) and V's steps (claim a global name, add or drop a local alias). Constants
pick the case: V may or may not use global names (`HIGH_GLOBAL`), and a seeded fault (`BUG`)
makes adding a local alias also claim the free global name. Caveat: the resolution order (local
alias, then global) follows Garage's documented alias model and S3's documented answers; I could
not read Garage's handler source from this session (docs.rs and Garage's forge are blocked), so
the model is not checked against Garage's code line by line.

### Why one run cannot state it

Noninterference is not a property of single behaviours (McLean 1994; Clarkson and Schneider's
hyperproperties, 2010): every single run of the leaky store looks fine, and the leak is the
difference between two runs. The usual workarounds each restate the pair:

- An invariant over one run needs the answer A *would have got* without V, which is the second
  run carried as a ghost.
- Unwinding conditions are relations between pairs of states, which is the product again.
- Refinement (which spock checks) compares a model with a spec. NI would need the spec "A's view
  as a function of A's inputs alone", which is the purged system, so the product again.

So spock can check it today only if the user writes the product by hand, as this file does.

### Three products, same verdicts

| Variant | Construction | Invariant |
|---|---|---|
| naive | two copies step independently; each logs A's requests and answers (bounded by `K`) | if the first k requests agree, the first k answers agree |
| lockstep | A's request steps both copies with the same argument; V steps either copy alone (Barthe, D'Argenio and Rezk's product programs; Sousa and Dillig's Cartesian Hoare Logic aligns the same way) | `l.obs == r.obs` |
| purge | lockstep, but the right copy never takes V steps; exact for deterministic systems | `l.obs == r.obs` |

Results (`run.txt`; distinct states, search time, 4 cores, 15 GB box; "one copy" is the plain
system with the same bound `K` on A's requests):

| case | names | K | one copy | naive | lockstep | purge |
|---|---|---|---|---|---|---|
| local | 2 | 3 | 136 (0.02 s) | 389,376 (0.66 s) | 544 (0.04 s) | 136 (0.03 s) |
| local | 2 | 4 | 200 (0.02 s) | 9,759,376 (14.72 s) | 800 (0.04 s) | 200 (0.02 s) |
| local | 3 | 3 | 472 (0.02 s) | 10,240,000 (9.88 s) | 3,776 (0.07 s) | 472 (0.03 s) |
| local | 3 | 4 | 760 (0.03 s) | out of memory after 28,663,902 (39 s) | 6,080 (0.07 s) | 760 (0.03 s) |
| global | 2..3 | 3..4 | 468..3,960 | violated, 366..755 | violated, 55..93 | violated, 37..60 |
| bug | 2..3 | 3..4 | — | violated, 267..527 | violated, 39..63 | violated, 29..45 |

- **Verdicts agree** across all three: global names leak (V claims `n1`; A's `Create(n1)` gets
  `AlreadyExists` in one run and `Created` in the other, 3 states), local aliases do not, and the
  seeded fault leaks. That is S3's documented behaviour and the reason per-tenant namespaces exist.
- **Naive is far worse than |R|².** One copy has 200 states; naive has 9.8 million, about 240x
  more than 200². The interleaving lets the two copies drift apart by up to K requests, and the
  logs needed to compare them at the right points make every drift a new state.
- **Lockstep costs |R| times the high-only state of the second copy**, not |R|². Here that is
  V's local aliases, so 2^names: exactly 4x at two names and 8x at three. No logs are needed,
  because the alignment makes "same requests so far" true by construction.
- **Purge costs exactly one copy** when NI holds (136 = 136, 760 = 760): the right copy is a
  function of the left copy's low part. Purge is exact only for deterministic systems; for
  nondeterministic ones it needs the next point.

### Where lockstep is not enough

- **Nondeterminism.** For a nondeterministic system, "for all pairs of runs" (2-safety) is too
  strong: two runs of Garage's gossip differ in timing whatever V does. The right property is
  forall-exists (for every run with V, some run without V looks the same to A), which is not
  2-safety. Lockstep with *shared* nondeterministic choices (both copies take the same gossip
  step) is a sound witness strategy for the exists side, but incomplete: if it fails, a
  different alignment might succeed (Beutner and Finkbeiner's game-based checking of
  forall-exists HyperLTL; prophecies for the general case). A first version should say so in
  its verdict rather than report a violation.
- **Alignment must be given.** The product is cheap only because A's requests are marked as the
  steps to align. A desugaring needs that mark (`low` actions, or an `observe` function plus
  inputs), and checking the product with misaligned marks is still sound for 2-safety, only
  slower.
- **Symmetry between the copies** (swap l and r) would halve lockstep again. Spock's symmetry is
  over atom types, so it does not apply to a struct of two copies without a new reduction.

### Other candidates considered

| Candidate | Needs two runs? | Verdict |
|---|---|---|
| Garage CRDT convergence | no: the model already holds both replicas, so it is an invariant of one run | covered today |
| "Optimised step agrees with reference step" | no: refinement of the reference (both directions for equivalence) | covered by refinement |
| Value-level laws (`merge` commutative) | relational over values, not executions | pure-traits thread, |T|² enumeration |
| Determinism of a concurrent implementation without a reference (e.g. TigerBeetle-style LSM compaction must give byte-identical blocks on every replica whatever the IO completion order) | yes, forall-forall over schedules | real, but each instance usually has a reference spec, which makes it refinement |
| Noninterference / tenant isolation (this note) | yes | the clean case |

So the convincing need is information flow between tenants or keys, not determinism. Storage
and queue systems with per-tenant namespaces (S3, Garage, Kafka ACLs on topic names, Kubernetes
namespaces with cluster-scoped names) all have this shape.

### What to build, if anything

A desugaring, no engine change: `relational` models that name an observation function and the
low actions, and generate the lockstep product (or purge, when the model is deterministic,
which spock can tell from the IR). Report a violation as two aligned traces. Lean mirrors it
with one product definition over `EModel` plus the theorem "product invariant holds iff NI on
aligned runs" for the deterministic case. Execution-level forall-exists stays out until a model
needs it. Engine performance is unaffected: the product is an ordinary model, and lockstep keeps
it within a small factor of one copy on this case.

## 2. Liquid types on top of pure traits, `Nat` and RFD0009

### What liquid types would add

Flux puts refinements on Rust types (`i32{v: 0 <= v && v < n}`, `RVec<T>[n]`) and checks them
statically by subtyping, with an SMT solver discharging the implications and liquid inference
filling in loop invariants from qualifiers. Spock already has the runtime half: ranges
(`0..=N`), `Nat` (RFD0018, which `spock prove` uses as a free fact), and RFD0009 proposes
`where` on types and fields plus `requires`/`ensures` on functions, checked on every reachable
state and as `prove` obligations. So the question is what the static, subtyping half adds.

### Evidence: the leftover `type_ok` invariants

46 of the 137 specs in `spock/specs` still carry a `type_ok`-style invariant even though spock
is typed. These are exactly what refinements on fields would replace. Hand classification:

| Kind | Specs | What removes it |
|---|---|---|
| only `x >= 0` on counters | 12 (die_harder, ewd998, crdt, pcr_*, span_tree, replicated_log, ...) | `Nat`, already on main |
| membership in a constant range or set (`in BALLOTS`, `<= POS`) | 5 (fast_paxos, simplified_paxos, checkpoint_coordination, voucher_transaction, sliding_puzzles) | a range or enum field type (porting artefacts) |
| shape: not `None`, non-empty, fixed length, full key set | 14 (german_data, slush, elevator, queens, huang, quicksort, multi_paxos, ...) | RFD0009 `where` on an alias (`type NonEmpty = Set<Node> where ...`), or a better datatype |
| dependent on other fields or lengths (`n_rcvd[i] <= n_snt + n_byz`, `low <= seq.len() + 1`, `rcvd <= nbrs.len()`) | 15 (aba_asyn_byz, nbacg_guer01, binary_search, echo, yo_yo, sailfish, ...) | these are state invariants; a refinement only moves them |

So 31 of 46 need nothing that mentions another value: `Nat` and `where` on aliases cover them
with no solver and no subtyping.

### Before and after

The one place types already save work in `prove` is in the corpus:

```rust
// examples/stock_ledger.spock (before)
struct State { free: Int, held: Int }
fn nonnegative(self) -> Bool { self.free >= 0 && self.held >= 0 }
inductive = [State::conservation, State::nonnegative];

// examples/natural_stock.spock (after: "Nat supplies that fact")
struct State { free: Nat, held: Nat }
inductive = [State::conservation];
```

RFD0009 `where` generalises this with the same mechanism, no new judgment:

```rust
type Ballot = Nat;
type Quorum = Set<Acceptor> where self.len() * 2 > ACCEPTORS.len();
struct Lww<T> { ts: Nat, v: T }          // Garage: replaces Lww's own ts >= 0 conjunct
```

What full liquid types would add is the dependent row, e.g. for `aba_asyn_byz`:

```rust
// today: a type_ok conjunct
self.n_rcvd_e[i] in 0..=self.n_snt_e + self.n_byz
// liquid: a field type that mentions other fields
n_rcvd_e: Map<Proc, Nat where v <= self.n_snt_e + self.n_byz>,
```

The second is the same fact in a different place. For `spock check` it changes nothing: the
engine evaluates it on every state either way. For `spock prove` it is the same inductive
conjunct either way. The saving a liquid system really offers here is that it would *infer* the
bound from the guard `require self.n_rcvd_e[i] < self.n_snt_e + byz` (qualifier `v <= x + y`
mined from guards) and from the RFD0009 contracts. That is Houdini over mined qualifiers, which
is stage 1 of the solver-free inference plan (report linked below), and needs no type system.

And the Garage laws cannot be liquid types at all: `merge(a, b) == merge(b, a)` relates two
calls. Flux states one call's pre/postconditions; relational refinement types (Barthe et al.,
POPL 2015) or LiquidHaskell's reflection can state it, but that is laws-as-members again, which
the pure-traits design already has.

### Verdict

- **Do:** `Nat` everywhere it fits; RFD0009 `where` on type aliases and fields, allowed inside
  containers (`Map<Proc, Count>`), checked by the engine at runtime and fed to `prove` as free
  conjuncts the way `Nat` is now. That gets most of the ergonomics and needs no solver.
- **Skip:** a static refinement type checker with subtyping. Models are closed programs whose
  every state the engine enumerates, so static subtyping buys no verdicts in `check`, and in
  `prove` it reduces to obligations we already generate. It would need SMT inside the type
  checker (against the no-deps goal), and the Lean surface checker and the "check accepts ⇒
  elab well typed" theorem would gain dependent types.
- **Where liquid types would pay:** on the Rust implementation side (drivers, code under test),
  where Flux runs on code spock never enumerates. That is a separate question from vrai's
  surface.

## Files

- `bucket_ni.spock`: the system, the three products, 44 models (`variant_case_names_bound`).
- `run.txt`: raw results, one line per model (`--ignore-expect --no-cache`, 120 to 180 s cap,
  6 to 9 GB memory cap).
- `table.md`: the full results table.

Reproduce: `spock check research/relational/bucket_ni.spock --model lock_local_n3_k4 --ignore-expect`.

## Sources

- Barthe, D'Argenio, Rezk, "Secure information flow by self-composition" (CSFW 2004); Barthe,
  Crespo, Kunz, "Relational verification using product programs" (FM 2011).
- Sousa, Dillig, "Cartesian Hoare Logic for verifying k-safety properties" (PLDI 2016).
- Clarkson, Schneider, "Hyperproperties" (JCS 2010); Goguen, Meseguer, "Security policies and
  security models" (1982).
- Beutner, Finkbeiner, "Software verification of hyperproperties beyond k-safety" (CAV 2022).
- Barthe et al., "Higher-order approximate relational refinement types" (POPL 2015).
- Flux: https://flux-rs.github.io/flux/ ; AWS S3 HeadBucket and CreateBucket API reference;
  Garage documentation on global and local bucket aliases.
- Pure traits note: branch `claude/project-thread-nla1re`, `research/pure-traits/README.md`.
- Solver-free inference report: https://claude.ai/artifact/ETXAEcNHd81a4gAJd4gBAX
