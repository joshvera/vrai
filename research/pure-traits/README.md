# Pure traits for vrai: proof of need, and what to crib

Status: research note, Dec 11 2026, vrai main c6f4aca. The feature it argues for is now
implemented; see [docs/pure-traits.md](../../docs/pure-traits.md).

Question (Josh): is there a real model, other than raft-rs and redb, that needs a trait-like
feature for pure (non-effect) interfaces, and that should not be modelled with effects? If so,
which language's semantics should vrai copy?

Answer: yes. Garage's replicated bucket table is the case. It needs one interface (CRDT
`merge` plus its laws) with nine instances live in one model, composed by type, called from pure
functions and invariants. Effects can't express it, and today's unbounded generics express it
only with workarounds and no Lean mirror. Recommendation: Rust's surface and coherence, checked
the way C++20 concepts are (instantiate first, then check), with laws as trait members
discharged by `spock check` and `spock prove`. No refinement type system.

## 1. The model: Garage's bucket table

[Garage](https://garagehq.deuxfleurs.fr/) (Deuxfleurs; S3-compatible object store in Rust)
stores every metadata table as rows that are state-based CRDTs and replicates them by merging.
`garage_util::crdt` defines `trait Crdt { fn merge(&mut self, other: &Self); }` with the laws
(commutative, associative, idempotent) in its doc comment, and builds rows by composition:

| Type | Merge | Needs |
|---|---|---|
| `bool`, `u64`, `String` | max (`AutoCrdt`) | `Ord` |
| `Option<T>` | `None` when the two differ | `T: Eq` |
| `Lww<T>` | later `ts` wins; on a tie, `T`'s merge | `T: Crdt` |
| `LwwMap<K, V>`, `Map<K, V>` | per key | `V: Crdt` |
| `Deletable<T>` | `Deleted` absorbs | `T: Crdt` |
| `BucketParams` | field by field (`Lww<Option<WebsiteConfig>>`, `LwwMap<String, bool>`, `Map<..>`, ...) | each field `Crdt` |

`Lww::update` stamps `max(ts + 1, now_msec())`, so two replicas writing in the same millisecond
tie, and the tie falls through to the inner type's merge. The same shape appears in rust-crdts
(`Map<K, V: Val<A>>`, `trait CvRDT`), Akka Distributed Data (`ORMap[A, B <: ReplicatedData]`)
and Riak's `riak_dt` behaviour.

Modelled slice (this directory): two replicas, a row `Deletable<Params>` with an alias map
(`Map<Alias, Lww<Bool>>`), a quota (`Lww<Int>`) and a website (`Lww<Option<Doc>>`); writes at
any replica, a node clock that may not advance between writes, deletion, and pairwise gossip.
Checked: the three laws on every pair/triple of rows the replicas hold, and convergence once
only gossip happens (as in tlaplus/Examples CRDT.tla).

| File | What | Result |
|---|---|---|
| `garage_bucket_today.spock` | no generics: one struct and merge per instantiation | ok, 61,952 states, 1.27 s |
| `garage_bucket_templates.spock` | today's generics (Leo 0.15, unbounded, stamped per use) | ok, 61,952 states, 1.59 s |
| `garage_bucket_traits.sketch.spock` | the proposal; does not parse | — |
| `effect_attempt.spock` | `trait Crdt` as an effect | refused (3 ways) |

Seeded fault: make `Lww` keep `self` on a tie. Both runnable versions report `commutative`
violated in 3 states (`set_website(r1, Some(d1))`, `set_website(r2, Some(d2))` at the same
tick). In the template version one edit breaks every `Lww` instance at once, which is the point
of writing it once.

Times are search times, 3 runs each, identical. The template version is 25% slower on the same
states; the likely cause is the wrapper structs (`MaxInt { v }`, `LMap { m }`) that today's
generics force, in line with the nested-struct cost found for effect handlers. Not confirmed.

## 2. Why not an effect

Each way to write `merge` on today's `trait` is refused (`effect_attempt.spock`):

- `fn merge(&self, o: Self) -> Self`: "a read of Crdt gives a value, not a Crdt".
- `fn merge(self, o: Self) -> Self`: "merge is an operation of Crdt: `action merge(self, ..)`,
  or a read".
- `action merge(self, o: Self) -> Self`: "MaxInt::merge is an action: it takes a step". An
  effect operation is a step, so `Params::merge`, a law and an invariant can't call it.

These refusals are right, not gaps:

- **Many instances at once.** A model binds one impl per effect interface
  (`spock_types/src/lower/generics.rs`, impl selection, about lines 422-520). The row needs
  nine `Crdt` instances simultaneously, chosen by type, not by the model.
- **No state, commit points or nondeterminism.** `merge` is a total deterministic function of two
  values. The commit rule, handler substitution and `Reflects` have nothing to say about it.
- **Values, not handles.** Merge is binary on `Self`, and convergence compares rows with `==`.
  Effect handles are linear and opaque (`any Db`).

## 3. Honest limits of the evidence

- The 136 specs in `spock/specs` (TLA+ ports) contain no such model. TLA+ is untyped, so its
  operators are polymorphic and ports never meet the problem. The repeated helpers there are
  `fn min/max(a: Int, b: Int)` in about ten files: a prelude or modules problem, not traits.
- Ballot and ticket orders (Paxos, Bakery `before`) are one type per model; a built-in
  lexicographic order on tuples would serve them (today `(0, 2) > x` is refused).
- Quorum systems (Flexible Paxos) are a value parameter, not a type-indexed one.
- Today's template generics already express the Garage model. So the need is not expressive
  power. It is: a declared interface (`Lww<Int>` today fails inside `Lww`'s body, "`Int` has no
  method merge"), laws that every instance must meet, impls on built-in types, generic free
  functions (today a phantom `struct Laws<T>` plus `Laws::<T>::f` turbofish), and a Lean mirror.
- The Lean surface checker refuses all user generics today (`formal/Surface/Surface/Check/Expr.lean`:
  a user type with type arguments, `::<..>`, struct literal type arguments). That is a
  prerequisite for any of this, traits or not.

## 4. What to crib

vrai's constraints: (a) monomorphise, so the IR and engine are untouched; (b) mirror cheaply in
the Lean surface checker and keep "check accepts ⇒ elab well typed"; (c) no clash with the
effect `trait`/`effect` (soft rename; `trait` reserved for this); (d) resolve meaning by
expected type, not new keywords (docs/type-directed-syntax.md).

| Source | Dispatch | Resolution | Body checked | Laws | Fit |
|---|---|---|---|---|---|
| Rust traits (static) | monomorphised | one impl per (trait, type), no overlap | once, against bounds | none | surface and coherence: yes |
| C++20 concepts | monomorphised | overload + constraints | at each instantiation | none (semantic reqs informal) | checking order: yes, step 1 |
| Haskell / Lean classes | dictionaries / instance search | inference, backtracking, defaults, superclasses | once | Lean: `Prop` fields | laws-as-members: yes; search: no |
| OCaml modules, functors | explicit application | none (substitution) | once | via signatures | simplest semantics, but 9 explicit applications here; it is what effect binding already is |
| Swift protocols | static (`some`) or existential (`any`) | conformance tables | once | none | lesson only: keep `any` for effects, pure traits never values |
| Go interfaces | dynamic, structural | implicit | once | none | no: accidental conformance, binary methods need F-bounds |
| VeriFx (ECOOP 2023) | static | Scala-like traits | once | per-impl proof obligations to Z3 | the closest prior art: CRDT traits with laws |
| Flux (Rust) | static | Rust | once | per-signature refinements only | no relational laws (see §5) |
| LiquidHaskell typeclass refinements (OOPSLA 2020) | dictionaries | Haskell | once | laws as refined methods with proof bodies | laws: yes, machinery: no |

Recommendation, in two steps:

1. **Rust surface and coherence, concepts-style checking.** `trait T { fn ..; law .. }` with
   `fn` members only (an `action` member makes it an effect), `impl<T: Bound> Trait for Type`,
   impls on built-in types, bounds on generic `fn`s. One impl per (trait, head type) across the
   program, no overlap, no specialization, no `any Trait` for pure traits. Check order as today:
   instantiate, then check the instance; additionally check each impl's signatures against the
   trait and each instantiation against its bounds. The Lean mirror then monomorphises and reuses
   the existing checker, so the elab typing theorem is stated on instances and does not change.
   Resolution is first-order head matching (`match_type_args` already does this).
2. **Later, if errors demand it: check generic bodies once against bounds** (Rust/Haskell). Same
   IR, better errors, but the Lean checker and the typing theorem gain type variables. Only an
   error-quality improvement, so it waits for evidence.

Laws come with step 1, not later: they are what makes the Garage case more than code reuse.
`spock check` evaluates each law on the values the model reaches (as the invariants above do);
`spock prove` takes each law, per instance, as an obligation of the same shape as RFD0009's
`ensures` VCs. Josh wants SMT out of vrai eventually; the Garage laws are equalities over
records, maps on finite domains, `max` and `||`, which the planned in-house procedures (EPR,
linear arithmetic) cover, so laws don't tie the design to z3.

This tests the guess "Rust-style traits first, Flux-style method refinements later". The first
half holds for the surface; the checking semantics should start cheaper than Rust. The second
half is the wrong flavour of refinement for this case (§5).

## 5. Liquid / refinement types

- **Flux** attaches refinements to trait method signatures (`#[assoc]` predicates; an impl's
  signature must be a subtype of the trait's). That states pre/postconditions on one call. It
  cannot state `merge(a, b) == merge(b, a)`, which relates two calls.
- **LiquidHaskell** can, through refinement reflection: Liu et al. (OOPSLA 2020) put the CRDT
  laws on a typeclass as methods whose refined result type is the law and whose body is the
  proof, verified 34 instances of five classes and built two apps on VRDTs. A 2025 field study
  (Tweag, arXiv 2509.15005) still hit 18 tool bugs and found most type classes unsupported.
- **For vrai**, per-method pre/postconditions are RFD0009's `requires`/`ensures` (proposed, not
  built), lifted to trait members. They should stay obligations checked by the engine and by
  `spock prove`, not a refinement type system: subtyping and Horn-clause solving inside the Lean
  surface checker and the elab typing theorem would cost far more than obligations do, and
  models are closed programs, so the inference such a system offers is whole-model invariant
  inference, an [archived proposal](../../docs/research/unbounded-liveness/README.md).
- Inference state of the art (Josh: "no one has good liquid type inference yet?") is covered by
  the thread "Research solver-free refinement type inference"
  ([report](https://claude.ai/artifact/ETXAEcNHd81a4gAJd4gBAX)). It treats `requires`/`ensures`
  and trait-method refinements as annotated boundaries (impls checked as subtypes), with
  inference only inside bodies and for model-wide invariants, and keeps checking in-house, so
  method refinements and laws meant for `spock prove` should stay in linear arithmetic plus
  atom relations. In short: liquid inference is
  complete within its qualifier set but signatures at module boundaries still need annotations;
  XO (ICSE 2025) used an LLM with LiquidHaskell as oracle to annotate up to 94% of functions in
  three packages.

## Sources

- Garage: [`garage_util::crdt`](https://docs.rs/garage_util/1.0.0/garage_util/crdt/index.html),
  [`crdt.rs`](https://docs.rs/garage_util/1.0.0/src/garage_util/crdt/crdt.rs.html),
  [`lww.rs`](https://docs.rs/garage_util/1.0.0/src/garage_util/crdt/lww.rs.html),
  [`Deletable`](https://docs.rs/garage_table/1.0.0/garage_table/crdt/enum.Deletable.html),
  [`bucket_table.rs`](https://docs.rs/garage_model/0.8.1/src/garage_model/bucket_table.rs.html)
- rust-crdts: [`CvRDT`](https://docs.rs/crdts/latest/crdts/trait.CvRDT.html),
  [`map.rs`](https://docs.rs/crate/crdts/latest/source/src/map.rs)
- VeriFx: [arXiv 2207.02502](https://arxiv.org/abs/2207.02502) (ECOOP 2023)
- Flux traits: [tutorial ch. 8](https://flux-rs.github.io/flux/tutorial/08-traits.html)
- LiquidHaskell typeclass refinements: [Liu et al. 2020](https://www.cs.umd.edu/~mwh/papers/liu20typeclasses.html)
- LiquidHaskell study: [arXiv 2509.15005](https://arxiv.org/html/2509.15005)
- XO: [ICSE 2025](https://conf.researchr.org/details/icse-2025/icse-2025-research-track/115/Neurosymbolic-Modular-Refinement-Type-Inference)
