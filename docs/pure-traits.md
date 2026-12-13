# Pure traits

Status: implemented in the Rust front end (`spock_types::pure`, `lower/pure_impls.rs`) and
in the Lean surface checker (`formal/Surface/Surface/Pure.lean`, see [Lean](#lean)).

## Purpose

An effect trait (`action`s, `&self` reads, `any Net`) describes a component with state that
the model steps. Some abstractions have no state and no steps: an algebra over values. The
motivating case is Garage's bucket table (Garage is an S3-compatible store in Rust;
`garage_util::crdt`): every field of a bucket row is a state-based CRDT, `Lww<T>` breaks a
timestamp tie by merging its inner `T`, and a `Map<K, V: Crdt>` merges per key. One `merge`
is used at nine types in one model. Without traits the model needs one hand-written
`merge` per type; as an effect it is refused (a merge is not a step, and an action can't be
called from a `fn` or an invariant). The evidence and the language survey are in
[`research/pure-traits/README.md`](../research/pure-traits/README.md).

A pure trait is that algebra: `fn`s and laws, used as bounds on generic impls, never as a
value type.

## Syntax

```spock
trait Crdt {
    fn merge(self, o: Self) -> Self;
    law commutative(a: Self, b: Self) { a.merge(b) == b.merge(a) }
    law associative(a: Self, b: Self, c: Self) { a.merge(b).merge(c) == a.merge(b.merge(c)) }
    law idempotent(a: Self) { a.merge(a) == a }
}

impl Crdt for Bool { fn merge(self, o: Bool) -> Bool { self || o } }

struct Lww<T> { ts: Ts, v: T }

impl<T: Crdt> Crdt for Lww<T> {
    fn merge(self, o: Lww<T>) -> Lww<T> {
        if o.ts > self.ts {
            o
        } else {
            if o.ts < self.ts { self } else { Lww { ts: self.ts, v: self.v.merge(o.v) } }
        }
    }
}
```

- `law` is contextual (a keyword only at the start of a trait member). A law is a Boolean
  block over its parameters; its first parameter must have type `Self`.
- Bounds are written on impl type parameters, `impl<K, V: Crdt + Eq> ..`, and may only
  name pure traits.
- A trait is pure when it is written `trait` and has a law, or has no type parameters and
  every member is a `fn` taking `self` by value or no `self`. A trait with laws and an
  `action` or a `&self` read is an error. A declaration written `effect` is never pure
  (F0014 rev 2.19); `trait` for an effect is Leo's spelling, which `spock lint` reports
  (`trait-effect`) and `spock fmt --effects` rewrites.

## Semantics

The design follows Rust's surface and coherence, and C++20 concepts' checking: instantiate,
then check the instance.

- **Coherence.** At most one impl of a trait per type name: no overlap, no specialization.
  Each impl must give exactly the trait's `fn`s, with the trait's signatures where `Self`
  reads as the impl's type.
- **Impls on built-in types.** An impl target may be `Bool`, `Int`, `Nat`, `Option<T>`,
  `Set<T>`, `Seq<T>`, `Map<K, V>` or an alias of one (`type Quota = 0..=1;`).
- **Monomorphisation.** Generic impls are stamped out per instance, as Leo's generics
  already are. A bound is checked when an instance is stamped out: if the instance misses
  it, the impl does not apply, and a call says why:
  `Lww<Int> has no method merge: the impl for Lww<T> needs T: Crdt, and Int has no impl of Crdt`.
- **No values of the trait.** `any Crdt` and a model binding `type Crdt = ..` are errors.

Pure traits are read away before lowering and the effect checks
(`pure::desugar`): each impl becomes an inherent impl that keeps its bounds, and each law
becomes a method `__law_<name>`. Models that use no pure trait are untouched; the IR of
all 475 models in the corpus is byte-identical to `main`'s.

## Checking laws

For every model `M`, `spock check` also checks a generated model `M_laws`. It enumerates
the law inputs, one case per (law, instance): its initial states are every tuple of
values of the law's parameters, it takes no step, and each case is an invariant. Laws thus
never touch `M`'s state space or search; `M`'s verdict and counts are those of the same
model without laws.

Instances are the types written in the file's non-generic items that implement a trait
with laws and meet the impl's bounds. A (law, instance) is enumerated when the type is
finite and the input count is at most 1,000,000. Otherwise `M_laws` reports a
`law-unchecked` warning with the count:

```
warning: law associative isn't checked for Params in model mc_laws: 54010152 inputs, more than 1000000
```

A failing law reports the case as an invariant, with the trace's single state holding the
inputs, e.g. `invariant Laws::Crdt_commutative_Map_Alias_Lww_Bool is violated`.

On the Garage fixture (`spock/crates/spock/tests/fixtures/pure_traits/garage.spock`, two
replicas): `mc` explores 61,952 states, as the hand-written version does; `mc_laws`
checks 433,483 law inputs in 0.75 s and warns for four (law, instance) pairs that exceed
the limit (associativity of whole rows). Changing the `Lww` tie to keep the local value
fails `mc_laws` on commutativity.

## Limits

- Traits with type parameters can't be pure.
- Pure traits and their impls are read in the entry file only.
- Instances come from types written in the file; an alias names an instance only by its
  alias name.
- Laws over infinite types (`Int`, unbounded `Seq`) are not checked; a law over a large
  finite type is checked only up to the input limit. A proof route (`spock prove`) for
  laws is future work.
- Bodies are checked per instance, not once against the bounds (concepts, not Rust's
  trait-checked generics).

## Lean

`ast_dump` emits the parser's tree, laws and bounds included. The Lean surface checker runs
its own port of the desugar (`Surface/Pure.lean`) before the effect rewrite, with the same
errors, the same law methods, and the same generated `Laws` items and `M_laws` models,
span for span. CI compares Lean's rewritten tree with Rust's (`ast_dump --rewritten`,
`surface rewrite`) on the corpus, the check cases (`tools/surface/cases/case*_p_*`), and
single-edit mutants of those cases. `check` then handles the desugared items as it handles
any user generics and impls on built-in types. Bounds are not checked in Lean: an impl
applies to every instance, so `check` accepts a superset of what `lower.rs` accepts, as
for the other checks it leaves out. Rust's warning for a (law, instance) left out of a laws
model is not mirrored; it changes neither acceptance nor meaning.
