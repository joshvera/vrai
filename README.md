# vrai

**Spock with effects, and a Lean meaning you can check its answers against.**

Vrai is a fork of [spock](https://github.com/leostera/spock). It adds two things:

1. **Effects.** A model talks to its environment (a network, a disk, a log) through a trait,
   and each model binds that trait to one implementation. Vrai checks that the model only
   reaches the environment through the trait, uses each value once, and commits before it
   can fail, so swapping the network does not change what the rest of the model means.
2. **A meaning in Lean.** The `.spock` language and the effects are given a semantics in
   Lean 4. Lean can prove specific verdicts about the resulting models.

The goal: you can rely on spock's answers up to the documented semantics of the language
it reads and the language it checks. [What is proved](#what-is-proved-and-what-is-not)
says how far that goal is met today.

## Effects

One token ring, checked over three networks. The ring only sees the trait `Net` (abridged):

```rust
trait Net {
    action new() -> Self;
    action send(self, to: Node, m: Msg) -> (Self, Sent);
    action recv(self) -> (Self, (Node, Msg));
}

struct State { has: Map<Node, Bool>, net: any Net }

model bag {
    type Net = Bag;
    const N = 3;
    init = State::init;
    next = State::next;
    invariants = [State::at_most_one];
}

model fifo  { ..bag; type Net = Fifo; }
model lossy { ..bag; type Net = Lossy; }
```

```console
$ spock check spock/examples/effects/token_ring.spock
```

The trait syntax is upstream spock 0.15's. Vrai adds stricter checks on top (opacity,
linearity, a commit rule), per-key instances (`Map<Node, any Log>`), and `field.op` lines
in `spock trace` logs. The full example is
[`token_ring.spock`](spock/examples/effects/token_ring.spock); the design is
[F0014](docs/F0014-effects-and-certificates.md).

## What is proved, and what is not

- **Proved in Lean** for selected models and claims in [Pipeline](formal/Pipeline/README.md).
  These include safety, violations, liveness under fairness and refinement. A safety
  verdict can leave temporal claims open. Aggregate temporal success requires safety,
  machine closure, modelled fairness, no state or step constraints and every requested
  property translated and proved for the reported model. Lean proves the soundness
  of the checker and symmetry reduction once for all models. For exported IR accepted by
  [the lowering check](docs/F0020-lowering-validation.md), Lean proves that safety in the IR
  semantics implies safety of the typed model. The theorem applies to every accepted pair. A verdict about a
  `.spock` file uses `native_decide`, which also trusts Lean's compiler: the front end's
  checker keeps hash maps the kernel does not reduce.
- **Trusted:** Lean's kernel, the Typed TLA semantics, spock's parser and syntax-tree
  export, and the typed translator (`formal/Surface`'s `check` and `Pipeline/Surface/Tr`) as
  the definition of what a `.spock` file means. Each model it gives is well typed by
  construction. Acceptance requires checking, typed translation and handle discipline.
- **Tested:** CI compares selected Rust and Lean results, including sampled IR evaluations.
  A passing `spock check` alone establishes no agreement with Lean. The Rust binary,
  compiler and cache remain unverified.
- **Not covered:** language features the translator does not accept yet, and anything about the
  real system beyond the runs you log for `spock trace`.

## Build

```sh
cd spock && cargo build --release --bin spock
./target/release/spock check examples/effects/token_ring.spock

cd formal/Pipeline && lake build
```

The Lean packages each pin their toolchain in `lean-toolchain`.

## Layout

- [`spock/`](spock/README.md): spock's source. A copy of the fork's trunk, merged with upstream
  0.15, so the Rust and the proofs change in one commit. Never pushed back to either.
- [`formal/`](formal/): the Lean side. `TypedTLA` (the core semantics), `Surface` (the `.spock`
  language), `Composed` (effects and handler substitution), `Pipeline` (verified verdicts),
  `SpockIR` (spock's IR), `Discipline` (the effect rules), `Cert` (TLC refinements).
- [`docs/`](docs/): design notes, F0013 to F0019. Start with
  [F0018](docs/F0018-verified-pipeline-plan.md) for what is proved and
  [F0014](docs/F0014-effects-and-certificates.md) for effects.
- [`ci/`](ci/), [`tlc/`](tlc/), [`tools/`](tools/): the diffs against spock's IR, the TLC
  differential, and the exporters.

## License

spock is MIT, in [`spock/LICENSE`](spock/LICENSE).
