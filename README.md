# vrai

**Spock with effects, and a Lean meaning you can check its answers against.**

Vrai is a fork of [spock](https://github.com/leostera/spock). It adds two things:

1. **Effects.** A model talks to its environment (a network, a disk, a log) through a trait,
   and each model binds that trait to one implementation. Vrai checks that the model only
   reaches the environment through the trait, uses each value once, and commits before it
   can fail, so swapping the network does not change what the rest of the model means.
2. **A meaning in Lean.** The `.spock` language and the effects are given a semantics in
   Lean 4, and Lean computes verdicts for `.spock` files from that semantics and proves them.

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

The short version: Lean proves verdicts of its own checker, run on Lean's reading of a
`.spock` file. The `spock` binary you run is tested against that checker, not proved.

- **Proved in Lean** (no `sorry`, standard axioms; `scripts/axioms.lean` checks the cited
  theorems): a checker written in Lean is sound for safety, liveness under fairness,
  refinement and violations, once for all models. Its search, its own lowering to an IR, and
  its symmetry reduction are Lean code proved correct; they are not spock's Rust. Per model,
  CI proves the verdicts of a fixed list of models
  ([`formal/Pipeline` Theorems](formal/Pipeline/README.md#theorems)); most of them use
  `native_decide`, which also trusts Lean's compiler.
- **Trusted, not checked:** Lean's kernel (and compiler, under `native_decide`), the Typed TLA
  semantics, spock's parser and its syntax-tree export, and `elabModel`
  (`formal/Pipeline/Pipeline/Surface/Elab.lean`) as the definition of what a `.spock` file
  means. `elabModel` is checked only by the diffs below.
- **Tested, not proved: the `spock` binary.** Its parser, lowering, JIT, search, seen set,
  symmetry, liveness, cache and the SROA/COI/POR passes are not verified. CI compares spock's
  IR with `elabModel` state by state (at most 300 reachable and 200 sampled states per model,
  `ci/elabdiff.py`) and spock's walks with Lean's evaluator (`ci/walkdiff.py`). No CI job yet
  compares the verdict or state counts of `spock check` with Lean's: the counts in
  `formal/Pipeline/scripts/counts.lean` are typed in by hand.
- **Not covered:** models `elabModel` rejects, and anything about a real system beyond the runs
  you log for `spock trace`.

### Known disagreements

- `ci/vacuous/phantom.spock`, model `stuck`: weak fairness of an action outside `next`, so no
  behavior is fair and the refinement holds of nothing. The pipeline refuses it
  (`ci/refines_expected.txt`); `spock check` answers `ok`.
- A `Set<0..2>` with `5` added, then `len()`: `spock check` counts the out-of-range element
  and reports the invariant violated; `elabModel` reads the model as safe (`cardOf`,
  `Surface/Elab.lean`). Not in CI yet.

### Assumptions behind the effects theorems

`FxSafe.transfers` and `FxRefines.transfers` carry safety and refinement from a model to the
same model with a conforming handler. They do not carry liveness. A driver is accepted only
if each failed operation leaves the state related or ends the log (`verdict_skips`). The
effect checks spock runs (`spock_types/src/effects`) are a fast first pass; the checker the
theorems rely on is Lean's `disciplineB` ([discipline](docs/discipline.md)).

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
