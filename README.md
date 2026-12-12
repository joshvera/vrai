# vrai

**Find the bug in your design. Check what the answer means.**

Write down how your system works in a language that reads like a little Rust.
spock explores the ways your model can run and shows how it breaks. Vrai is a
fork of [spock](https://github.com/leostera/spock) with stricter checks for
swappable environments like networks and disks, and a meaning in Lean for
checking selected answers.

[Install](#install) · [Your first model](#your-first-model) · [Effects](#change-the-network-without-rewriting-the-model) · [What Lean proves](#what-did-we-just-prove)

## Install

Vrai requires Rust 1.97 or newer. The install command selects the 1.97 toolchain.

```sh
git clone https://github.com/joshvera/vrai
cd vrai
cargo +1.97 install --locked --path spock/crates/spock
```

Model checking runs without Lean. Both versions install a binary called `spock`.
Keep your upstream installation with the [checkout-local build](#build).

## Your first model

Two workers each add one to a counter. Can it end up at one?

Each worker saves the counter, then writes back its saved value plus one. From
[`lost_update.spock`](spock/specs/lost_update.spock), abridged.

```rust
action read(self, p: Proc) -> State {
    require self.pc[p] == Read;
    Self { ..self, reg: self.reg.update(p, self.x), pc: self.pc.update(p, Write) }
}

action write(self, p: Proc) -> State {
    require self.pc[p] == Write;
    Self { ..self, x: self.reg[p] + 1, pc: self.pc.update(p, Done) }
}

fn no_lost_update(self) -> Bool {
    all p: Proc { self.pc[p] == Done } ==> self.x == self.pc.len()
}
```

`require` guards a step. The model uses `any` to let spock explore which worker
acts next and which action it takes. The invariant checks that once everyone
finishes, the counter equals the number of workers.

```sh
spock check spock/specs/lost_update.spock --model one_proc
spock check spock/specs/lost_update.spock --model two_procs
```

The first check passes in three states. The second fails on purpose.
Here's an excerpt from its output.

```text
error: invariant State::no_lost_update is violated
  2  State::read(a)
  3  State::read(b)
  4  State::write(a)
       x = 1
  5  State::write(b)
```

A reads 0, B reads 0, A writes 1, then B writes 1. Both finish, but one increment disappears.

[More examples](spock/examples/README.md)

## Change the network without rewriting the model

Does the same protocol work when messages arrive out of order? What if the
network loses one? Each token-ring model supplies a handler for the same
network trait. The bindings below are abridged.

```rust
trait Net {
    action new() -> Self;
    action send(self, to: Node, m: Msg) -> (Self, Sent);
    action recv(self) -> (Self, (Node, Msg));
}

model bag   { type Net = Bag; /* other settings omitted */ }
model fifo  { ..bag; type Net = Fifo; }
model lossy { ..bag; type Net = Lossy; }
```

```sh
spock check spock/examples/effects/token_ring.spock --model bag
spock check spock/examples/effects/token_ring.spock --model fifo
spock check spock/examples/effects/token_ring.spock --model lossy
```

The ring's actions reach the network only through the trait. Calls use the
latest network value. After an operation commits, the action must handle its
result and finish the step. If the lossy handler reports a lost send, the sender
keeps the token. All three pass the invariant that at most one node holds it.

[Complete ring](spock/examples/effects/token_ring.spock) · [Effects design](docs/F0014-effects-and-certificates.md#1-effects)

## What did we just prove?

spock found a way to lose an update. Could the checker itself be wrong? Lean
reads the exported source syntax tree and translates it into a typed model.
The [counter proofs](formal/Pipeline/Pipeline/Proofs/Elab.lean#L24-L30) establish
safety for one worker (`lostUpdateOneProc`) and an invariant violation for two
(`lostUpdateTwoProcs`). The [named invariant replay checker](formal/Pipeline/Pipeline/Witness.lean)
can check a supplied lost-update counterexample. Running `spock check` gives
the Rust verdict. Checking a Lean proof is a separate step: a passing
`spock check` alone establishes no agreement with Lean.

## What is proved, and what is not

Vrai aims to make spock's answers checkable against a defined meaning of the language.

| Question | What Vrai establishes |
|---|---|
| What does Lean prove? | Selected safety and violation results, liveness under fairness, and refinement under its stated hypotheses. Lean proves the soundness of its checker and symmetry reduction. See [Pipeline](formal/Pipeline/README.md). |
| Does Lean understand every property? | Proofs cover the features the translator accepts. A translated model can pass safety with temporal requests still open. See the [translation inventory](research/translation-gaps/README.md). |
| Does Rust check the same thing? | CI compares selected Rust and Lean results, including sampled IR evaluations. For each accepted lowering pair, safety of the exported IR in Lean's IR semantics implies typed-model safety. See [lowering validation](docs/F0020-lowering-validation.md#proved-check). |
| Can I replace a handler? | A safe effect model keeps its invariants under conforming handlers. A swap can change reachable behaviors and verdicts. Liveness transfer needs additional hypotheses. See [effect theorems](formal/Pipeline/README.md#theorems). |
| What does this tell me about my application? | Trace checking covers the observations you supply under the relevant assumptions. See [in-process driving](docs/F0022-in-process-driving.md). |

The trust base includes Lean's kernel, the Typed TLA semantics, the Rust parser
and source-graph export, the decoder, and the typed translator that defines the
source meaning. Acceptance requires checking, well-typed translation and
applicable handle discipline. Verdicts using `native_decide` also trust Lean's
compiler. Rust execution, its compiler, optimizations and cache remain unverified.

An [aggregate temporal result](formal/Pipeline/Pipeline/Surface/Verify.lean#L514-L522)
requires safety, machine closure, supported fairness, no state or step
constraints, and every requested temporal property translated and proved.

[Claim statements](docs/review/headline-claims.md) · [Human review status](REVIEW.md) ·
[Open translation proof obligations](docs/F0019-surface-semantics.md#translation-proof-commitments)

## Build

From the repository root, build and run the binary in this checkout.

```sh
(cd spock && cargo +1.97 build --release --locked -p spock-cli)
./spock/target/release/spock check spock/specs/lost_update.spock --model one_proc
```

### Lean contributors

Each Lean package pins its version in `lean-toolchain`. See the
[Pipeline guide](formal/Pipeline/README.md) and [contributor instructions](AGENTS.md#verify-and-hand-off)
for the full proof build and CI checks.

## Go deeper

- Write another spec with the [examples](spock/examples/README.md) and [language guide](spock/docs/rfds/RFD0001-spock-language.md).
- Check a real run with [trace validation](spock/docs/rfds/RFD0008-trace-validation.md) and [in-process driving](docs/F0022-in-process-driving.md).
- Model a network or disk with [effects](docs/F0014-effects-and-certificates.md#1-effects).
- Understand the language through [surface semantics](docs/F0019-surface-semantics.md) and [Typed TLA](formal/TypedTLA/README.md).
- Read the proofs and their design in [Pipeline](formal/Pipeline/README.md), [lowering validation](docs/F0020-lowering-validation.md) and the [verification plan](docs/F0018-verified-pipeline-plan.md).
- Contribute with the [working guide](AGENTS.md) and [review guide](docs/review/review-guide.md).

See [spock's README](spock/README.md) for the features Vrai inherits from upstream.
`spock/` is the fork's copy of spock, merged with upstream 0.15. The Lean side
lives in [`formal/`](formal/) and the design notes in [`docs/`](docs/).

## License

[Vrai](LICENSE) and [Spock](spock/LICENSE) are both MIT licensed.
