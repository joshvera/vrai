# vrai

**Find the bug in your design. Check what the answer means.**

Write down how your system works in a language that reads like a little Rust.
spock explores the ways your model can run and shows how it breaks. Vrai is a
fork of [spock](https://github.com/leostera/spock) that adds effects: the
network or disk becomes a handler you can swap per model, and the checker makes
each action handle every result a handler can return. It also gives the language a meaning in Lean
for checking selected answers.

Vrai is built for an agent loop: write a model, drive the real code from it,
check the run against the model, fix, and replay the same seed.

[Install](#install) · [Your first model](#your-first-model) · [Effects](#effects) · [Agent loop](#use-it-with-an-agent) · [What Lean proves](#what-did-we-just-prove)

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

Each worker saves the counter, then writes back its saved value plus one. This is
all of [`lost_update.spock`](spock/specs/lost_update.spock):

<!-- readme: source=spock/specs/lost_update.spock -->
```rust
// Two processes each add one to a shared counter, by reading it into a register and then
// writing the register plus one. Their steps interleave, so one update can be lost.

type Proc;

type Pc = | Read | Write | Done

struct State {
    x: Int,
    pc: Map<Proc, Pc>,
    reg: Map<Proc, Int>,
}

impl State {
    action init() -> State {
        State {
            x: 0,
            pc: { p -> Read for p: Proc },
            reg: { p -> 0 for p: Proc },
        }
    }

    action read(self, p: Proc) -> State {
        require self.pc[p] == Read;
        Self { ..self, reg: self.reg.update(p, self.x), pc: self.pc.update(p, Write) }
    }

    action write(self, p: Proc) -> State {
        require self.pc[p] == Write;
        Self { ..self, x: self.reg[p] + 1, pc: self.pc.update(p, Done) }
    }

    action next(self) -> State {
        any p: Proc {
            any { self.read(p), self.write(p) }
        }
    }

    fn no_lost_update(self) -> Bool {
        all p: Proc { self.pc[p] == Done } ==> self.x == self.pc.len()
    }

    fn terminated(self) -> Bool {
        all p: Proc { self.pc[p] == Done }
    }
}

// The lost update: the invariant fails after both processes read 0.
model two_procs {
    type Proc = {a, b};
    init = State::init;
    next = State::next;
    invariants = [State::no_lost_update];
    deadlock = false;
}

// Only one process, so nothing is lost: 3 states.
model one_proc {
    type Proc = {a};
    init = State::init;
    next = State::next;
    invariants = [State::no_lost_update];
    deadlock = false;
}
```

`require` guards a step. `any` lets spock explore which worker acts next and
which action it takes. The invariant checks that once everyone finishes, the
counter equals the number of workers. A `model` picks the workers and the checks.

```sh
spock check spock/specs/lost_update.spock --model one_proc
spock check spock/specs/lost_update.spock --model two_procs
```

The first check passes in three states. The second fails on purpose:

<!-- readme: output=check spock/specs/lost_update.spock --model two_procs -->
```text
error: invariant State::no_lost_update is violated
  --> spock/specs/lost_update.spock:39:8
   |
39 |     fn no_lost_update(self) -> Bool {
   |        ^^^^^^^^^^^^^^
a shortest behavior to a state that violates it, 5 states:
  1  State::init
       x = 0
       pc = {a -> Read, b -> Read}
       reg = {a -> 0, b -> 0}
  2  State::read(a)
       pc[a] = Write
  3  State::read(b)
       pc[b] = Write
  4  State::write(a)
       x = 1
       pc[a] = Done
  5  State::write(b)
       pc[b] = Done
```

A reads 0, B reads 0, A writes 1, then B writes 1. Both finish, but one increment disappears.

[More examples](spock/examples/README.md)

## Effects

Effects are Vrai's main addition to spock. A model talks to its environment, such
as a network or a disk, only through an effect, and each `model` picks the handler
that implements it. A field of type `any Net` holds the chosen handler.

### Opt into action discipline

Declare `effect Net` to have `spock check` track handler identity and mark
operations in the exported IR. For example, if two fields hold the same kind
of handler, an action must put each updated handler back in its own field.
A plain `trait Net` keeps spock's opacity, move and commit rules.

Ordinary formatting preserves the declaration. To convert non-pure traits,
use `spock fmt --effects`. Review the diff and recheck each model because
conversion can change acceptance and operation traces. Pure traits stay
unchanged. The [Lean action checker](docs/discipline.md) runs separately on
exported IR.

### Swap the network

Does the same token ring work when messages arrive out of order? What if the
network loses one? The effect and models below are copied from
[`token_ring.spock`](spock/examples/effects/token_ring.spock).

<!-- readme: source=spock/examples/effects/token_ring.spock -->
```rust
effect Net {
    action new() -> Self;
    action send(self, to: Node, m: Msg) -> (Self, Sent);
    action recv(self) -> (Self, (Node, Msg));
}
```

<!-- readme: source=spock/examples/effects/token_ring.spock -->
```rust
model bag {
    type Net = Bag;
    const N = 3;
    init = State::init;
    next = State::next;
    invariants = [State::at_most_one];
}

model fifo {
    ..bag;
    type Net = Fifo;
}

model lossy {
    ..bag;
    type Net = Lossy;
}
```

```sh
spock check spock/examples/effects/token_ring.spock --model bag
spock check spock/examples/effects/token_ring.spock --model fifo
spock check spock/examples/effects/token_ring.spock --model lossy
```

All three pass the invariant that at most one node holds the token. If the lossy
handler reports a lost send, the sender keeps the token.

### Handle every result

Once an action has run an operation, that operation has happened: the action
must finish the step and handle every result the handler can return. It cannot
back out with `require`. This is all of
[`c_require_let.spock`](spock/crates/spock_types/tests/effect_cases/c_require_let.spock),
which tries to ignore a lost send:

<!-- readme: source=spock/crates/spock_types/tests/effect_cases/c_require_let.spock -->
```rust
// `require let` after an operation
type Node = 0..3;
type Sent = | Delivered | Lost;

effect Net {
    action new() -> Self;
    action send(self, to: Node) -> (Self, Sent);
}
struct Bag { flight: Set<Node> }
impl Net for Bag {
    action new() -> Bag { Bag { flight: {} } }
    action send(self, to: Node) -> (Bag, Sent) { (Bag { flight: self.flight | {to} }, Sent::Delivered) }
}
struct State { n: Int, net: any Net }
impl State {
    action init() -> State { let net = Net::new(); State { n: 0, net } }
    action other(self) -> State { let (h, r) = self.net.send(2); State { ..self, net: h } }
    action step(self) -> State { let (a, s) = self.net.send(1); require let Sent::Delivered = s; State { ..self, net: a } }
}

model m { type Net = Bag; init = State::init; next = State::step; }
```

<!-- readme: output=check spock/crates/spock_types/tests/effect_cases/c_require_let.spock -->
```text
error: `require let` after an operation: an action that has done an operation must finish, so failures after the first operation are results, matched with `match`
  --> spock/crates/spock_types/tests/effect_cases/c_require_let.spock:18:65
   |
18 |     action step(self) -> State { let (a, s) = self.net.send(1); require let Sent::Delivered = s; State { ..self, net: a } }
   |                                                                 ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
```

Matching both `Delivered` and `Lost` with `match` passes the check.

[Complete ring](spock/examples/effects/token_ring.spock) · [Effects design](docs/F0014-effects-and-certificates.md#1-effects)

## Use it with an agent

Vrai is built for a loop a coding agent can run on its own. Each step below is
one command; the agent decides what to do between them.

1. **Teach the agent the language.** `spock skill` prints spock's instructions
   for coding agents: how to write, check and trace specs.

   ```sh
   spock skill
   ```

2. **Check the design.** `spock check --json` prints the verdict and the
   shortest counterexample as JSON, for the agent to read.

   ```sh
   spock check spock/specs/lost_update.spock --model two_procs --json
   ```

3. **Drive the real code from the model.** `spock trace drive --plans` prints
   the inputs of a run the model allows, one plan per seed. The same binary,
   spec, model and seed give the same plan. Without `--plans`, `spock trace drive`
   drives the system itself through a test library
   ([in-process driving](docs/F0022-in-process-driving.md)).

   <!-- readme: output=trace drive spock/specs/lost_update.spock --model two_procs --plans --seeds 3 -->
   ```text
   {"inputs":[{"action":"State::read","args":["b"]},{"action":"State::write","args":["b"]},{"action":"State::read","args":["a"]},{"action":"State::write","args":["a"]}],"seed":3}
   ```

4. **Check what the code did.** Log one JSON line per step of the real run.
   [`lost_update_run.jsonl`](docs/readme/lost_update_run.jsonl) is a log where
   both workers read 0:

   <!-- readme: source=docs/readme/lost_update_run.jsonl -->
   ```jsonl
   {"state":{"x":0}}
   {"action":"read","args":["a"],"state":{"x":0}}
   {"action":"read","args":["b"],"state":{"x":0}}
   {"action":"write","args":["a"],"state":{"x":1}}
   {"action":"write","args":["b"],"state":{"x":1}}
   ```

   `spock trace` replays it against the model and exits 12, because the run
   itself breaks the invariant:

   <!-- readme: output=trace spock/specs/lost_update.spock docs/readme/lost_update_run.jsonl --model two_procs -->
   ```text
   error: invariant State::no_lost_update is violated at line 5 of docs/readme/lost_update_run.jsonl
    --> docs/readme/lost_update_run.jsonl:5:1
     |
   5 | {"action":"write","args":["b"],"state":{"x":1}}
     | ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
   a behavior to the violating state, 5 states:
     1  State::init  // line 1
          x = 0
          pc = {a -> Read, b -> Read}
          reg = {a -> 0, b -> 0}
     2  State::read(a)  // line 2
          pc[a] = Write
     3  State::read(b)  // line 3
          pc[b] = Write
     4  State::write(a)  // line 4
          x = 1
          pc[a] = Done
     5  State::write(b)  // line 5
          pc[b] = Done
   ```

   A run the model doesn't allow exits 14 and names the first line that diverged.

5. **Fix and replay.** Fix the code or the model, then rerun steps 3 and 4 with
   the same seed and the same log. The saved plan becomes a regression test.
   There is no single command for the whole loop yet: the agent runs these steps.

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
