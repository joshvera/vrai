# Which pairs of runs must agree?

Use a handwritten lockstep product for one name and one request. Keep the
independent logs as a small cross-check. Use purge only after showing that
every compared request prefix has a common legal reference run. The guarded
example below passes purge even though two legal runs disagree.

Base is local `origin/main` at `d5b41c046f5762341f79e4e1f9d84e6c4c6ffb32`
(PR 196). Garage references below are relative to `research/relational/` on
`origin/claude/project-thread-mgye5x` at `4e60a795a51060e454cd5b3e53d84778f9bd2594`.
The authors date the experiment to main `629495b` and describe an abstraction
without handler-level validation (`README.md:3–4,40–46`). Nothing here establishes
a property of deployed Garage.

## The observation contract

Start both stores empty. For every pair of finite executions and every k ≤ K
completed by both, if A's first k requests agree in order, operation and
arguments, their first k responses must agree pointwise. V's actions can differ
arbitrarily within each store's guards. A first unequal reply witnesses failure
even if the stores later converge. This is universal over pairs (2-safety).

In `bucket_ni.spock:24–74`, the low requests are Create(name), Head(name) and
List. Compare the full response variant including the listed **set**. Idle is
the common initial marker. A's local set stays empty. V can claim a free global
name when allowed, create a private alias or delete a binding. BUG also claims
a free global name on local creation (lines 76–100). V leaves the last reply
intact. No latency, silence, progress, termination, refusal or intermediate
store contents enter the view. K bounds A requests per copy, with no V budget.

## Why the reductions work

* **Independent self-composition** (lines 123–171) interleaves both copies
  freely and retains four bounded sequences. At the shorter log length compare
  answers only if the input prefixes match. Every shorter cut was itself
  reachable and checked before a later request could obscure it. Any legal
  pair can be interleaved and every projection is legal. This needs faithful
  logs and all initial pairs and choices, with no determinism requirement.
  Truncating a longer run to K limits the claim to that prefix.
* **Lockstep** (lines 173–198) replaces the logs with one counter and two
  last replies. Split each run into invisible blocks separated by atomic
  request/reply steps. Replay each side's block alone, then issue the same
  request to both. Independence preserves each side's guards. Conversely,
  projecting a product path gives two such runs. Check equality at every
  reachable state, since later replies overwrite earlier ones. No determinism
  is needed if the product takes the Cartesian product of possible replies
  and successors. Sharing a private coin would omit pairs. This alignment
  assumes no shared clock, cross-copy resource or schedule restriction.
  Visible asynchronous replies would need their own matching rule.
* **Deterministic purge** (lines 200–215) removes right-hand V steps.
  Here the fixed reset and total deterministic low transition give a legal
  V-free replay for every low word w. If all runs match that replay, then
  output(x) = output(replay(w)) = output(y). The converse holds because the
  replay is itself a legal run with the same public start. Internal state
  need not be deterministic. One common legal reference per word and public
  start suffices if every left run is checked against it. Exploring **all**
  independent purged choices also works for universal equality when the
  reference set is nonempty. If each left run merely finds **some** matching
  replay, the argument needs unique observable replay output or another
  reason those witnesses agree. Determinism alone cannot supply coverage.

For example, independent fair-looking binary replies even without V can
disagree under universal equality while every run has a matching V-free run.
That latter question is inclusion of possible observations (∀∃). A shared
choice strategy would have to cover every left move and produce a legal
matching right run. Its failure alone cannot exclude another witness.
Neither check compares probabilities. If refusal matters, record attempts
and explicit outcomes on both sides. Synchronizing enabled successes alone
can erase precisely the difference of interest.

## Recovered evidence

Archived distinct states for local aliases, with search seconds in parentheses
(`run.txt:5–8,16–19,27–30,38–41` and `table.md:3–6`).

| Names | K | Single | Independent | Lockstep | Purge |
|---|---|---|---|---|---|
| 2 | 3 | 136 (.02) | 389,376 (.66) | 544 (.04) | 136 (.03) |
| 2 | 4 | 200 (.02) | 9,759,376 (14.72) | 800 (.04) | 200 (.02) |
| 3 | 3 | 472 (.02) | 10,240,000 (9.88) | 3,776 (.07) | 472 (.03) |
| 3 | 4 | 760 (.03) | incomplete at 28,663,902 (39.62) | 6,080 (.07) | 760 (.03) |

The table labels the incomplete row OOM. The log records depth zero without
an ok verdict. At two names and K=3 the archive labels global and BUG
violations in all products (`table.md:7,11`, `run.txt:1–4,9–11`). Counts at
failure are partial. Locally, V changes only its own subset, so identical A
requests preserve common global state and replies by induction. The second
subset supplies exactly 2^names possibilities in lockstep and stays empty in
purge. Independent histories distinguish even identical final stores. These
ratios depend on this state representation.

## Minimal reproduction and a broken reduction

From the base checkout, in a temporary directory for outputs, use the existing
debug binary identified by `spock --version` as `0.15.0 (5a7939af-dirty)`.
These are binary observations with unverified build provenance. Commands below
use `spock` for that executable. Run each check independently, since expected
counterexamples make the default expectation fail.

```sh
git show 4e60a79:research/relational/bucket_ni.spock |
  sed -n '1,328p' |
  sed 's/{n1, n2}/{n1}/g;s/K = 3/K = 1/g;s/n2_k3/n1_k1/g' >tiny.spock
spock check --workers 1 --no-cache tiny.spock
```

This keeps the first model group (lines 219–328). One name and one A request
are enough to observe a collision. With no request there is only Idle.
Observed 5 passes including both single-copy baselines and 6 invariant
failures. Distinct states in independent, lockstep, purge order were
64/16/8 for local (all ok), 63/19/12 for global and 43/13/9 for BUG
(all violated). The existing release binary `0.13.0 (9053281)` agreed on
these counts. On the unmodified file its `--model lock_global_n2_k3` check
found 55 states and a three-state witness. V claims n1 on the left, then
Create(n1) gets AlreadyExists versus Created. BUG allows VLocal to produce
the same collision.

Now suppose A can issue requests only after V has installed a local alias
in that store. Insert the following guard after the counter guard in **both**
Lock actions (original lines 183 and 206). Only these two models are compared.

```sh
sed '/^impl Lock/,$ { /require self.n < K;/a\
                require self.l.local_v != {} && self.r.local_v != {};
}' tiny.spock >guard.spock
spock check --workers 1 --no-cache --model lock_global_n1_k1 guard.spock
spock check --workers 1 --no-cache --model purge_global_n1_k1 guard.spock
```

Lockstep violated equality (20 states explored). The five-state path was
reset, left VGlobal(n1), left VLocal(n1), right VLocal(n1), joint Create(n1).
Both requests are legal and yield AlreadyExists versus Created. Purge passed
(4 states). Its right alias set stays empty forever, so both observations
remain Idle. This counterexample survives deterministic replies and requires
no observable refusals. Check low-word coverage before interpreting purge.
A reachable request somewhere would still leave coverage of other words open.

## Tally changes the question when the observer changes

Use `joshvera/vrai-demo` at `da4931ad03b810457f62f8916c62d5cfbbe9c7b9`.
The server model starts at [0,0], accepts either device's counts 0 through 3,
takes the per-device maximum and adds only its increase to total
(`model/sync.spock:1–40,120–156,250–260`). Compare two copies with identical
A submissions and independent B submissions. Observe immediately after A.

| Prefix | Left counts, total | Right counts, total | A sees own count | A sees total |
|---|---|---|---|---|
| Reset | [0,0], 0 | [0,0], 0 | 0 / 0 | 0 / 0 |
| B submits 1 on left | [0,1], 1 | [0,0], 0 | no sample | no sample |
| A submits 0 on both | [0,1], 1 | [0,0], 0 | 0 / 0 | 1 / 0 |

B cannot change A's maximum and equal A inputs preserve it. The aggregate
intentionally conveys B's contribution. Both stores satisfy the single-run
`exact_tally` condition (lines 229–234) with their own delivered maxima.
Whether the aggregate may be public is a policy choice.

To reproduce, extract the concrete store from the pinned demo checkout.
The release binary rejected `trait` and the debug binary rejected nesting
a handler-bearing State. The store bodies are deterministic expressions,
so use ordinary functions and omit the independent delivered history and
network. This checks only the projected store calculation.

```sh
git -C "$DEMO" show da4931a:model/sync.spock |
  sed -n '1,8p;17,40p' |
  sed 's/impl Store for Tally/impl Tally/;s/action /fn /' >flow.spock
```

Append this product to `flow.spock`.

```spock
struct Pair { l: Tally, r: Tally, seen_l: Int, seen_r: Int }
impl Pair {
    action init() -> Pair {
        Pair { l: Tally::new(), r: Tally::new(), seen_l: 0, seen_r: 0 }
    }
    action next(self) -> Pair {
        any c: Count {
            any {
                {
                    let l = self.l.merge(0, c);
                    let r = self.r.merge(0, c);
                    Pair { l, r, seen_l: l.total(), seen_r: r.total() }
                },
                Self { ..self, l: self.l.merge(1, c) },
                Self { ..self, r: self.r.merge(1, c) },
            }
        }
    }
    fn own(self) -> Bool { self.l.count(0) == self.r.count(0) }
    fn totals(self) -> Bool { self.seen_l == self.seen_r }
}
model own {
    init = Pair::init;
    next = Pair::next;
    invariants = [Pair::own];
}
model totals { ..own; invariants = [Pair::totals]; }
```

`spock check --workers 1 --no-cache flow.spock` gave one pass (own, 400
states) and one invariant failure (totals, 17 states explored, three-state
path above). Own count is safe to inspect between samples because B preserves
it. The total needs the saved response fields to avoid comparing premature
changes.

**Backend equivalence** instead fixes *both* devices' inputs and order across
Swift and Rust, with isolated equal resets and the same client and transport
conditions. Compare outcomes and the promised fields after reset and every
attempt, including stuttering submissions. The adapter reports store and,
for system runs, client fields and pending pairs
(`Drive/Sources/TallyDrive/Adapter.swift:66–88`). For the left schedule both
correct backends should return total 1 after A. They can agree perfectly while
revealing B. Conversely two implementations can each isolate A and disagree
on how A's own submissions work. Universal schedule comparison needs defined
deterministic observations or an explicit relation on alternative behaviors.
`DEMO.md:153–170` reports 200 seeds per backend and three identical observed
traces (867–869). These are sampled results with no substitution proof
(`docs/F0024-agent-loop.md:94–109`).

## Open decisions for Josh

Specify the permitted Tally view and the evidence needed for replacement.
Engine wording for unvalidated `refuted`, automatic claim reuse from composition,
C9's model or guarantee, relational syntax and any new proof family remain
reserved. This experiment authorizes none of those changes.

## Shortcuts

No implementation or required gate is deferred by this design. Remote refresh,
issue and review checks were unavailable (GitHub DNS/API failure), so the
pins are local. No large rerun, handler audit, HTTP comparison, Lean build or
proof was attempted. Recheck the small models on a clean pinned binary before
attributing the observations to a specific source revision.
