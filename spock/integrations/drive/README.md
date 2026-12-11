# Driving a system from its spec, in Python, TypeScript and Ruby

Each folder is a small client for F0022's in-process driving, outside Rust. You write an
adapter for the system under test, and nothing is logged inside the system. The adapter has
two parts:

- **`apply(action, args)`:** calls the system's own API for one input and says what the
  system did. It returns took, refused (the system's own guard, which changes nothing) or
  unsupported (this adapter can't give that input).
- **`observe()`:** reads the system's state through its getters, in the shape of the model's
  `State`. A field left out is unknown to the check.

`drive(spec, model, start, seeds, steps, disabled_every)` runs one fresh system per seed. At
each step it asks the model which inputs are enabled in the states the run could be in, picks
one, applies it, observes, and pushes the step to `spock trace SPEC --model M --session`. The
oracle is `spock trace`'s: some behavior of the model matches every observation. It is not
equality with a predicted state.

A failure has the seed (`SPOCK_DRIVE_SEED=<seed>` replays it alone), the inputs, the run as
JSON lines for `spock trace SPEC -`, and the session's report. `SPOCK_DRIVE_DUMP=<dir>`
writes every run's trace there.

Rust doesn't need the session process. `spock_trace::drive` calls the same engine `Session`
in process (`Spec::new(..).drive()`), and the generated `Driver` is its adapter.

| Language | Client | Example |
| --- | --- | --- |
| Python 3.10+ | [`python/spock_drive.py`](python/spock_drive.py) | `python -m pytest python` |
| TypeScript, Node 22.18+ | [`typescript/spock-drive.ts`](typescript/spock-drive.ts) | `node --test typescript/cache.test.ts` |
| Ruby 3.1+ | [`ruby/spock_drive.rb`](ruby/spock_drive.rb) | `ruby ruby/test_cache.rb` |

Each example drives a write-behind cache from `crates/spock_trace/tests/drive/cache.spock`. Its
write-backs are steps it takes on its own, and the two models show both ways to handle them:

- **`background`:** the write-backs are hidden steps, which may come between any two
  observations.
- **`hook`:** the write-backs are a `flush` input that the adapter calls.

Each language has a seeded fault for each model, and the drive catches both.

The clients need no generated code. They ask the session for the inputs (`{"inputs": true}`,
the list `Action::all()` gives in Rust) and for the roles (`{"roles": true}`). Strict
refusals need the roles: a refusal fails only when the model hides nothing.

Every client draws its picks from the same SplitMix64 as Rust, so a seed gives the same run in
every language. [`crosscheck.py`](crosscheck.py) drives the cache from all four languages
with `SPOCK_DRIVE_DUMP` set and compares the traces seed by seed. CI runs it in `spock /
rust-tests`.

These clients are fork-only for now. Upstream 0.16 has a zero-dependency `spock-trace` core
per language under `plugins/`, which records a run and checks it once at the end. When vrai
takes 0.16, `drive` moves into those cores, beside the recorder. The names here (`seeds`,
`steps`, took, refused, unsupported, `SPOCK_BIN`) are chosen to fit them.
