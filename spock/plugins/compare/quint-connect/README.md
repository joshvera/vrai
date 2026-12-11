# quint-connect-ts and spock-trace `drive`, on the same system

`compare.test.mjs` drives one write-behind cache (`cache.mjs`) with
[quint-connect-ts](https://github.com/dearlordylord/quint-connect-ts) 4.0.0 against
`cache.qnt`, and with spock-trace's `drive` against
`crates/spock_trace/tests/drive/cache.spock`, which has the same models. Each test runs both
and asserts both verdicts.

| Test | quint-connect-ts | drive |
| --- | --- | --- |
| A correct cache that writes back on its own | rejects it: the trace names which key and when | accepts it: write-back is a hidden step |
| The same cache losing a write-back | passes: the driver must force write-backs itself, so the cache's code never runs | fails |
| A cache that takes a put the model disables (`bounded`) | passes: Quint generates only enabled steps | fails: drive probes disabled inputs; a refusing cache passes |
| A flush a listener hears half done | passes: checks after the call | fails (passes without the listener) |
| A put a listener hears publish, then take back | passes | fails: the state after must follow the states seen |
| A flush that skips a key | fails | fails |

Run:

    (cd ../../npm/spock-trace && npm install && npm run build)
    npm install
    PATH=$PWD/node_modules/.bin:$PATH SPOCK_BIN=/path/to/spock npm test

The differences come from the designs. quint-connect replays traces Quint generated before the
run and compares the spec's state with the system's after each step; the system can't make a
choice the trace didn't. drive builds the run as it goes: the model offers the inputs it
enables (and some it doesn't), the system does what it does, and `spock trace` checks that
some behavior of the model matches every observation, including those heard during a call.
quint-connect's per-action handlers with typed picks are nicer to write than drive's
`apply(action, args)` in TypeScript; Rust's generated `Driver` gives drive the same.
