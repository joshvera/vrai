# spock-composed-semantics

Build-only home for the composed Lean semantics of Spock (design note: `docs/F0013-composed-semantics.md`).
`formal/TypedTLA` is a copy of `joshvera/spock` `formal/TypedTLA` at 07d728b; `formal/Composed` is new.
CI (`.github/workflows/lean.yml`) runs `lake build` in `formal/Composed`.

`spock/` is Spock's source: a copy of `joshvera/spock` branch `test-generation` at ced3c59
(the fork's trunk on 2026-12-08), imported so that Spock's Rust and the Lean proofs change
together. Work here is never pushed to `joshvera/spock` or upstream. Changes on top of
ced3c59 are listed in `docs/F0014-effects-and-certificates.md`.
