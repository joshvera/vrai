# Experimental guard observations for #200

Codex, branch `codex/walk-guard-fixtures`. Refreshed origin/main was
`e820678ab84490817c1c2cb0f92d60f94db8b0dd`. Its Spock tree matches the
proposed base `caff28afb029ed9370a2e0c3029b7d782eb1180b`.

The local `build` recipe used Rust 1.97.1 on x86_64 Linux. The justfile pins
that build's SHA-256. Run `just verify --experimental` here to compare with
evidence.txt or `just capture --experimental` to print the observations.
For another build, pass its verified SHA-256 as the second recipe argument.

Each row pairs complete search with one uniform one-step walk for the same
model and State::probe require (part null). raw_hit is membership of the
search ID in the brief walk's reached list. Forms come from full reports.
The x columns give the final state of a witness with a refused probe.
A dash means no witness, even when the report supplies a form.

In both, seed 0 fails only require 1 at x = 1. Seed 1 fails both conditions
at x = 2 and stops at the first. Both walks return the same ID. Seed 2
takes probe to x = 3 and misses the guard. In fallback, x = 1 is absent,
so search itself returns short_circuit. Require 2 can fail only at x = 2,
where require 1 already blocks it. Only complete search establishes that
it is unreachable. These observations leave scoring open.
