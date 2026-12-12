# Experimental guard observations for #200

Codex, branch `codex/walk-guard-fixtures`. The receiver base was
`e820678ab84490817c1c2cb0f92d60f94db8b0dd`. Its Spock tree matches the
proposed base `caff28afb029ed9370a2e0c3029b7d782eb1180b`.

The original `build` run used Rust 1.97.1 on x86_64 Linux. The justfile pins
that build's SHA-256. Run `just verify --experimental` here to compare with
evidence.txt or `just capture --experimental` to print the observations.
For another build, pass its verified SHA-256 as the second recipe argument.

A second run at the proposed base reproduced all ten rows with Rust 1.97.1
on arm64 macOS. Its Spock SHA-256 was
`4b5670f6670a334cb8f2868a66e8068cbc9c8207969b73ba6c26f440d35bde63`.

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

## Review controls

Python 3.14.7 with -O, just 1.50.0, and the arm64 Spock digest above were
used throughout. The Spock tree is identical at all three revisions.

In a separate checkout of e820678a with the ca079187 fixtures overlaid,
`verify --experimental` exited 0. Changing only State::one to return x = 2
made it exit 1 with three changed rows, including this pair:

```diff
-both 0 1 7d6861fde178 reached unique_cause 1 reached unique_cause 1 1
+both 0 1 7d6861fde178 reached short_circuit 2 reached short_circuit 2 1
```

The corrected observer also exited 1 on that model. On the unchanged
receiver model, `verify --experimental` exited 0 and matched all ten rows
in evidence.txt. The golden file was never regenerated.

The experimental `negative --experimental` recipe appends one ID to a real
brief report per case. The reviewed observer accepted both corruptions
without changing any output row. The corrected observer compares sorted
lists to preserve multiplicity. The recipe exited 0 with both rejections:

```text
both seed 2: brief reached mismatch, expected [], got ['ffffffffffff']
both seed 0: brief reached mismatch, expected ['7d6861fde178'], got ['7d6861fde178', '7d6861fde178']
```
