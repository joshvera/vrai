# Experimental F0026 provider aggregation

Run `just experimental` here with the pinned Surface toolchain. It builds
the evaluator, runs the entry-point and combination controls, then builds
`Surface.Check.ContractAggregation` and prints its axiom dependencies.
The proof stays outside the default build and changes no evaluator.

The implementation base is `0606cce3a4b36ec48fcd4ef4baf72d516cb0975c`
(Git SHA-1, `codex/contracts-byte-proof`). Source SHA-256 digests at that base
are `9ee4cbdf8822adf4ed95c59cfd9ed86c8e37c829a87412dea61244310c10b4b3`
for `Contracts.lean` and
`90798ccdc13a808c9cb2f2bcc2a62608fa29fb5852cf7821ed0a4904da8ff392`
for `ContractEnumeration.lean`.

## Proof boundary

`all_byte_providers_sound` follows the evaluator's `forIn` over a fixed
list. If the loop can return success, the initial verdict was success and
each member satisfies the conclusion of `byte_provider_sound`. Each has
its own admitted byte. On every byte, admission returns a Boolean and,
when true, the body returns a value that satisfies the promise on that
input. A failed, incomplete or erroneous sibling cannot be erased by
a later success.

An empty loop can preserve success. `check_providers_sound` connects the
loop to `Contracts.check` with provider mode on and limit 256. Given the
selection and constant initialization results, a zero return also forces
the selected list to be nonempty. Both proofs concern possible successful
IO returns. They establish no source resolution, termination, diagnostic
text, Rust equivalence or caller substitution guarantee.

## Controls

Hand-built Surface graphs exercise the entry point. The two valid siblings
admit all bytes and just byte 255 respectively. A false promise on 255
appears in either position. A checked increment overflows on 255 before
a valid sibling. The short run stops before 255. An omitted setting
reaches the no-contracts guard, while an explicit empty list is rejected
in resolution. The controls compare resolved triples in order and the
returned UInt32 code, with a separate diagnostic check for the invalid
empty setting.

The entry point uses one limit for the entire list, so both siblings in
the short run are incomplete. Two direct checks also combine success and
incomplete in both orders using the evaluator's own verdict operations.
