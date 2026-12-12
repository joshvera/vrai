# Experimental F0026 byte provider proof

The opt-in `experimental` recipe in this directory runs seven controls and
builds `Surface.Check.ContractEnumeration` with its axiom report. It needs
the Surface toolchain. It changes no CLI flag or default target.

The base is `f4ab1d89271b39f6cad0a017374fcaac8bc3389a` (Git SHA-1).
The evaluator in `Surface/Check/Contracts.lean` is unchanged from
`b1f4a374506eb747fec6e3247b605d7a7ae1dfc3` (Git SHA-1). Its source
SHA-256 is `9ee4cbdf8822adf4ed95c59cfd9ed86c8e37c829a87412dea61244310c10b4b3`.

## What Lean proves

`enumeration_sound` works for any list and IO step with a live-state
invariant. Early stops must reject. Continued steps must validate their
input and can only gain acceptance on an admitted input.

`byte_provider_sound` discharges those premises for the actual private
`enumerate` loop. For fixed state, constants and one resolved contract,
if the provider run at limit 256 can return success, some byte is admitted.
On every byte the admission call returns a Boolean. When true, the body
returns a value and the promise returns true on that byte and that value.
The proof uses Lean's private names locally because the evaluator is in a
legacy file. A rename or change in its loop representation may require
updating the proof.

## What the controls exercise

The fixtures construct resolved Surface inputs directly. They compare
verdict codes for a checked increment, empty admission, a false promise,
overflow in each of three clauses, and a 255-input prefix. The overflow
cases also inspect the evaluator failure at byte 255 for its span and reason.
Diagnostics and counts are observations. The theorem does not cover source
resolution, whole-model aggregation, the Rust implementation, caller
substitution or runtime instrumentation.
