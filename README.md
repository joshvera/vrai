# spock-composed-semantics

Build-only home for the composed Lean semantics of Spock (design note: `docs/F0013-composed-semantics.md`).
`formal/TypedTLA` is a copy of `joshvera/spock` `formal/TypedTLA` at 07d728b; `formal/Composed` is new.
CI (`.github/workflows/lean.yml`) runs `lake build` in `formal/Composed`.
`formal/Interop/{Velvet,Veil,Lentil}` are Lean 4.35 packages that import the originals at their
pinned commits (Velvet ce0dc5c, Veil b1128cc5 with Loom dc269f2, Lentil 8626b0e) and prove the
transcriptions in `formal/Composed` equal to them; CI builds each in the `interop` job.

`spock/` is Spock's source: a copy of `joshvera/spock` branch `test-generation` at ced3c59
(the fork's trunk on 2026-12-08), imported so that Spock's Rust and the Lean proofs change
together. Work here is never pushed to `joshvera/spock` or upstream. Changes on top of
ced3c59 are listed in `docs/F0014-effects-and-certificates.md`.

Verdicts on a model are Lean theorems about its elaborated meaning (`formal/Pipeline`, CI
`pipeline.yml`; `docs/F0018-verified-pipeline-plan.md`). The older route, in which spock wrote a
certificate per model and `formal/Cert`'s `spockcert` checked it (F0014 §2, F0015), was retired
in F0018's M12. `formal/Cert` keeps the IR's reading of a refinement (`Cert/Spock.lean`) and the
checker of TLC's refinements (`tlccert`, F0016).
