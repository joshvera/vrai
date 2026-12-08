# spock-composed-semantics

Build-only home for the composed Lean semantics of Spock (design note: `docs/F0013-composed-semantics.md`).
`formal/TypedTLA` is a copy of `joshvera/spock` `formal/TypedTLA` at 07d728b; `formal/Composed` is new.
CI (`.github/workflows/lean.yml`) runs `lake build` in `formal/Composed`.
`formal/Interop/{Velvet,Veil,Lentil}` are Lean 4.35 packages that import the originals at their
pinned commits (Velvet ce0dc5c, Veil b1128cc5 with Loom dc269f2, Lentil 8626b0e) and prove the
transcriptions in `formal/Composed` equal to them; CI builds each in the `interop` job.
