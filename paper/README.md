# Paper draft: one semantics for Spock

`composed.tex` is a working draft, in the style and structure of Leo Ostera's *Typed Temporal
Logic of Actions* (`spock/paper/typed-tla.tex`, same `acmart` preamble), on the composed Lean
semantics in this repository: the step layer (`formal/Composed`), user-defined effects, the
bridge to Typed TLA's temporal layer, refinement with hidden state and fairness transfer,
Spock's certificates (`formal/Cert`) and the engine-vs-Lean diff (`formal/SpockIR`).

Status: draft. Not for distribution outside the project. Authorship beyond the first author is
undecided.

- Red boxes (`\placeholder{..}`, `\ph{..}`) mark results that depend on work in progress:
  the typed carrier check, certificate scale, engine-side mutants and the raft-rs case study.
  No number inside a placeholder is a result. Every number outside one was measured at the
  commits in the paper's "Draft status and artifact scope" paragraph.
- Every Lean identifier the paper cites was checked to exist on `main` (d5f4622) or on PR 1's
  branch (0e3dfa9, `formal/Cert`).
- `references.bib` is Leo's bibliography plus entries for this paper; entries whose note says
  "verify" were written without publisher metadata and must be checked.

## Build

CI (`.github/workflows/paper.yml`) builds the PDF with `latexmk` and uploads it as the
`composed-paper` artifact. Locally:

```sh
cd paper
tectonic -X compile composed.tex     # or: latexmk -pdf composed.tex
```
