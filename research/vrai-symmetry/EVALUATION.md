# V3 evaluation input checks

Use the reviewed launcher revision for the `evaluation` recipe. Keep it
separate from the read-only archive. The original scorer inside that
archive predates input enforcement and must never be called directly.

The reference argument is the absolute path to
`clean-evidence/normalized.json` in a reconstruction of the freeze.
The archive root contains the controller at `b29163935e2ce68040f367f539d8e7177439250e`,
the `candidate` checkout at `f0207aa42deab92288467ddf76d595a1f44676e1`,
and `candidate/reference` at `b18fba7a1bb736e42f23f5a0e7fe0fd8beeb8b01`.
Use the public clean artifact from [50056821996](https://github.com/vrai-lang/vrai/actions/runs/50056821996)
in `clean-evidence` and the public history artifact from
[50068026319](https://github.com/vrai-lang/vrai/actions/runs/50068026319)
in `history-evidence`. Place the committed `provenance.json` at
`candidate/research/vrai-symmetry/results/provenance.json` in the archive.

The launcher authenticates the reviewed manifest and all 68 entries
before importing the frozen scorer. Only verified code is staged. The
launcher also pins four transitive CI imports from the candidate. The
launcher's working directory holds the model and a fresh `results`
directory for each invocation. Use the clean artifact's executable
`driver` there. The history driver is never an evaluation driver.
A clean run requires the clean binary in `results/clean`. Only the private
evaluator may supply `KEEP_TRIAL_SHA256` from the separate trial build to
bind a changed engine at that path. This cannot change any other pin.
The candidate revision check and the private workflow visibility guard
still apply. Any verification failure stops the invocation before scoring
and earns no detection credit.

The dispatch-only `preflight` arm uses `evaluation-regression` with
the public clean and history run IDs. It exercises the archived entry
checks with a pre-existing output log to stop before scoring. It then
checks the new launcher with the clean bundle and with substituted
inputs. It requires no private artifacts or evaluation seeds.
