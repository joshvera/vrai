# F0020 shortcut issue handoff

The coordinator can file this as a GitHub issue with the `shortcut` label.
After filing, the F0020 owner should link it from the design's Shortcuts
section and remove the link when the issue closes.

**Issue title** `lean: the lowering fixtures lack a fresh full-pipeline run`

**Issue body**

The experimental lowering-six replay uses pinned Lean artifacts from the corrected F0020 inventory. The shared build slot was reserved for contracts-all-proof when the research lane started. The replay exercises both comparison routes for the eight compared models and reconciles the 264 inventory rows. A fresh Pipeline build of the reviewed lowering-six revision, including `Pipeline.Proofs.Big`, the axiom audit and generated proof modules, and a new whole-corpus lowering run are deferred.

The cached replay cannot detect a build, proof-audit or corpus regression outside the exercised inputs. Close this issue after recording a fresh full Pipeline build and axiom audit of the accepted revision and a pinned export and lowering sweep covering all 264 accepted models. Record the exact revision, tool pins, counts and exit statuses. Check the expected proved and exploratory dispositions against the corrected inventory, and resolve any differences.

Notes: F0020, #249, review #24. The inventory was pinned at `e6ce6c7faeff014f02c2628b48d97bfe4528c58a`.

**Design entry after filing**

- A fresh full Pipeline proof build, axiom audit and 264-model lowering sweep for the experimental comparison fixtures are tracked in [#ISSUE](https://github.com/joshvera/vrai/issues/ISSUE).
