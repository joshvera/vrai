import Pipeline.Proofs.IRLive
import Pipeline.Proofs.IRLiveNative
import Pipeline.Proofs.ElabRefineIRNative

/-! Compiled verdicts that duplicate answers the default build already proves on the Typed TLA
route, here through the IR route (`IRLive`, `IRLiveNative`, `ElabRefineIRNative`: about seven
minutes of CPU together). Nothing else imports them, so they sit outside `Pipeline.lean`;
`pipeline.yml` builds this module nightly beside `Pipeline.Proofs.Big`, and `axioms_nightly.lean`
audits them. -/
