import Pipeline.Surface.Tr.Whole.Records.BodySites
import Pipeline.Surface.Tr.Alpha

/-! An imported module so the control has a real module owner. Only the
transitive control grants this file temporary trust. -/
namespace StatementAuditFixture
open Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits

theorem direct : Tag = Tag := rfl

-- The comparison helper occurs only in a premise.
theorem alphaPremise (G G2 : TypedTLA.TyEnv) (h : Pipeline.Surface.Tr.Rel [] G G2) :
    ∀ x, G x = G2 x := fun x => h x x (by simp [Pipeline.Surface.Tr.look])

opaque hidden : Prop := Tag = Tag
def wrapper := hidden
theorem indirect (h : wrapper) : wrapper := h

theorem proofOnly : True := (fun _ : Tag => True.intro) .siteConflict

end StatementAuditFixture
