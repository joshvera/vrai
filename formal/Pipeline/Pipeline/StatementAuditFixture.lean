import Pipeline.Surface.Tr.Whole.Records.BodySites

/-! An imported module so the control has a real module owner. Only the
transitive control grants this file temporary trust. -/
namespace StatementAuditFixture
open Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits

theorem direct : Tag = Tag := rfl

opaque hidden : Prop := Tag = Tag
def wrapper := hidden
theorem indirect (h : wrapper) : wrapper := h

theorem proofOnly : True := (fun _ : Tag => True.intro) .siteConflict

end StatementAuditFixture
