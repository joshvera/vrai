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

-- Same defining module, different roles. The model's safety semantics is public.
theorem safety (M : Pipeline.Model) (h : Pipeline.Safe M) : M.Global := h.1

theorem comparison (cmp : Nat → Nat → Ordering) (h : Pipeline.Exact cmp) (x : Nat) :
    cmp x x = .eq := (h x x).mpr rfl

theorem deadPremise (δ : TypedTLA.FnEnv) (h : TypedTLA.FnEnv.Dead δ) :
    TypedTLA.FnEnv.Dead δ := h

-- Reachable is needed by Safe. This proof calculus lives beside it.
theorem obligations {P : Nat → Prop} {R : Nat → Nat → Prop} {q : Prop}
    (h : TypedTLA.WdInvObligations P P R P P q P P P) : q := h.initWd

opaque hidden : Prop := Tag = Tag
def wrapper := hidden
theorem indirect (h : wrapper) : wrapper := h

theorem proofOnly : True := (fun _ : Tag => True.intro) .siteConflict

end StatementAuditFixture
