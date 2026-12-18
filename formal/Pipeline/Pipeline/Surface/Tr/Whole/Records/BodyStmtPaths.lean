import Pipeline.Surface.Tr.Whole.Records.BodyStmtFields
import Pipeline.Surface.Tr.Whole.Records.BodyStmtScalarKeys
import Pipeline.Surface.Tr.Whole.Records.BodyLayoutTerms

/-! F0019, #440. Initializer paths keep the enclosing type span and
the inner name span separate through a recorded conversion. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory
open BodyLimits (Scanned ScanCx)
open BodyLimits.Failure (visit charge)
open Front (lay layDepth)

variable {st b z u : St} {c : Cx} {Γ : TyEnv} {n d : Nat}
  {p : _root_.Surface.Path} {s : Span} {w : Option Check.Ty} {v : V} {σ : Ty}
  {mark : Option (Nat × Nat × Nat)}

namespace Paths
open BodyHistory.Pass (ResFrame)
open BodyLayout.PathVisit (Form)
open BodyLimits.Failure (resolutionClash)

variable {pos : Span} {k : ExprKind}

/-- The scanner charges the inner name and checks the selected table
even when the enclosing expression has a different span. -/
theorem scan (form : Form k pos)
    (seen : Scanned 1000 (scanCx c) n (.value (.mk k s))) :
    1 < n - charge c s ∧ resolutionClash c pos = false := by
  have step {q : ScanCx} (ok : visit (999+1) q n (.value (.mk k s)) = .ok ()) :
      1 < n - charge q s ∧ resolutionClash q pos = false := by
    have room : BodyLayout.valueBudget q n s ≠ 0 := fun h =>
      (BodyLayout.PathVisit.Issue.spent h).rejects form ok
    change n - charge q s - 1 ≠ 0 at room
    exact ⟨by omega,Bool.eq_false_iff.mpr fun h =>
      (BodyLayout.PathVisit.Issue.conflict h).rejects form ok⟩
  exact step seen

/-- A clean effective read keeps the exact tag and payload, including
the local name. In ordinary mode the committed caller rules out an
instance-specific shadow of the same name span. -/
theorem read {r : Check.Res} (post : RhsSuffix c z)
    (note : (Check.noteRes pos r).run u = .ok ((),z))
    (record : z.record = true) (unit : z.cur = c.unit)
    (owner : z.within = some c.key) (clean : resolutionClash c pos = false) :
    c.resAtRec c.unit pos = some r := by
  have keep := (Pass.Safe.noteRes _ _).run (b := true) note
  have active := keep.record.symm.trans record
  have home := keep.cur.symm.trans unit
  have within := (congrArg Prod.fst (BodyLayout.PathVisit.resOwner note)).symm.trans owner
  refine BodyLayout.PathVisit.selected (c := ⟨c,Thunk.mk fun _ => none⟩) (a := u) ?_ ?_ clean
  · rw [← home]
    split
    · exact (ResFrame.specialized note active (by assumption) within).later post.during.resolutions
    · exact (ResFrame.ordinary note active (Bool.eq_false_iff.mpr (by assumption))).later
        post.during.resolutions
  · intro off
    apply post.retained.fallback
    rw [((Log.Safe.noteRes _ _).run note).mode]
    simp [Log.owner,off]

private theorem unwrapped (form : BodyExpr.PathForm p k)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi)) :
    let a := { c with met := mark }
    tr (n+1) .empty Γ a (.mk k s) = trPath n .empty Γ a p.span s := by
  dsimp only
  rcases skipMeeting skip with eq | ⟨_,eq,off⟩
  · cases form <;> rw [tr,eq] <;> rfl
  · cases form <;> rw [tr,eq] <;> simp only [off,Bool.false_eq_true,↓reduceIte]

private theorem lexical {x : String} {t info}
    (frame : BodyExpr.Frame st b Γ c)
    (layout : lay st layDepth t = some σ)
    (visible : (b.body.scopes.findSome? fun sc => sc.lookup x) = some (t,info))
    (hit : c.resAtRec c.unit pos = some (.local_ x)) :
    ∃ a, trPath (n+1) .empty Γ { c with met := mark } pos s = .ok ⟨σ,a⟩ := by
  obtain ⟨y,τ,whereAt,decl,bound⟩ := frame.scope.visible _ _ _ visible
  rw [frame.finalState,layout] at decl
  cases decl
  let a := { c with met := mark }
  have res : a.res pos = .ok (.local_ x) := by
    change c.res pos = _
    rw [Cx.res,hit]; rfl
  rw [trPath,res]
  rcases whereAt with found | ⟨miss,rfl,self⟩
  · simp only [Bind.bind,Except.bind,found]
    exact BodyLayout.Reads.variable bound
  · simp only [Bind.bind,Except.bind,miss,Cx.receiverFor,beq_self_eq_true,↓reduceIte,self]
    exact BodyLayout.Reads.variable bound

private theorem constructorTerm {t i cs a}
    (tables : RhsTables c b z)
    (layout : lay c.st layDepth t = some σ)
    (hit : c.resAtRec c.unit pos = some (.ctor t i))
    (decl : (Check.variantCtors t).run a = .ok (cs,u))
    (note : (Check.noteRes pos (.ctor t i)).run u = .ok ((),z))
    (empty : (cs.getD [])[i]!.fields.isEmpty = true)
    (bound : i < (cs.getD []).length) :
    ∃ tm, trPath (n+1) .empty Γ { c with met := mark } pos s = .ok ⟨σ,tm⟩ := by
  let cx := { c with met := mark }
  have rows := BodyExpr.retainsTypeOfTables tables.during.toTables t
  have constructors := rows.constructors tables.visible (BodyExpr.variantAfter decl note) bound
  obtain ⟨ts,payload,rfl,slot⟩ := constructors.payload (c := cx) bound empty layout
  obtain ⟨tm,ok⟩ := BodyExpr.nullaryAt (Φ := .empty) (Γ := Γ) slot
  have res : cx.res pos = .ok (.ctor t i) := by
    change c.res pos = _
    rw [Cx.res,hit]; rfl
  refine ⟨tm,?_⟩
  rw [trPath,res]
  unfold cx at payload
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,payload,ok]

end Paths
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
