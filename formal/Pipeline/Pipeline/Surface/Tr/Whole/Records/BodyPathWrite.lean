import Pipeline.Surface.Tr.Whole.Records.BodyNestedValue

/-! F0019, #440. Invert a value path into its checker resolution write.
Both paths use the name span, even when it differs from the expression span. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (M Res)
open BodyHistory BodyHistory.Pass

namespace PathVisit
variable {sp : Span} {α β : Type} {f : M α} {k : α → M β} {d : Nat}
  {p : _root_.Surface.Path} {want : Option Check.Ty}

def Writes (sp : Span) (f : M α) : Prop :=
  ∀ {b v z}, f.run b = .ok (v,z) →
    ∃ a r u, Progress true b a ∧ (∀ key, r ≠ Res.fn key) ∧
      (Check.noteRes sp r).run a = .ok ((),u) ∧ Progress true u z

private theorem found {r} {g : Unit → M α} (value : ∀ key, r ≠ Res.fn key)
    (after : Pass.Safe (g ())) : Writes sp (Check.noteRes sp r >>= g) := by
  intro b v z run
  obtain ⟨_,_,written,rest⟩ := bindRun run
  exact ⟨b,r,_,.refl _,value,written,after.progress rest⟩

private theorem before (safe : Pass.Safe f) (next : ∀ x, Writes sp (k x)) :
    Writes sp (f >>= k) := by
  intro b v z run
  obtain ⟨x,_,left,right⟩ := bindRun run
  obtain ⟨_,_,_,pre,form,write,post⟩ := next x right
  exact ⟨_,_,_,(safe.progress left).trans pre,form,write,post⟩

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

local macro "path_writes" : tactic => `(tactic|
  repeat' first
    | solve | intro b v z h; contradiction
    | refine found (fun x h => by cases h) ?_
      checker_effect
    | apply before
      · checker_effect
      intro a
    | split)

theorem plainWrites : Writes p.span (Check.pathExprAt (d+1) p want) := by
  have _ih := step d
  rw [Check.pathExprAt.eq_def]
  dsimp only
  path_writes

theorem genericWrites {ts member s} :
    Writes p.span (Check.exprBodyAt (d+1) (.mk (.genericPath p ts member) s) want) := by
  have _ih := step d
  rw [Check.exprBodyAt.eq_def]
  dsimp only [Expr.k]
  path_writes

theorem Form.writes {kind s} (form : Form kind sp) :
    Writes sp (Check.exprAt d (.mk kind s) want) := by
  intro b v z run
  obtain ⟨i,raw,mid,_,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have writes : Writes sp (Check.exprBodyAt i (.mk kind s) want) := by
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      cases form with
      | generic => exact genericWrites
      | plain =>
        rw [Check.exprBodyAt.eq_def]
        dsimp only [Expr.k]
        cases i with
        | zero => rw [Check.pathExprAt]; intro b v z h; contradiction
        | succ i => exact plainWrites
  obtain ⟨a,r,u,pre,val,write,post⟩ := writes body
  obtain ⟨_,inner,last,_⟩ := trace.continuation
  rw [Check.exprInnerAt.eq_def] at inner
  dsimp -zeta only at inner
  obtain ⟨_,_,hit,after⟩ := bindRun inner
  rw [body] at hit
  cases hit
  refine ⟨a,r,u,pre,val,write,post.trans (Progress.trans ?_
    ((Pass.Safe.expectedV _ _ _).progress last))⟩
  exact Pass.Safe.progress (by checker_effect) after

variable {c : BodyLimits.ScanCx} {kind : ExprKind} {s : Span}

theorem Form.recorded (form : Form kind sp) (ok : ValueRecording c (.mk kind s)) :
    ∃ a r u, a.cur = c.unit ∧ a.record = true ∧ (∀ key, r ≠ Res.fn key) ∧
      (Check.noteRes sp r).run a = .ok ((),u) ∧ Pass.Tables u c.st := by
  obtain ⟨_,_,_,_,_,run,_,_,unit,later,keep⟩ := ok.visit
  obtain ⟨a,r,u,pre,value,write,post⟩ := form.writes run
  have active := (keep (.here run)).1
  have flag := ((Pass.Safe.noteRes _ _).run (b := true) write).record
  exact ⟨a,r,u,pre.cur.trans unit,flag.symm.trans (post.record.symm.trans active),value,write,
    (post.tables rfl).trans later⟩

/-- An absent expression type is impossible. A remaining path failure
requires a lost name resolution or a constant with no definition. -/
theorem Form.remaining {n z} (form : Form kind sp) (ok : ValueRecording c (.mk kind s))
    (bad : Issue c n s sp z .missingRecord) :
    ∃ a r u, a.cur = c.unit ∧ a.record = true ∧ (∀ key, r ≠ Res.fn key) ∧
      (Check.noteRes sp r).run a = .ok ((),u) ∧ Pass.Tables u c.st ∧
      (BodyLimits.resolved c sp ≠ some r ∨ ∃ key, r = .const key ∧
        (c.st.consts.get? key).bind (·.value) = none) := by
  obtain ⟨a,r,u,unit,active,value,write,later⟩ := form.recorded ok
  refine ⟨a,r,u,unit,active,value,write,later,?_⟩
  by_cases hit : BodyLimits.resolved c sp = some r
  · right
    cases bad with
    | unresolved miss => rw [hit] at miss; contradiction
    | function found => exact False.elim (value _ (Option.some.inj (hit.symm.trans found)))
    | absent found miss => exact ⟨_,Option.some.inj (hit.symm.trans found),by rw [miss]; rfl⟩
    | unassigned found row miss =>
      exact ⟨_,Option.some.inj (hit.symm.trans found),by rw [row]; exact miss⟩
    | untyped _ miss =>
      obtain ⟨_,ty⟩ := ok.checkedValue.recorded
      change BodyLimits.typed c s = _ at ty
      rw [miss] at ty
      contradiction
  exact .inl hit

end PathVisit

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
