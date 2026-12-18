import Pipeline.Surface.Tr.Whole.Records.BodyResolutionMode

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
      (Check.noteRes sp r).run a = .ok ((),u) ∧ Progress true u z ∧ owner z = owner a

private theorem found {r} {g : Unit → M α} (value : ∀ key, r ≠ Res.fn key)
    (after : Pass.Safe (g ())) (mode : Preserves (g ())) :
    Writes sp (Check.noteRes sp r >>= g) := by
  intro b v z run
  obtain ⟨_,_,written,rest⟩ := bindRun run
  exact ⟨b,r,_,.refl _,value,written,after.progress rest,(mode rest).trans (resOwner written)⟩

private theorem before (safe : Pass.Safe f) (next : ∀ x, Writes sp (k x)) :
    Writes sp (f >>= k) := by
  intro b v z run
  obtain ⟨x,_,left,right⟩ := bindRun run
  obtain ⟨_,_,_,pre,form,write,post,mode⟩ := next x right
  exact ⟨_,_,_,(safe.progress left).trans pre,form,write,post,mode⟩

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

local macro "path_writes" : tactic => `(tactic|
  repeat' first
    | solve | intro b v z h; contradiction
    | refine found (fun x h => by cases h) ?_ ?_
      · checker_effect
      first | exact returns _ | apply afterConst; intro ty; exact returns _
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
  obtain ⟨a,r,u,pre,val,write,post,mode⟩ := writes body
  obtain ⟨_,inner,last,_⟩ := trace.continuation
  have kept := (expectedOwner last).trans ((innerOwner body inner).trans mode)
  rw [Check.exprInnerAt.eq_def] at inner
  dsimp -zeta only at inner
  obtain ⟨_,_,hit,after⟩ := bindRun inner
  rw [body] at hit
  cases hit
  refine ⟨a,r,u,pre,val,write,post.trans (Progress.trans ?_
    ((Pass.Safe.expectedV _ _ _).progress last)),kept⟩
  exact Pass.Safe.progress (by checker_effect) after

variable {c : BodyLimits.ScanCx} {kind : ExprKind} {s : Span}

theorem Form.recorded (form : Form kind sp) (ok : ValueRecording c (.mk kind s)) :
    ∃ a r u, a.cur = c.unit ∧ a.record = true ∧ (∀ key, r ≠ Res.fn key) ∧
      (Check.noteRes sp r).run a = .ok ((),u) ∧ Pass.During u c.st ∧
      ((a.inMono || a.synthetic) = true → a.within = some c.key) ∧
      ((a.inMono || a.synthetic) = false → ∀ site, c.st.monoRes.get? (c.key,site) = none) := by
  obtain ⟨_,_,_,_,_,run,_,_,unit,later,keep⟩ := ok.visit
  obtain ⟨a,r,u,pre,value,write,post,mode⟩ := form.writes run
  obtain ⟨active,stable,free⟩ := keep (.here run)
  have flag := ((Pass.Safe.noteRes _ _).run (b := true) write).record
  refine ⟨a,r,u,pre.cur.trans unit,flag.symm.trans (post.record.symm.trans active),value,write,
    post.during.trans later,?_,?_⟩
  · intro mono
    have h := Prod.mk.inj mode
    exact h.1.symm.trans (stable.1 (h.2.trans mono)).1
  · exact fun off => free ((Prod.mk.inj mode).2.trans off)

/-- The table selected for the write, before the scanner's fallback. -/
theorem Form.committed (form : Form kind sp) (ok : ValueRecording c (.mk kind s)) :
    ∃ a r, (∀ key, r ≠ Res.fn key) ∧ ResFrame.Wrote a c.st
      (if a.inMono || a.synthetic then some c.key else none) (c.unit,sp.lo,sp.hi) r ∧
      ((a.inMono || a.synthetic) = false → ∀ site, c.st.monoRes.get? (c.key,site) = none) := by
  obtain ⟨a,r,u,unit,active,value,write,later,within,free⟩ := form.recorded ok
  refine ⟨a,r,value,?_,free⟩
  rw [← unit]
  split
  · exact (ResFrame.specialized write active (by assumption) (within (by assumption))).later
      later.resolutions
  · exact (ResFrame.ordinary write active (Bool.eq_false_iff.mpr (by assumption))).later
      later.resolutions

theorem selected {a : Check.St} {r : Res}
    (w : ResFrame.Wrote a c.st (if a.inMono || a.synthetic then some c.key else none)
      (c.unit,sp.lo,sp.hi) r)
    (free : (a.inMono || a.synthetic) = false → ∀ site, c.st.monoRes.get? (c.key,site) = none)
    (clean : BodyLimits.Failure.resolutionClash c sp = false) :
    BodyLimits.resolved c sp = some r := by
  unfold BodyLimits.resolved Cx.resAtRec
  unfold BodyLimits.Failure.resolutionClash at clean
  rw [Std.HashMap.contains_eq_isSome_getElem?,← Std.HashMap.get?_eq_getElem?] at clean
  cases hit : c.st.monoRes.get? (c.key,c.unit,sp.lo,sp.hi) with
  | none =>
    rw [hit] at clean
    split at w
    · exact nomatch hit.symm.trans (w.2 (.inr hit))
    exact w.2 (.inl clean)
  | some x =>
    rw [hit] at clean
    split at w
    · exact hit.symm.trans (w.2 (.inl clean))
    · exact nomatch hit.symm.trans (free (Bool.eq_false_iff.mpr (by assumption)) _)

open BodyLimits.Failure (visit resolutionClash)

theorem Form.noClash {g m n i p} (form : Form kind sp)
    (hc : Check.checkModel g m true = .ok c.st)
    (failed : visit (i+1) c n (.value (.mk kind s)) = .error p)
    (missing : p.kind = .missingRecord) : resolutionClash c sp = false := by
  rcases valueFailure hc failed with ⟨_,_,tag,_⟩ | good
  · rw [missing] at tag; contradiction
  rw [form.run (s := s) good.clean good.room,PathVisit.run,resolutionRun] at failed
  rcases failedBind failed with fuel | ⟨_,_,rest⟩
  · generalize valueBudget c n s = fuelLeft at fuel
    cases fuelLeft with
    | zero => cases fuel; contradiction
    | succ => contradiction
  cases clash : resolutionClash c sp
  · rfl
  rw [clash] at rest
  cases rest
  contradiction

/-- A committed path can only fail here on a constant without a value. -/
theorem Form.remaining {g m n i p z} (form : Form kind sp) (ok : ValueRecording c (.mk kind s))
    (hc : Check.checkModel g m true = .ok c.st)
    (failed : visit (i+1) c n (.value (.mk kind s)) = .error p)
    (missing : p.kind = .missingRecord)
    (bad : Issue c (valueBudget c n s) s sp z .missingRecord) :
    ∃ key, BodyLimits.resolved c sp = some (.const key) ∧
      (c.st.consts.get? key).bind (·.value) = none := by
  obtain ⟨a,r,value,w,free⟩ := form.committed ok
  have read := selected w free (form.noClash hc failed missing)
  cases bad with
  | unresolved miss => exact nomatch read.symm.trans miss
  | function found => exact False.elim (value _ (Option.some.inj (read.symm.trans found)))
  | absent found miss => exact ⟨_,found,by rw [miss]; rfl⟩
  | unassigned found row miss => exact ⟨_,found,by rw [row]; exact miss⟩
  | untyped _ miss =>
    obtain ⟨_,ty⟩ := ok.checkedValue.recorded
    change BodyLimits.typed c s = _ at ty
    rw [miss] at ty
    contradiction

end PathVisit

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
