import Pipeline.Surface.Tr.Whole.Records.BodyLayoutBounds
import Pipeline.Surface.Tr.Whole.Records.CheckerTables

/-! F0019, #440. Transport range recordings through the checker, including
new type checks inside the upper endpoint and later specializations. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory (History bindRun)
open BodyHistory.Pass (BoundFrame)

variable {s t st : St} {d : Nat} {g : Graph} {m : String}

theorem expressionFrame {e want v}
    (run : (Check.exprAt d e want).run s = .ok (v,t)) : BoundFrame s t :=
  (((BodyHistory.Pass.step d).exprAt e want).progress (b := true) run).bounds

/-- The upper endpoint may check arbitrary expressions. In particular it
may insert more bounds or reuse the lower key. Neither loses the lower
payload, and inclusive upper bounds need no adjustment. -/
theorem intervalPresent {lo hi inclusive sp l h}
    (run : (Check.tyAt d (.mk (.range lo hi inclusive) sp)).run s = .ok (.range l h,t)) :
    (∃ x u, t.boundExprs.get? l = some (x,u,false)) ∧
    (∃ y u dec, t.boundExprs.get? h = some (y,u,dec) ∧ (inclusive = true → dec = false)) := by
  cases d with
  | zero => rw [Check.tyAt.eq_1] at run; contradiction
  | succ d =>
    obtain ⟨mid,left,right⟩ := intervalWrites run
    obtain ⟨x,u,a,lower,adj⟩ := endpointPresent left
    cases adj rfl
    have keep := (((BodyHistory.Pass.step d).boundConstAt hi (!inclusive)).progress
      (b := true) right).bounds
    obtain ⟨y,v,b,upper,adjust⟩ := endpointPresent right
    exact ⟨⟨x,u,(keep l _ lower).1⟩,y,v,b,upper,by rintro rfl; exact adjust rfl⟩

/-- Discharge the missing-key branch of checkedFailure given the
construction of this particular range and the rest of the recording. -/
theorem intervalRecorded {lo hi inclusive sp l h k}
    (run : (Check.tyAt d (.mk (.range lo hi inclusive) sp)).run s = .ok (.range l h,t))
    (rest : BoundFrame t st) (side : k ∈ [l,h]) : st.boundExprs.get? k ≠ none := by
  obtain ⟨⟨x,u,left⟩,y,v,b,right,_⟩ := intervalPresent run
  rcases List.mem_cons.mp side with rfl | tail
  · rw [(rest _ _ left).1]; simp
  · cases List.mem_singleton.mp tail
    rw [(rest _ _ right).1]; simp

open BodyHistory BodyHistory.Pass in
/-- The suffix may start partway through the ordinary headers. Separate
their keys from the instance log at the actual declaration boundary. -/
theorem headerCalls {w : History g m st} {js} (p : Phases w)
    (headers : Stage s p.declared js) (distinct : BodyLimits.Declaration.Distinct st) :
    CallFrame s st := by
  have atStart := (direct p.calls).effect.toEffect.trail.unique
    ((logs p).1.unique (unique distinct))
  exact CallFrame.trans ⟨headers.trail.order,fun _ => headers.calls atStart⟩
    (intervals p).total.calls

/-- The cut starts at the actual definition pass, before callable
headers, both instance drains and model lowering. -/
theorem definitionHistory (hc : Check.checkModel g m true = .ok st) :
    ∃ a b c z, Check.declareTypes.run (BodyEntry.recordingStart st) = .ok ((),a) ∧
      (Check.declareConsts false).run a = .ok ((),b) ∧
      Check.checkGivens.run b = .ok ((),c) ∧
      Check.defineTypes.run c = .ok ((),z) ∧ BoundFrame z st ∧
      (BodyLimits.Declaration.Distinct st → BodyHistory.Pass.CallFrame z st) := by
  obtain ⟨w⟩ := BodyHistory.checkedHistory hc
  obtain ⟨p⟩ := BodyHistory.phases w
  have setup := p.setup
  rw [BodyHistory.recordingStartOfStable (w := w) (BodyHistory.resolvedInputStability w)] at setup
  unfold BodyHistory.declarations at setup
  obtain ⟨⟨⟩,a,types,h⟩ := bindRun setup
  obtain ⟨⟨⟩,b,consts,h⟩ := bindRun h
  obtain ⟨⟨⟩,c,givens,h⟩ := bindRun h
  obtain ⟨⟨⟩,z,defs,h⟩ := bindRun h
  obtain ⟨⟨⟩,e,calls,h⟩ := bindRun h
  obtain ⟨_,f,derived,h⟩ := bindRun h
  obtain ⟨_,j,specs,finish⟩ := bindRun h
  open BodyHistory.Pass in
    have post : Progress true e p.declared :=
      (((Safe.declareDerived.progress derived).trans (Safe.declareSpecs.progress specs)).trans
        (Safe.defineConsts.progress finish))
  have headers := (BodyHistory.Pass.declare calls).after post
  exact ⟨a,b,c,z,types,consts,givens,defs,
    headers.bounds.trans (BodyHistory.Pass.intervals p).total.bounds,headerCalls p headers⟩

theorem definitionFrame (hc : Check.checkModel g m true = .ok st) :
    ∃ a b c z, Check.declareTypes.run (BodyEntry.recordingStart st) = .ok ((),a) ∧
      (Check.declareConsts false).run a = .ok ((),b) ∧
      Check.checkGivens.run b = .ok ((),c) ∧
      Check.defineTypes.run c = .ok ((),z) ∧ BoundFrame z st := by
  obtain ⟨a,b,c,z,types,consts,givens,defs,bounds,_⟩ := definitionHistory hc
  exact ⟨a,b,c,z,types,consts,givens,defs,bounds⟩

open BodyHistory BodyHistory.Pass in
/-- Retain the signature from the exit of either endpoint through the
payload write and, for a lower bound, the check of its upper sibling.
The remaining checker interval supplies the final registration log. -/
theorem intervalCalls {lo hi inclusive sp l h}
    (run : (Check.tyAt (d+2) (.mk (.range lo hi inclusive) sp)).run s = .ok (.range l h,t)) :
    ∃ a b v w,
      (Check.withBody (Check.freshBody (.const false))
        (Check.exprAt d lo (some .int))).run s = .ok (v,a) ∧
      (∃ mid, (Check.boundConstAt (d+1) lo false).run s = .ok (l,mid) ∧
        (Check.withBody (Check.freshBody (.const false))
          (Check.exprAt d hi (some .int))).run mid = .ok (w,b)) ∧
      CallFrame a t ∧ CallFrame b t := by
  obtain ⟨mid,left,right⟩ := intervalWrites run
  obtain ⟨v,a,ln,low,put⟩ := endpointWrite left
  obtain ⟨w,b,hn,high,save⟩ := endpointWrite right
  have first : Progress true a mid := by
    apply boundWrite (p := Check.boundPayload lo a.cur false) (name := ln) (k := l) (y := a)
    rw [put]; rfl
  have last : Progress true b t := by
    apply boundWrite (p := Check.boundPayload hi b.cur (!inclusive)) (name := hn) (k := h) (y := b)
    rw [save]; rfl
  have upper := ((step (d+1)).boundConstAt hi (!inclusive)).progress (b := true) right
  exact ⟨a,b,v,w,low,⟨mid,left,high⟩,(first.trans upper).toEffect.calls,last.toEffect.calls⟩

/-- A visit can be ordinary or come from either drain. -/
theorem visitFrame (w : History g m st) {v} (mem : v ∈ w.visits) : BoundFrame v.after st := by
  obtain ⟨p⟩ := BodyHistory.phases w
  exact ((BodyHistory.Pass.intervals p).cut v mem).2.bounds

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
