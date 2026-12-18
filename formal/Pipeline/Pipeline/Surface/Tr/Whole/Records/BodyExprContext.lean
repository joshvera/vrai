import Pipeline.Surface.Tr.Whole.Records.BodyExprRestores

/-! F0019, #440. A bare model atom can only be resolved while checking a
model constant. Neither kind of dispatched callable starts in that context. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory (bindResult)

theorem Preserves.ctx {s t} (h : Preserves s t) : t.body.ctx = s.body.ctx :=
  congrArg Check.Body.ctx h.1

private theorem parameterLoop {initial body : Check.Body} {ps : List (Param × Check.Ty)} {s t}
    (run : (do
      let mut b := initial
      for (.mk n pt _,ty) in ps do
        if (b.scopes.head!.lookup n.text).isSome then
          Check.err n.span s!"parameter {n.text} is declared twice"
        b := { b with scopes := [(n.text,ty,Check.Opaque.ofType pt) :: b.scopes.head!] }
      return b : Check.M Check.Body).run s = .ok (body,t)) :
    body.ctx = initial.ctx := by
  induction ps generalizing initial with
  | nil =>
    simp only [List.forIn_nil,pure_bind] at run
    cases run
    rfl
  | cons pair ps ih =>
    obtain ⟨⟨n,pt,sp⟩,ty⟩ := pair
    simp only [List.forIn_cons] at run
    split at run
    · contradiction
    · simp only [pure_bind] at run
      exact ih (initial := { initial with scopes :=
        [(n.text,ty,Check.Opaque.ofType pt) :: initial.scopes.head!] }) run

private theorem parameterContext {f sig o s body t}
    (run : (BodyHistory.parameters f sig o).run s = .ok (body,t)) :
    Check.ctxIsModelConst body.ctx = false := by
  unfold BodyHistory.parameters at run
  cases has : f.selfParam.isSome <;> simp only [has,Bool.false_eq_true,↓reduceIte] at run
  all_goals
    rw [parameterLoop run]
    cases sig.action <;> rfl

private theorem blockContext {v p} (hit : BodyHistory.blockAt v = some p) :
    Check.ctxIsModelConst p.start.body.ctx = false := by
  unfold BodyHistory.blockAt at hit
  cases h : BodyHistory.lookup v with
  | error _ => rw [h] at hit; contradiction
  | ok data =>
    obtain ⟨key,sig,a⟩ := data
    rw [h] at hit
    cases sig with
    | none => contradiction
    | some sig =>
      change (BodyHistory.enter v.job key sig a).toOption = some p at hit
      cases result : BodyHistory.enter v.job key sig a with
      | error _ => rw [result] at hit; contradiction
      | ok b =>
        rw [result] at hit
        cases hit
        unfold BodyHistory.enter at result
        obtain ⟨⟨_,_⟩,_,rest⟩ := bindResult result
        obtain ⟨⟨_,_⟩,params,last⟩ := bindResult rest
        cases last
        exact parameterContext params

/-- Use the selected entry's own parameter installation. The conclusion
applies both to graph entries and to statement paths replayed from state. -/
theorem entryContext {st key start source b}
    (committed : BodyEntry.CommittedEntry st key start source)
    (enter : Check.enter.run start = .ok ((),b)) :
    Check.ctxIsModelConst b.body.ctx = false := by
  cases enter
  have hit := committed.atEntry
  unfold BodyEntry.entryAt at hit
  obtain ⟨s,_,rest⟩ := bindResult hit
  obtain ⟨p,pick,last⟩ := bindResult rest
  cases last
  unfold BodyHistory.pick at pick
  obtain ⟨⟨vs,_⟩,_,found⟩ := bindResult pick
  dsimp only at found
  split at found
  · split at found
    · rename_i h
      cases found
      exact blockContext h
    · contradiction
  · contradiction

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
