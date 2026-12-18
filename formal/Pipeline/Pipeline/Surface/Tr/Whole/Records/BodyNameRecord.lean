import Pipeline.Surface.Tr.Whole.Records.BodyNameMatch

/-! F0019, #440. Keep an implicit call's resolution slot empty while
crossing shorthand fields, the final spread and variant registration. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
open _root_.Surface
open BodyLimits (ScanCx)
open RecordVisit (Row)

variable {p : _root_.Surface.Path} {ts : List TypeExpr} {rows : List Row} {base : Option Expr}
  {e : Expr} {s : Span} {c : ScanCx} {i j n : Nat} {leaf : Child}
  {err : BodyLimits.Problem} {g : Graph} {m : String} {rs : BodyLimits.RequestRoots c.st}

/-- Explicit fields and the optional spread have the same checker
interval. A shorthand contributes a path write but no value child. -/
theorem ChildVisit.recordInput {name : Ident}
    (hit : (name,some e) ∈ RecordVisit.inputs rows base) :
    ChildVisit (.mk (.struct p ts rows base) s) e := by
  intro _ _ _ _ _ valid good body
  obtain ⟨_,_,_,_,_,window,run,dest,protect⟩ := RecordVisit.enteredFramed body valid good hit
  exact (PartSlice.ofFrame window protect).expr run dest

theorem Framed.recordPath (seen : Framed c (.mk (.struct p ts rows base) s))
    (hc : Check.checkModel g m true = .ok c.st)
    (registry : BodyStmt.Guard.Registry c.st) (ready : c.unit < c.st.units.size ∧ c.st.opaqueTys = [])
    (path : ChildPath i (.job c n (.value (.mk (.struct p ts rows base) s))) j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    ∃ k f y, k < i ∧ Framed c y ∧ ChildPath k (.job c f (.value y)) j leaf := by
  cases path with
  | here => cases (seen.recording registry ready).lookup hc gap bad
  | down edge rest =>
    obtain ⟨rfl,step⟩ := RecordVisit.edgeOf edge
    obtain ⟨_,_,_,hit,tail⟩ := step.input rest gap
    exact ⟨_,_,_,Nat.lt_succ_self _,seen.child (ChildVisit.recordInput hit),tail⟩

theorem Framed.records (seen : Framed c e)
    (hc : Check.checkModel g m true = .ok c.st) (selected : BodyLimits.roots c.st = .ok rs)
    (registry : BodyStmt.Guard.Registry c.st) (ready : c.unit < c.st.units.size ∧ c.st.opaqueTys = [])
    (path : ChildPath i (.job c n (.value e)) j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    ∃ k f y, k ≤ i ∧ AfterMatches c j leaf err k f y ∧
      ¬ ∃ p ts rows base, y.k = .struct p ts rows base := by
  induction i using Nat.strongRecOn generalizing e n with
  | ind i ih =>
    obtain ⟨_,_,⟨kind,pos⟩,le,out⟩ := seen.matches hc selected registry ready path gap bad
    by_cases literal : ∃ p ts rows base, kind = .struct p ts rows base
    · obtain ⟨_,_,_,_,rfl⟩ := literal
      obtain ⟨_,_,_,lt,child,tail⟩ := out.framed.recordPath hc registry ready out.path gap bad
      have smaller := Nat.lt_of_lt_of_le lt le
      obtain ⟨_,_,_,bound,result⟩ := ih _ smaller child tail
      exact ⟨_,_,_,Nat.le_trans bound (Nat.le_of_lt smaller),result⟩
    exact ⟨_,_,_,le,out,literal⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
