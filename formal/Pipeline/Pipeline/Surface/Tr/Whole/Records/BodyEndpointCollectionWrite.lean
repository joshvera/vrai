import Pipeline.Surface.Tr.Whole.Records.BodyEndpointBinderWrite

/-! F0019, #440. Select a literal element by the first type write in
checker order. Source membership alone cannot choose between visits
at the same span. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
open _root_.Surface BodyHistory Operand
open _root_.Surface.Check (St V)

variable {b z : St} {u d : Nat} {s t : Span} {kind : ExprKind} {xs : List Expr}
  {w : Option Check.Ty} {v : V}

/-- The selected child comes from the literal's source list. Its
entry, expectation and exit belong to the actual checker visit. -/
theorem Written.literalInputs (hit : Written u t b z) (valid : Valid b)
    (form : Elements kind xs) (good : Index.Good (Index.extent b) w)
    (body : (Check.exprBodyAt (d+1) (.mk kind s) w).run b = .ok (v,z)) :
    ∃ x ∈ xs, ChildWrite u t b z (.mk kind s) x := by
  obtain ⟨_,perm,order⟩ := form.order valid good body
  obtain ⟨ls,x,rs,_,_,_,_,_,rfl,pre,run,dest,write,post⟩ := hit.ordered order
  obtain ⟨_,visit⟩ := ValueRun.full run
  exact ⟨x,perm.mem_iff.mpr (List.mem_append_right ls List.mem_cons_self),
    _,_,_,_,StatementSlot.Slice.item form valid perm pre post,dest,visit,write⟩

/-- Expose a containing source pair for callers descending by column.
Equal source expressions need not identify a unique pair. -/
theorem Written.mapLiteralInputs {ps} (hit : Written u t b z) (valid : Valid b)
    (good : Index.Good (Index.extent b) w)
    (body : (Check.exprBodyAt (d+1) (.mk (.map ps) s) w).run b = .ok (v,z)) :
    ∃ pair ∈ ps, ChildWrite u t b z (.mk (.map ps) s) pair.1 ∨
      ChildWrite u t b z (.mk (.map ps) s) pair.2 := by
  obtain ⟨x,mem,write⟩ := hit.literalInputs valid .map good body
  obtain ⟨pair,atPair,side⟩ := List.mem_flatMap.mp mem
  refine ⟨pair,atPair,?_⟩
  rcases List.mem_cons.mp side with rfl | other
  · exact .inl write
  cases List.mem_singleton.mp other
  exact .inr write

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
