import Pipeline.Surface.Tr.Preservation.OrderedLowering
import Pipeline.Surface.Tr.Preservation.ReplayControl

/-! # Experimental #249, an error between ordered successes -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface

/-- Reuse the previous replay theorem without its raw-result premise.
Only membership of the violating candidate in the syntax labels is needed. -/
theorem Trace.ordered_replay {req : InputFile} {es ps xs src is} (trace : Trace [] (choice es) ps xs)
    (v : Valid (graphAt req [] (choice es)) req.key src) (shape : es.mapM Order.label = some is)
    (hit : 2 ∈ is) (N : Nat) :
    ∃ t, Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t ∧ Order.Next src es is t.model.M N ∧
      t.invNames = ["safe"] ∧ ReplayAtTwo t.model.M (is.filter i64) (is.any (fun i => !i64 i)) := by
  obtain ⟨t,c,ordered⟩ := trace.ordered_next v shape N
  obtain ⟨u,other,names,replay,_⟩ := trace.replay_two v (ordered.1 0)
    (List.mem_filter.mpr ⟨hit,rfl⟩)
  have same : t = u := by
    obtain ⟨_,_,_,_,_,_,_,a,_⟩ := c
    obtain ⟨_,_,_,_,_,_,_,b,_⟩ := other
    exact Except.ok.inj (a.symm.trans b)
  subst u
  exact ⟨t,c,ordered,names,replay⟩

namespace Order
open Origin
open SpockIR (i64max firstOk collect)
open Pipeline.IR (lowerA tableOf selfScope)

def Control (req : InputFile) (es : List SExpr) (ps : TypeWrites) (is : List Int) : Prop :=
  ∃ src t, Valid (graphAt req [] (choice es)) req.key src ∧
    Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t ∧ Next src es is t.model.M 1 ∧
    t.invNames = ["safe"] ∧ ReplayAtTwo t.model.M (is.filter i64) (is.any (fun i => !i64 i))

private theorem control (req : InputFile) {es ps is} (trace : Trace [] (choice es) ps)
    (valid : (bounded (graphAt req [] (choice es)) req.key).isSome)
    (shape : es.mapM label = some is) (hit : 2 ∈ is) : Control req es ps is := by
  obtain ⟨src,bound⟩ := Option.isSome_iff_exists.mp valid
  have v := bounded_iff.mp bound
  obtain ⟨t,c,h⟩ := trace.ordered_replay v shape hit 1
  exact ⟨src,t,v,c,h⟩

theorem controls (req : InputFile) :
    Control req twoFirst (excessWrites ++ returned 119) [2,i64max+1] ∧
    Control req overflowFirst (returned 185 ++ excessWrites) [i64max+1,2] ∧
    Control req onlyTwo (returned 119) [2] ∧
    Control req middle middleWrites [2,i64max+1,1,2] :=
  ⟨control req traces.1 (by rw [bounded_at]; decide +kernel) rfl (.head _),
   control req traces.2.1 (by rw [bounded_at]; decide +kernel) rfl (.tail _ (.head _)),
   control req traces.2.2 (by rw [bounded_at]; decide +kernel) rfl (.head _),
   control req middle_trace (by rw [bounded_at]; decide +kernel) rfl (.head _)⟩

/-- Moving the error past 1 preserves the candidates, aggregate error,
full collection result and first-success answer. It changes the stream. -/
theorem middle_position (req : InputFile) :
    ∃ src t st, Valid (graphAt req [] (choice middle)) req.key src ∧
      Corresponds (name := req.key) (graphAt req [] (choice middle)) src middleWrites t ∧
      successors src (row "n" 0) = ([row "n" 2,row "n" 1,row "n" 2],true) ∧
      ([2,1,i64max+1,2].map raw).foldr combine ([],false) = successors src (row "n" 0) ∧
      lowerA 1 (tableOf t.model.M) selfScope t.model.M.next = some st ∧
      ∀ c env, let actual := events c env st
               let moved := [2,1,i64max+1,2].map event
               let err := Ordered.overflow (i64max+1)
               actual = [some (.ok () (.int 2)),some (.err err default),
                 some (.ok () (.int 1)),some (.ok () (.int 2))] ∧
               actual ≠ moved ∧ collect actual = .error err ∧ collect moved = .error err ∧
               firstOk actual = .ok true ∧ firstOk moved = .ok true := by
  obtain ⟨src,t,v,c,⟨source,_,⟨st,lower,run⟩,_⟩,_⟩ := (controls req).2.2.2
  refine ⟨src,t,st,v,c,source 0,(source 0).symm,lower,?_⟩
  intro ctx env
  rw [run]
  refine ⟨rfl,?_,rfl,rfl,rfl,rfl⟩
  intro h
  have bad := (List.cons.inj (List.cons.inj h).2).1
  change some (Composed.Out.err (Ordered.overflow (i64max+1)) default) =
    some (Composed.Out.ok () (SpockIR.Val.int 1)) at bad
  cases bad

end Order
end Pipeline.Surface.Tr.Fragment.Preservation.Cases
