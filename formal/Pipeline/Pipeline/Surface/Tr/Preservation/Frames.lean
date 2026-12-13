import Pipeline.Surface.Tr.Preservation.SequenceInput
import Pipeline.Surface.Tr.FragmentNestedCheck

/-! # Experimental #249, sequential action checks over enclosing frames -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.Recording
open _root_.Surface _root_.Surface.Check
open Mixed (write)
open IntLet (inScope)

variable {s : Schema} {h : Header} {id d : Nat} {st : St}
  {ss : List SStmt} {ps : TypeWrites} {xs : LocalWrites} {sc : Scope}

/-- Logical integer names may live in any enclosing checker frame.
Only the current frame changes. Type and name writes survive its pop. -/
def Framed (d : Nat) (sc : Scope) (ss : List SStmt) (ps : TypeWrites) (xs : LocalWrites) :=
  ∀ {s h id st frame}, Slots s h id st ps → Nested.Available (sc.map Prod.fst) frame st →
    ∃ out, (visit d id ss).run (inScope frame st) =
      .ok ((),inScope out (write id (headerKey h) st ps xs))

private theorem mentioned {x : String} (hit : sc.lookup x = some .int) : x ∈ sc.map Prod.fst := by
  induction sc with
  | nil => contradiction
  | cons p sc ih =>
    obtain ⟨y,t⟩ := p
    simp only [List.lookup_cons] at hit
    split at hit
    · exact List.mem_cons.mpr (.inl (eq_of_beq (by assumption)))
    · exact .tail _ (ih hit)

theorem Framed.finish (d : Nat) (x : sc.lookup "x" = some .int) :
    Framed d sc [] (returned 168) letNames := by
  intro s h id st frame a live
  refine ⟨frame,?_⟩
  have run := return_local (d+19) 168 (live _ (mentioned x)) (a.withFrame frame)
  rw [write_scope] at run
  simp only [visit,List.forIn_nil,pure_bind]
  exact run

theorem Framed.cons {e w flat n} (x : Ident) (p pat stmt : Span)
    (tree : LocalTail.Operand e w flat n) (fuel : 6 * n ≤ d+24)
    (visible : ∀ u ∈ w.names, sc.lookup u.2 = some .int)
    (rest : Framed d ((x.text,.int)::sc) ss ps xs) :
    Framed d sc (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt :: ss)
      (ps ++ w.types) (xs ++ w.names) := by
  intro s h id st frame a live
  obtain ⟨before,after⟩ := a.split
  have first := bind_local x p pat stmt frame (d+24) tree before
    (fun u mem => live _ (mentioned (visible u mem))) fuel
  have next := after.afterNames w.names
  rw [Mixed.commute] at next
  obtain ⟨out,last⟩ := rest next (live.push x.text _ _ _ _)
  refine ⟨out,?_⟩
  rw [Mixed.write_append]
  unfold visit at last ⊢
  simp only [List.forIn_cons,StateT.run_bind,first,ok_bind]
  exact last

theorem Framed.block (run : Framed d sc ss ps xs) (outer : Span)
    (a : Slots s h id st ps) (live : Nested.Available (sc.map Prod.fst) [] st) :
    (stepBlockAt (d+29) (.mk ss useX outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st ps xs) := by
  obtain ⟨out,last⟩ := run a live
  rw [stepBlockAt]
  change (Check.scope (visit d id ss)).run st = _
  rw [arm_scope]
  unfold inScope at last
  rw [last]
  rfl

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.Recording
