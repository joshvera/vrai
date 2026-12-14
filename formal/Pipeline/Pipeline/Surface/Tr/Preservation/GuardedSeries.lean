import Pipeline.Surface.Tr.Preservation.GuardedRead

/-!
# Experimental #249, require before a lexical suffix

The source loop keeps the guard's size entry while checking subsequent
bindings. The checker keeps the guard's writes and visits the suffix
in the same frame. Only evaluation can skip those bindings.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
open _root_.Surface LocalTail

variable {s : Schema} {ss : List SStmt} {w v : Writes} {e l r : SExpr}
  {lo n : Nat} {stmt sp : Span}

theorem require_suffix {d ps xs} (stmt : Span) (test : Test "x" e w n)
    (fuel : 6*n ≤ d+24) (bound : LocalTail.Bound "x" w)
    (rest : Recording.Framed d [("x",.int)] ss ps xs) :
    Recording.Framed d [("x",.int)] (.require e stmt :: ss)
      (ps ++ w.types) (xs ++ w.names) := by
  intro s h id st frame slots live
  obtain ⟨req,next,seen⟩ := require_step d stmt test fuel bound slots live
  obtain ⟨out,last⟩ := rest next seen
  refine ⟨out,?_⟩
  rw [Mixed.write_append]
  unfold Recording.visit at last ⊢
  simp only [List.forIn_cons,StateT.run_bind,req,Recording.ok_bind]
  exact last

theorem Input.after_require (input : Input s (guardedSeries lo stmt e ss)) :
    ∃ (t : Typed) (f : BlockStep) (final : Env × List Size),
      expr s true 14 [("x",.int),("self",.state)] false (some .bool) e = some t ∧
      LetStep s 14 f ∧
      forIn ss ([("x",SortTy.int),("self",.state)],[node [t.size]]) f = some final ∧
      ∀ z ∈ final.2, z.depth < 10 := by
  unfold guardedSeries at input
  obtain ⟨_,run,size⟩ := input.block
  simp only [Fragment.block,List.forIn_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
    pure,Option.some.injEq] at run
  obtain ⟨final,⟨_,⟨_,_,t,test,_,_,rfl⟩,rest⟩,out,_,rfl⟩ := run
  refine ⟨t,_,final,test,?_,rest,?_⟩
  · intro x p pat stmt val env sizes res step
    simp only [one,Option.mapM_none,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,
      Option.some.injEq] at step
    obtain ⟨_,⟨_,short,rfl⟩,_,rfl,u,check,_,_,rfl⟩ := step
    refine ⟨?_,u,check,rfl⟩
    simp only [one,Option.bind_eq_bind,short,Option.bind_some,pure]
  · intro z mem
    exact Nat.lt_of_lt_of_le (child_depth (x := z) (.tail out.size mem)) size

theorem guarded_layer (test : Test "x" (.mk (.binary .lt l r) sp) w n)
    (loc : Syntax.Located ⟨lo,168⟩ (.mk (.binary .lt l r) sp)) (rest : Series ss sp.hi v)
    (enums : s.enums = [("E",["A","B"])]) (lower : 143 ≤ lo)
    (input : Input s (guardedSeries lo stmt (.mk (.binary .lt l r) sp) ss)) :
    Fits ⟨lo,181⟩ (w.thenWrite v) ∧
    Levels.Layer 99968 14 994 (.require (.mk (.binary .lt l r) sp) stmt :: ss,useX)
      (w.thenWrite v) := by
  obtain ⟨t,_,_,run,step,loop,limit⟩ := input.after_require
  have part : Syntax.Inside ⟨lo,168⟩ sp := Mixed.within loc
  obtain ⟨left,width,right⟩ := part
  change lo ≤ sp.lo at left
  change sp.hi ≤ 168 at right
  obtain ⟨before,fit,seq,frames⟩ := rest.framed (m := 99968) (k := 993) enums step
    Aligned.start loop (fun z mem => Nat.lt_trans (limit z mem) (by decide))
    (by omega) right (by decide) (by decide) (by omega)
  have size := before _ (.head _)
  have child := child_depth (x := t.size) (.head [])
  have wide : Syntax.Located ⟨89,233⟩ (.mk (.binary .lt l r) sp) := by
    obtain ⟨d,p,hit,ok⟩ := loc
    exact ⟨d,p,hit,Syntax.Inside.trans (by unfold Syntax.Inside; dsimp; omega) ok⟩
  obtain ⟨height,bound,guard⟩ := checked_lt test wide run (by omega)
  refine ⟨(test.ranges loc).concat fit ?_ ?_ (Nat.le_refl _),?_,?_⟩
  · exact ⟨left,width,by change sp.hi ≤ 181; omega⟩
  · unfold Syntax.Inside
    dsimp
    omega
  · intro s h id st p a live
    exact Recording.Framed.block (require_suffix stmt test (by omega) bound frames) p a live
  · intro id cx Δ visible fn hits disp names
    simp only [Writes.thenWrite] at hits names
    obtain ⟨later,uses⟩ := List.forall_mem_append.mp names
    obtain ⟨_,cond⟩ := guard (id := id) visible disp uses
    exact .require _ cond (seq.form visible fn (List.forall_mem_append.mp hits).1 disp later)

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
