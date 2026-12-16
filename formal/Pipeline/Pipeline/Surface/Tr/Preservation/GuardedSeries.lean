import Pipeline.Surface.Tr.Preservation.GuardedPrefix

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
  exact require_framed (sc := [("x",.int)]) stmt test fuel
    (fun p mem => List.mem_singleton.mpr (bound p mem)) rest slots live

theorem Input.after_require (input : Input s (guardedSeries lo stmt e ss)) :
    ∃ (t : Typed) (f : BlockStep) (final : Env × List Size),
      expr s true 14 [("x",.int),("self",.state)] false (some .bool) e = some t ∧
      LetStep s 14 f ∧
      forIn ss ([("x",SortTy.int),("self",.state)],[node [t.size]]) f = some final ∧
      ∀ z ∈ final.2, z.depth < 10 := by
  obtain ⟨f,final,step,req,loop,size⟩ := Input.guard_loop input
  simp only [List.forIn_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at loop
  obtain ⟨out,first,tail⟩ := loop
  obtain ⟨t,run,rfl⟩ := req _ _ _ _ _ first
  exact ⟨t,f,final,run,step,tail,size⟩

theorem guarded_layer (test : Test "x" (.mk (.binary .lt l r) sp) w n)
    (loc : Syntax.Located ⟨lo,168⟩ (.mk (.binary .lt l r) sp)) (rest : Series ss sp.hi v)
    (enums : s.enums = [("E",["A","B"])]) (lower : 143 ≤ lo)
    (input : Input s (guardedSeries lo stmt (.mk (.binary .lt l r) sp) ss)) :
    Fits ⟨lo,181⟩ (w.thenWrite v) ∧
    Levels.Layer 99968 14 994 (.require (.mk (.binary .lt l r) sp) stmt :: ss,useX)
      (w.thenWrite v) := by
  exact Guarded.layer (.test test loc rest) enums lower input

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
