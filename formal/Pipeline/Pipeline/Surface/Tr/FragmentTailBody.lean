import Pipeline.Surface.Tr.FragmentTailCheck

/-! # Experimental F0019 / #248, scoped tail traversal and suffix availability -/

namespace Pipeline.Surface.Tr.Fragment.LocalTail.Form
open _root_.Surface _root_.Surface.Check Mixed CoveredBody

variable (f : Form) {s : Schema} {h : Header} {hs : List Header} {id : Nat} {st : St}
  {ps qs : TypeWrites} {xs : LocalWrites} {n a : Nat} {w : Writes}

theorem block_ok (d : Nat) (fuel : 6 * a ≤ d) (depth : 6 * n ≤ d)
    (test : Test f.binder.text f.test w n) (same : Bound f.binder.text w)
    (init : IntegerRun s h f.value ps xs a)
    (slots : Scoped s h id st (w.types ++ ps) xs) :
    (blockAt (d+4) f.body (some .bool)).run st =
      .ok ({ty := .bool},write id (headerKey h) st (w.types ++ ps) (w.names ++ xs)) := by
  apply IntLet.check_binding (binder := f.binder) d fuel init slots
  intro t fresh
  refine test.run ⟨IntLet.under fresh _,?_⟩ depth
  intro p mem
  simp [IntLet.inScope,same p mem]

theorem advance (tree : GroupedOperand f.value ps qs xs a) (test : Test f.binder.text f.test w n)
    (shape : h.2.body = f.body)
    (ready : LoopReady s id (h :: hs) st) (scalar : Scalar s id st) (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st =
        (bodyLoop hs ds).run (finishParams (w.types ++ ps) (w.names ++ xs) id h st) ∧
      LoopReady s id hs (finishParams (w.types ++ ps) (w.names ++ xs) id h st) := by
  obtain ⟨placed,input,sig,hit,_⟩ := ready.inputs h (.head _)
  obtain ⟨a,small,depth,same⟩ := f.inputs tree test shape input placed sig
  obtain ⟨label,fields,_⟩ := scalar.layout
  specialize same label fields
  obtain ⟨ranges,paths⟩ := f.ranges tree test shape placed
  let t := enterBody id h st
  have slots : Scoped s h id t (w.types ++ ps) xs :=
    ⟨⟨⟨scalar.layout,scalar.concrete⟩,fun has => .self has (by simp [t,enterBody,bodyContext,has]),
      ranges.unique,fun w m => ready.fresh (.head _) (ranges.inside w m)⟩,by
        intro w _ absent x ty pos one eq
        simp [t,enterBody,bodyContext,formalNames,absent,one,eq]⟩
  refine ⟨?_,written_suffix ready ranges.inside paths.1⟩
  have run : (checkBody id h.2).run t =
      .ok ((),write id (headerKey h) t (w.types ++ ps) (w.names ++ xs)) := by
    simp only [checkBody,a.2.2.1,Check.block,shape,StateT.run_bind]
    rw [show checkDepth = 99996 + 4 from rfl, f.block_ok 99996 (by omega) (by omega) test same
      (grouped_runs tree small (f.locations shape placed).1 a) slots]
    rfl
  rw [bodyLoop_cons ready.scope sig hit,run]
  rfl

end Pipeline.Surface.Tr.Fragment.LocalTail.Form
