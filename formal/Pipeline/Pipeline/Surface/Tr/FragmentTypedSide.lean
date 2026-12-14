import Pipeline.Surface.Tr.FragmentTypedVisit

/-! # Experimental F0019 / #248, restoring an operand's scope and recording its root -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain
open _root_.Surface _root_.Surface.Check Syntax Variant

/-- A block root is first in the source plan and last in checker order. -/
def ordered : List Mark → List Mark
  | .root o sp :: ps => ps ++ [.root o sp]
  | ps => ps

def width : SExpr → Nat
  | .mk (.block (.mk ss _ _)) _ => ss.length + 2
  | _ => 1

variable {base st : St} {p : Span} {s : Schema} {h : Header} {ρ : Env} {ps : List Mark}
  {o : String} {n d : Nat} {e : SExpr} {sel : Bool}

theorem Operand.length (side : Operand s ρ o sel e ps n) : ps.length = width e := by
  cases side with
  | direct atom => cases atom <;> rfl
  | @block ss e _ _ ps n chain =>
    suffices ps.length = ss.length + 1 by simp [width,this]
    induction chain with
    | done tail => obtain ⟨_,_,rfl,_⟩ := tail; rfl
    | step _ _ _ _ ih => simp [ih]

theorem Operand.probe (side : Operand s ρ o sel e ps n) (a : Context base s h ρ p st) :
    (needsContextAt checkDepth e).run st = .ok (Fragment.needsContext 15 e,st) ∧
      untypedLiteral e = false := by
  cases side with
  | direct atom =>
    refine ⟨atom.probe a 14 99999,?_⟩
    cases atom <;> rfl
  | block chain =>
    cases chain with
    | done tail =>
      obtain ⟨_,atom,_⟩ := tail
      exact ⟨atom.probe a 13 99998,rfl⟩
    | step => exact ⟨rfl,rfl⟩

theorem returned (base s h o e sel) :
    Terminal base s h o (Return s sel e o) e (expect sel (.def_ (eid base o)))
      (.def_ (eid base o)) (replay base h) := by
  rintro ρ ps n p st d ⟨m,atom,rfl,rfl⟩ pos a _
  obtain ⟨run,own,out⟩ := atom.run pos a d
  refine ⟨run.1,own,?_,out⟩
  have read := out.kept (last := put base h st m)
    ⟨rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩ m (.head _)
  cases atom with
  | ctor => exact read.2.ty
  | use => exact fun cx k => (read.2 cx k).2

theorem Operand.run (side : Operand s ρ o sel e ps n) (pos : Located p e)
    (a : Context base s h ρ e.sp st) (fuel : 6*n ≤ d) :
    let t := replay base h (ordered ps) st
    Entries sel d (eid base o) e st t ∧ Owner base o ∧ Output base s h e.sp st t ps := by
  cases side with
  | direct atom =>
    have run := atom.run pos a d
    cases atom <;> exact run
  | @block ss e outer sp ps n chain =>
    obtain ⟨j,rfl⟩ : ∃ j, d = j+4 := ⟨d-4,by omega⟩
    obtain ⟨_,q,sub,lt,loc⟩ := pos.suffix
    obtain ⟨run,own,_,out⟩ := chain.block loc (a.restrict sub) (d := j) (by omega)
      (framed base h) (returned base s h o e sel) outer
    have flat : applyPrefix base h (replay base h) ss ps st = replay base h ps st := by
      simp only [applyPrefix,replay,← List.foldl_append,List.take_append_drop]
    rw [flat] at run out
    have here : Inside sp sp := pos.tight.span
    have slot := a.slot here out.frame (out.frame.outside sp (fun bad => Nat.not_le_of_gt lt bad.2.2))
    have both := Variant.record (d := j+9) (e := .mk (.block (.mk ss e outer)) sp)
      (st := st) (selected := sel) (id := eid base o) slot (by simp [Expr.k]) (by
        rw [exprBodyAt] <;> try solve | cases sel <;> simp [expect]
        simp only [Expr.k]
        exact run)
    obtain ⟨basis,read⟩ := Deep.saved out.basis slot (.def_ (eid base o))
    have f := type_frame (replay base h ps st) here (headerKey h) (.def_ (eid base o))
    simp only [ordered,replay,List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine ⟨both,own,(out.frame.widen sub).trans f,basis,?_⟩
    intro last l m mem
    rcases List.mem_cons.mp mem with rfl | i
    · exact ⟨own,fun cx k => (l.ty sp here cx).trans (read cx k)⟩
    · apply out.kept _ m i
      exact (l.restrict sub).before f.types (fun z inside =>
        SameAt.type_other _ (by rintro rfl; exact Nat.not_le_of_gt lt inside.2.2) _ _)

end Pipeline.Surface.Tr.Fragment.TypedChain
