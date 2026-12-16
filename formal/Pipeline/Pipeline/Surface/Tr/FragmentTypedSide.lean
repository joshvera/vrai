import Pipeline.Surface.Tr.FragmentScopeRun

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

/-- The original shallow operands are a special case with the same marks. -/
theorem Operand.atDepth (d : Nat) (side : Operand s ρ o sel e ps n) :
    Scoped.Tree s o sel (d+2) e ρ ps n := by
  cases side with
  | direct a => exact Or.inl ⟨_,a,rfl,rfl⟩
  | @block ss e p sp ps n chain =>
    refine Or.inr ⟨ss,e,p,sp,ps,n,rfl,?_,rfl,rfl⟩
    induction chain with
    | done tail => exact .done (Or.inl tail)
    | step b name init _ ih => exact .step b name init ih

theorem Operand.scoped (side : Operand s ρ o sel e ps n) :
    Scoped.Tree s o sel 15 e ρ ps n := side.atDepth 13

theorem Operand.writes_eq (side : Operand s ρ o sel e ps n) :
    Scoped.writes ps = ordered ps := by
  cases side with
  | direct atom => cases atom <;> rfl
  | @block ss e p sp ps n chain =>
    change Scoped.writes ps ++ [.root o sp] = ps ++ [.root o sp]
    suffices Scoped.writes ps = ps by rw [this]
    induction chain with
    | done endpt => obtain ⟨_,atom,rfl,_⟩ := endpt; cases atom <;> rfl
    | step b _ atom _ ih =>
      generalize b.value = value at atom
      cases atom <;> simp [Scoped.writes,ih]

theorem Operand.probe (side : Operand s ρ o sel e ps n) (a : Context base s h ρ p st) :
    (needsContextAt checkDepth e).run st = .ok (Fragment.needsContext 15 e,st) ∧
      untypedLiteral e = false := by
  exact side.scoped.probe a (by decide)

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
  obtain ⟨both,own,_,out⟩ := side.scoped.run pos a fuel
  unfold Scoped.unwind at both out
  rw [side.writes_eq] at both out
  exact ⟨both,own,out⟩

end Pipeline.Surface.Tr.Fragment.TypedChain
