import Pipeline.Surface.Tr.FragmentTypedChain
import Pipeline.Surface.Tr.FragmentTagLetWitness

/-! # Experimental F0019 / #248, typed copies in both equality orders -/

namespace Pipeline.Surface.Tr.Fragment.Witness.TypedCopies
open _root_.Surface Variant TypedChain
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)
open Tags.Nested (localCopy)

/-- The initializer B sees E.B. The outer and inner copies see the
binding. Only the expected right tail can select E.None. -/
def first := (TagCopies.sample .copyB).binding
def second := localCopy "k" 307 "B" 313
def third := localCopy "j" 322 "B" 328
def left := (useAt "k" 317).name
def right := Expr.mk (.block (.mk [third.stmt] (useAt "None" 332).name ⟨321,340⟩)) ⟨321,340⟩
def forward :=
  {Lexical.copyB with
    body :=
      .mk [first.stmt,second.stmt]
        (.mk (.binary .eq left right) ⟨317,340⟩) ⟨295,349⟩}
def head (rev : Bool) : Header := (Lexical.later.1,if rev then TagCopies.fn false else forward)
def graph (rev : Bool) := Lexical.replaceGuard (head rev).2

theorem shape (rev : Bool) : Shape (head rev) := by
  cases rev
  · refine ⟨rfl,_,left,right,_,_,rfl,.step first ⟨_,_,rfl,?_⟩ (.step second ⟨_,_,rfl,?_⟩
      (.done ⟨.direct ⟨_,_,rfl,?_⟩,.block (.step third ⟨_,_,rfl,?_⟩ (.done ⟨_,_,rfl,?_⟩))⟩))⟩
    all_goals intro x eq; cases eq; decide
  · open TagCopies in
      refine ⟨rfl,_,lhs,rhs false,_,_,rfl,.step outer ⟨_,_,rfl,?_⟩ (.done
        ⟨.block (.done ⟨_,_,rfl,?_⟩),.block (.step copy ⟨_,_,rfl,?_⟩ (.step shadow ⟨_,_,rfl,?_⟩
          (.done ⟨_,_,rfl,?_⟩)))⟩)⟩
    all_goals intro x eq; cases eq <;> decide

theorem planned (rev : Bool) :
    ∃ src ps, Valid (graph rev) "tiny" src ∧ Plan src.layout (head rev) ps := by
  have valid : ∃ src, Valid (graph rev) "tiny" src := by
    cases rev
    · simp only [← bounded_iff,← Option.isSome_iff_exists]
      decide +kernel
    · exact TagCopies.reverse_boundary.2.2.1
  obtain ⟨src,v⟩ := valid
  obtain ⟨ps,plan⟩ := derive (h := head rev) v (f := Lexical.withGuard (head rev).2)
    rfl (.tail _ (.tail _ (.head _))) (shape rev)
  exact ⟨src,ps,v,plan⟩

/-- The forward block needs the selected owner even with B and k in
scope. Both layouts have three slots and disagree on the None slot. -/
theorem selection :
    (bounded (graph false) "tiny").map (fun src =>
      let ρ := [("k",SortTy.tag "E"),("B",.tag "E")] ++ Sequential.locals (head false) []
      let check := fun w => (expr src.layout true 15 ρ false w right).map (·.ty)
      let slot := fun o => (src.layout.enums.lookup o).map (fun xs => (xs.length,xs.idxOf "None"))
      ((check (some (.tag "E")),check none,check (some (.tag "F"))),slot "E",slot "F")) =
      some ((some (.tag "E"),none,some (.tag "F")),some (3,0),some (3,1)) := by
  decide +kernel

theorem boundary :
    rhsFirst 15 left right = false ∧ rhsFirst 15 TagCopies.lhs (TagCopies.rhs false) = true ∧
    ¬ TagLet.Coverage (graph true) ∧ wellFormed (TagCopies.reversed true) = true ∧
    ¬ ∃ src, Valid (TagCopies.reversed true) "tiny" src :=
  ⟨rfl,TagCopies.reverse_boundary.1,TagCopies.reverse_boundary.2.2.2⟩

end Pipeline.Surface.Tr.Fragment.Witness.TypedCopies
