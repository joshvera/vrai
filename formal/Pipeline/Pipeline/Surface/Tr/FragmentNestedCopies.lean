import Pipeline.Surface.Tr.FragmentScopeTerms
import Pipeline.Surface.Tr.FragmentTypedChecked

/-! # Experimental F0019 / #248, nested copies and nominal shadowing -/

namespace Pipeline.Surface.Tr.Fragment.Witness.NestedCopies
open _root_.Surface Variant TypedChain
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)
open TypedCopies (first second third left)
open TagCopies (outer lhs copy shadow)

/-- The right tail still needs E after copying B to j and then j to z. -/
def fourth := Tags.Nested.localCopy "z" 332 "j" 338
def inner := Expr.mk (.block (.mk [fourth.stmt] (useAt "None" 341).name ⟨331,346⟩)) ⟨331,346⟩
def right := Expr.mk (.block (.mk [third.stmt] inner ⟨321,347⟩)) ⟨321,347⟩
def forward :=
  {Lexical.copyB with
    body := .mk [first.stmt,second.stmt]
      (.mk (.binary .eq left right) ⟨317,347⟩) ⟨295,349⟩}

/-- First copy E into k. Inside the next block None now denotes F.
Only the left sibling sees the outer None again. -/
def nested (bad : Bool) :=
  let e := (useAt (if bad then "None" else "k") 338).name
  Expr.mk (.block (.mk [shadow.stmt] e ⟨325,344⟩)) ⟨325,344⟩
def rhs (bad : Bool) :=
  Expr.mk (.block (.mk [copy.stmt] (nested bad) ⟨316,345⟩)) ⟨316,345⟩
def reversed (bad : Bool) :=
  {Lexical.copyB with
    body := .mk [outer.stmt]
      (.mk (.binary .eq lhs (rhs bad)) ⟨308,345⟩) ⟨295,349⟩}
def head (rev : Bool) : Header := (Lexical.later.1,if rev then reversed false else forward)
def graph (rev : Bool) := Lexical.replaceGuard (head rev).2

theorem shape (rev : Bool) : Scoped.Shape (head rev) := by
  cases rev
  · refine ⟨rfl,_,left,right,_,_,rfl,.step first ⟨_,_,rfl,?_⟩ (.step second ⟨_,_,rfl,?_⟩
      (.done ⟨Or.inl ⟨_,_,rfl,?_⟩,Or.inr ⟨_,_,_,_,rfl,.step third ⟨_,_,rfl,?_⟩
        (.done (Or.inr ⟨_,_,_,_,rfl,.step fourth ⟨_,_,rfl,?_⟩
          (.done (Or.inl ⟨_,_,rfl,?_⟩))⟩))⟩⟩))⟩
    all_goals intro x eq; cases eq; decide
  · refine ⟨rfl,_,lhs,rhs false,_,_,rfl,.step outer ⟨_,_,rfl,?_⟩ (.done
      ⟨Or.inr ⟨_,_,_,_,rfl,.done (Or.inl ⟨_,_,rfl,?_⟩)⟩,Or.inr ⟨_,_,_,_,rfl,
        .step copy ⟨_,_,rfl,?_⟩ (.done (Or.inr ⟨_,_,_,_,rfl,.step shadow ⟨_,_,rfl,?_⟩
          (.done (Or.inl ⟨_,_,rfl,?_⟩))⟩))⟩⟩)⟩
    all_goals intro x eq; cases eq <;> decide

theorem valid (rev : Bool) : ∃ src, Valid (graph rev) "tiny" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases rev <;> decide +kernel

theorem boundary :
    rhsFirst 15 left right = false ∧ rhsFirst 15 lhs (rhs false) = true ∧
    rhsFirst 15 lhs (rhs true) = true ∧ wellFormed (Lexical.replaceGuard (reversed true)) = true ∧
    ¬ ∃ src, Valid (Lexical.replaceGuard (reversed true)) "tiny" src := by
  refine ⟨rfl,rfl,rfl,by decide +kernel,?_⟩
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  decide +kernel

theorem coverage (rev : Bool) : Scoped.Coverage (graph rev) := by
  intro f mem
  change f ∈ [Lexical.withGuard (head rev).2] at mem
  obtain rfl := List.mem_singleton.mp mem
  change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),head rev,Lexical.later] : List Header), _
  simp only [List.forall_mem_cons,List.not_mem_nil]
  exact ⟨.inl (.inl (.inl ⟨.binding Mono.binding rfl (sp := ⟨141,172⟩) rfl⟩)),
    .inl (.inl (.inl ⟨.copy Mono.copy Mono.param rfl (sp := ⟨211,254⟩) rfl⟩)),
    .inr (shape rev),.inl (.inl (.inr ⟨rfl,rfl⟩)),fun _ bad => bad.elim⟩

theorem endpoint {h K ns ss e} (p : Prefix h K ns ss e) : ∃ ys, K ys e := by
  induction p with
  | done t => exact ⟨_,t⟩
  | step _ _ _ ih => exact ih

theorem gain : ¬ TypedChain.Coverage (graph true) := by
  intro covers
  have form := covers (Lexical.withGuard (reversed false)) (.head _) (head true)
    (.tail _ (.tail _ (.head _)))
  rcases form with old | ⟨_,ss,l,r,sp,p,body,prefixes⟩
  · rcases old with (prior | ⟨_,seen⟩) | ⟨_,u⟩
    · obtain ⟨t⟩ := prior
      cases t with
      | visit v =>
        cases v with
        | predicate _ shape _ => cases shape
        | receiver | parameter => contradiction
      | comparison _ shape =>
        obtain ⟨_,eq⟩ := shape.body
        cases eq
      | literal | binding | copy => contradiction
    · contradiction
    · have eq := u.body
      simp [head,reversed,TagLet.Copy.test,LocalRef.name,TagCopies.lhs] at eq
  cases body
  obtain ⟨_,_,side⟩ := endpoint prefixes
  cases side with
  | direct path => obtain ⟨_,_,eq,_⟩ := path; cases eq
  | block chain => obtain ⟨_,_,_,eq,_⟩ := endpoint chain; cases eq

end Pipeline.Surface.Tr.Fragment.Witness.NestedCopies
