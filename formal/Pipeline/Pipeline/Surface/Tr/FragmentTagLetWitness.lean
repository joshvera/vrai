import Pipeline.Surface.Tr.FragmentTagLetVisit
import Pipeline.Surface.Tr.FragmentClassifyWitness

/-! # Experimental F0019 / #248, constructor initializers and lexical copies -/

namespace Pipeline.Surface.Tr.Fragment.Witness.TagCopies
open _root_.Surface Variant
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)

inductive Sample where
  | copyB | qualified | nested

def ctor (p : Nat) : SExpr :=
  .mk (.path ⟨[ident "E" p,ident "B" (p+3)],⟨p,p+4⟩⟩) ⟨p,p+4⟩

/-- The inner B is an integer. The qualified path bypasses it.
Both occurrences of None in the comparison are local. -/
def nested : SExpr :=
  let b : Sequential.Binding := ⟨ident "B" 312,⟨312,313⟩,⟨312,313⟩,.mk (.int 0) ⟨314,315⟩,⟨308,316⟩⟩
  .mk (.block (.mk [b.stmt] (ctor 317) ⟨307,322⟩)) ⟨307,322⟩

def sample : Sample → TagLet.Copy
  | .copyB => ⟨{Lexical.bindB with value := (useAt "B" 304).name},
      useAt "B" 307,useAt "B" 312,⟨307,344⟩,⟨295,349⟩⟩
  | .qualified => ⟨⟨ident "k" 300,⟨300,301⟩,⟨300,301⟩,ctor 302,⟨296,307⟩⟩,
      useAt "k" 309,useAt "k" 314,⟨309,344⟩,⟨295,349⟩⟩
  | .nested => ⟨⟨ident "None" 300,⟨300,304⟩,⟨300,304⟩,nested,⟨296,323⟩⟩,
      useAt "None" 325,useAt "None" 333,⟨325,344⟩,⟨295,349⟩⟩

def guardFn (u : Sample) :=
  let c := sample u
  {Lexical.copyB with body := .mk [c.binding.stmt] c.test c.outer}

def first (u : Sample) : Header := (Lexical.later.1,guardFn u)
def file (u : Sample) := Lexical.withGuard (guardFn u)
def graph (u : Sample) := Lexical.replaceGuard (guardFn u)

theorem copyB : graph .copyB = Lexical.replaceGuard Lexical.copyB := rfl

theorem valid (u : Sample) : ∃ src, Valid (graph u) "tiny" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases u <;> decide +kernel

theorem shape (u : Sample) : TagLet.Shape (first u) (sample u) := by
  cases u <;> exact ⟨rfl,rfl,rfl,rfl,rfl,by intro bad; contradiction⟩

theorem gain (u : Sample) : TagLet.Coverage (graph u) ∧ ¬ Classify.Coverage (graph u) := by
  constructor
  · intro f mem
    change f ∈ [file u] at mem
    obtain rfl := List.mem_singleton.mp mem
    change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),first u,Lexical.later] : List Header), _
    simp only [List.forall_mem_cons,List.not_mem_nil]
    exact ⟨.inl (.inl ⟨.binding Mono.binding rfl (sp := ⟨141,172⟩) rfl⟩),
      .inl (.inl ⟨.copy Mono.copy Mono.param rfl (sp := ⟨211,254⟩) rfl⟩),
      .inr ⟨_,shape u⟩,.inl (.inr ⟨rfl,rfl⟩),fun _ bad => bad.elim⟩
  intro old
  exact (shape u).excludes (old (file u) (.head _) (first u) (.tail _ (.tail _ (.head _))))

theorem later (u : Sample) {src} (v : Valid (graph u) "tiny" src) :
    Classify.site src.layout Lexical.later =
      some ("E",Tags.Nested.left true,Tags.Nested.right true) := by
  have tag : (bounded (graph u) "tiny").map (fun src =>
      anchor src.layout Lexical.later ["x"] 15 (Tags.Nested.left true) (Tags.Nested.right true)) =
      some (some (.tag "E")) := by cases u <;> decide +kernel
  rw [bounded_iff.mpr v,Option.map_some,Option.some.injEq] at tag
  change (match anchor src.layout Lexical.later ["x"] 15 (Tags.Nested.left true) (Tags.Nested.right true) with
    | some (.tag owner) => some (owner,Tags.Nested.left true,Tags.Nested.right true)
    | _ => none) = _
  rw [tag]

def ambiguous :=
  let c := sample .copyB
  let b := {c.binding with value := (useAt "None" 302).name,span := ⟨296,307⟩}
  Lexical.replaceGuard {Lexical.copyB with body := .mk [b.stmt] c.test c.outer}

/-- Local uses cannot supply an expectation backwards to an initializer. -/
theorem refused : wellFormed ambiguous = true ∧ ¬ ∃ src, Valid ambiguous "tiny" src := by
  refine ⟨by decide +kernel,?_⟩
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  decide +kernel

/-- A right-first operand copies the outer None, then shadows it with
a different enum of the same width. The final name selects E or F. -/
def outer : Sequential.Binding :=
  ⟨ident "None" 297,⟨297,301⟩,⟨297,301⟩,ctor 302,⟨296,307⟩⟩
def lhs : SExpr := Expr.mk (.block (.mk [] (useAt "None" 309).name ⟨308,314⟩)) ⟨308,314⟩
def copy : Sequential.Binding :=
  ⟨ident "k" 318,⟨318,319⟩,⟨318,319⟩,(useAt "None" 320).name,⟨317,325⟩⟩
def other : SExpr := Expr.mk (.path ⟨[ident "F" 331,ident "X" 334],⟨331,335⟩⟩) ⟨331,335⟩
def shadow : Sequential.Binding :=
  ⟨ident "None" 326,⟨326,330⟩,⟨326,330⟩,other,⟨325,336⟩⟩
def rhs (bad : Bool) :=
  let e := (useAt (if bad then "None" else "k") 338).name
  Expr.mk (.block (.mk [copy.stmt,shadow.stmt] e ⟨316,345⟩)) ⟨316,345⟩
def fn (bad : Bool) :=
  {Lexical.copyB with body := .mk [outer.stmt] (.mk (.binary .eq lhs (rhs bad)) ⟨308,345⟩) ⟨295,349⟩}
def reversed (bad : Bool) := Lexical.replaceGuard (fn bad)

theorem reverse_boundary :
    rhsFirst 15 lhs (rhs false) = true ∧ rhsFirst 15 lhs (rhs true) = true ∧
    (∃ src, Valid (reversed false) "tiny" src) ∧ ¬ TagLet.Coverage (reversed false) ∧
    wellFormed (reversed true) = true ∧ ¬ ∃ src, Valid (reversed true) "tiny" src := by
  refine ⟨rfl,rfl,?_,?_,by decide +kernel,?_⟩
  · simp only [← bounded_iff,← Option.isSome_iff_exists]
    decide +kernel
  · intro covers
    have form := covers (Lexical.withGuard (fn false)) (.head _) (Lexical.later.1,fn false)
      (.tail _ (.tail _ (.head _)))
    rcases form with (old | ⟨_,seen⟩) | ⟨_,u⟩
    · obtain ⟨t⟩ := old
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
      simp [fn,TagLet.Copy.test,LocalRef.name,lhs] at eq
  · simp only [← bounded_iff,← Option.isSome_iff_exists]
    decide +kernel

end Pipeline.Surface.Tr.Fragment.Witness.TagCopies
