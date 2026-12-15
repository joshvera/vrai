import Pipeline.Surface.Tr.FragmentBranchTerms
import Pipeline.Surface.Tr.FragmentNestedCopies

/-! # Experimental F0019 / #248, block initializers and a nominal falsifier -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Initializers
open _root_.Surface Variant TypedChain
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)
open TagCopies (outer lhs shadow ctor)

inductive Site where
  | outerLet | sideLet | reverse

def group (lo hi : Nat) (e : SExpr) : SExpr :=
  .mk (.block (.mk [] e ⟨lo,hi⟩)) ⟨lo,hi⟩

def key : Sequential.Binding :=
  ⟨ident "k" 298,⟨298,299⟩,⟨298,299⟩,group 300 311 (group 301 310 (ctor 303)),⟨297,313⟩⟩
def aliasK := Tags.Nested.localCopy "j" 314 "k" 321
def blockKey : SExpr :=
  .mk (.block (.mk [key.stmt] (useAt "k" 321).name ⟨296,324⟩)) ⟨296,324⟩
def nonePath := (useAt "None" 333).name

/-- Copy the outer None before rebinding it to F.X. The return determines
whether k belongs to E or F. Both enums have three slots. -/
def capture : Sequential.Binding :=
  ⟨ident "x" 320,⟨320,321⟩,⟨320,321⟩,(useAt "None" 321).name,⟨320,325⟩⟩
def nested (bad : Bool) : SExpr :=
  let e := (useAt (if bad then "None" else "x") 337).name
  .mk (.block (.mk [capture.stmt,shadow.stmt] e ⟨319,342⟩)) ⟨319,342⟩
def innerKey (bad : Bool) : Sequential.Binding :=
  ⟨ident "k" 317,⟨317,318⟩,⟨317,318⟩,nested bad,⟨316,343⟩⟩
def rhs (bad : Bool) : SExpr :=
  .mk (.block (.mk [(innerKey bad).stmt] (useAt "k" 344).name ⟨315,347⟩)) ⟨315,347⟩
def reversed (bad : Bool) :=
  {Lexical.copyB with
    body := .mk [outer.stmt] (.mk (.binary .eq lhs (rhs bad)) ⟨308,347⟩) ⟨295,349⟩}

def fn : Site → _root_.Surface.FnItem
  | .outerLet => {Lexical.copyB with
      body := .mk [key.stmt,aliasK.stmt] (.mk (.binary .eq (useAt "j" 326).name nonePath)
        ⟨326,341⟩) ⟨295,349⟩}
  | .sideLet => {Lexical.copyB with
      body := .mk [] (.mk (.binary .eq blockKey nonePath) ⟨296,341⟩) ⟨295,349⟩}
  | .reverse => reversed false

def head (site : Site) : Header := (Lexical.later.1,fn site)
def graph (site : Site) := Lexical.replaceGuard (fn site)

theorem key_form (h : Header) (d : Nat) : Branch.Form h (d+3) [] key.value := by
  refine Or.inr ⟨_,_,_,_,rfl,.done (Or.inr ⟨_,_,_,_,rfl,.done (Or.inl ⟨_,_,rfl,?_⟩)⟩)⟩
  intro x eq
  cases eq

theorem shape (site : Site) : Branch.Shape (head site) := by
  cases site with
  | outerLet =>
    refine ⟨rfl,_,_,_,_,_,rfl,.step key (key_form _ 13)
      (.step aliasK (Or.inl ⟨_,_,rfl,?_⟩) (.done
        ⟨Or.inl ⟨_,_,rfl,?_⟩,Or.inl ⟨_,_,rfl,?_⟩⟩))⟩
    all_goals intro x eq; cases eq <;> decide
  | sideLet =>
    refine ⟨rfl,_,_,_,_,_,rfl,.done
      ⟨Or.inr ⟨_,_,_,_,rfl,.step key (key_form _ 11)
        (.done (Or.inl ⟨_,_,rfl,?_⟩))⟩,Or.inl ⟨_,_,rfl,?_⟩⟩⟩
    all_goals intro x eq; cases eq <;> decide
  | reverse =>
    refine ⟨rfl,_,_,_,_,_,rfl,.step outer (Or.inl ⟨_,_,rfl,?_⟩) (.done
      ⟨Or.inr ⟨_,_,_,_,rfl,.done (Or.inl ⟨_,_,rfl,?_⟩)⟩,Or.inr ⟨_,_,_,_,rfl,
        .step (innerKey false) (Or.inr ⟨_,_,_,_,rfl,
          .step capture (Or.inl ⟨_,_,rfl,?_⟩) (.step shadow (Or.inl ⟨_,_,rfl,?_⟩)
            (.done (Or.inl ⟨_,_,rfl,?_⟩)))⟩) (.done (Or.inl ⟨_,_,rfl,?_⟩))⟩⟩)⟩
    all_goals intro x eq; cases eq <;> decide

theorem valid (site : Site) : ∃ src, Valid (graph site) "tiny" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases site <;> decide +kernel

theorem boundary :
    rhsFirst 15 blockKey nonePath = false ∧ rhsFirst 15 lhs (rhs false) = true ∧
    rhsFirst 15 lhs (rhs true) = true ∧ wellFormed (Lexical.replaceGuard (reversed true)) = true ∧
    ¬ ∃ src, Valid (Lexical.replaceGuard (reversed true)) "tiny" src := by
  refine ⟨rfl,rfl,rfl,by decide +kernel,?_⟩
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  decide +kernel

theorem coverage (site : Site) : Branch.Coverage (graph site) := by
  intro f mem
  change f ∈ [Lexical.withGuard (head site).2] at mem
  obtain rfl := List.mem_singleton.mp mem
  change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),head site,Lexical.later] : List Header), _
  simp only [List.forall_mem_cons,List.not_mem_nil]
  exact ⟨.inl (.inl (.inl (.inl ⟨.binding Mono.binding rfl (sp := ⟨141,172⟩) rfl⟩))),
    .inl (.inl (.inl (.inl ⟨.copy Mono.copy Mono.param rfl (sp := ⟨211,254⟩) rfl⟩))),
    .inr (shape site),.inl (.inl (.inl (.inr ⟨rfl,rfl⟩))),fun _ bad => bad.elim⟩

theorem path_first {h K ns ss e} (b : Sequential.Binding)
    (p : Prefix h K ns (b.stmt :: ss) e) : PathEnd h ns b.value := by
  generalize eq : b.stmt :: ss = stmts at p
  cases p with
  | done => contradiction
  | step a path rest => cases b; cases a; cases eq; exact path

theorem outside (site : Site) : ¬ Branch.Prior (head site) := by
  rintro (old | ⟨_,ss,l,r,sp,p,body,prefixes⟩)
  · rcases old with (prior | ⟨_,seen⟩) | ⟨_,u⟩
    · obtain ⟨t⟩ := prior
      cases t with
      | visit v =>
        cases v with
        | predicate _ shape nest => cases site <;> cases shape; cases nest
        | receiver | parameter => cases site <;> contradiction
      | comparison _ shape =>
        obtain ⟨_,eq⟩ := shape.body
        cases site <;> cases eq
      | literal | binding | copy => cases site <;> contradiction
    · cases site <;> contradiction
    · have eq := u.body
      cases site <;> simp [head,fn,reversed,TagLet.Copy.test,LocalRef.name,TagCopies.lhs] at eq
  cases site with
  | outerLet =>
    cases body
    obtain ⟨_,_,eq,_⟩ := path_first key prefixes
    cases eq
  | sideLet =>
    cases body
    obtain ⟨_,left,_⟩ := NestedCopies.endpoint prefixes
    rcases left with ⟨_,_,eq,_⟩ | ⟨_,_,_,_,eq,inner⟩
    · cases eq
    cases eq
    obtain ⟨_,_,bad,_⟩ := path_first key inner
    cases bad
  | reverse =>
    cases body
    obtain ⟨_,_,right⟩ := NestedCopies.endpoint prefixes
    rcases right with ⟨_,_,eq,_⟩ | ⟨_,_,_,_,eq,inner⟩
    · cases eq
    cases eq
    obtain ⟨_,_,bad,_⟩ := path_first (innerKey false) inner
    cases bad

theorem gain (site : Site) : ¬ Scoped.Coverage (graph site) :=
  fun covers => outside site (covers _ (.head _) (head site) (.tail _ (.tail _ (.head _))))

end Pipeline.Surface.Tr.Fragment.Witness.Initializers
