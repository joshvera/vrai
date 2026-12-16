import Pipeline.Surface.Tr.FragmentBranchOrder

/-! # Experimental F0019 / #248, nearest sort and nominal owner after mixed shadowing -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Interleave
open _root_.Surface Variant TypedChain
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)
open TagCopies (outer)

/-- An integer named n is visible to the operand when declared outside,
and local to the operand otherwise. -/
def number : Sequential.Binding :=
  ⟨ident "n" 308,⟨308,309⟩,⟨308,309⟩,.mk (.int 0) ⟨310,311⟩,⟨307,312⟩⟩

def bind (x : String) (lo : Nat) (e : SExpr) : Sequential.Binding :=
  let p := Span.mk lo (lo+x.utf8ByteSize)
  ⟨ident x lo,p,p,e,⟨lo,e.sp.hi⟩⟩

def recover := bind "n" 322 (useAt "None" 324).name
def relay := bind "j" 315 (useAt "n" 317).name
def left : SExpr :=
  .mk (.block (.mk [number.stmt,relay.stmt,recover.stmt] (useAt "n" 330).name
    ⟨307,333⟩)) ⟨307,333⟩

def grouped := Initializers.group 312 318 (useAt "None" 313).name
def capture := bind "x" 320 (useAt "None" 321).name
def shadow := bind "None" 325 (useAt "n" 329).name
def copy := bind "j" 330 (useAt "None" 331).name
def other := bind "f" 335 (.mk (.path ⟨[ident "F" 337,ident "X" 340],⟨337,341⟩⟩) ⟨337,341⟩)

def right (result : String) : SExpr :=
  .mk (.block (.mk [capture.stmt,shadow.stmt,copy.stmt,other.stmt]
    (useAt result 343).name ⟨319,347⟩)) ⟨319,347⟩

def reverseFn (result : String) :=
  {Lexical.copyB with
    body := .mk [outer.stmt,number.stmt]
      (.mk (.binary .eq grouped (right result)) ⟨312,347⟩) ⟨295,349⟩}

def fn (rev : Bool) := if rev then reverseFn "x" else
  {Lexical.copyB with
    body := .mk [outer.stmt]
      (.mk (.binary .eq left (useAt "None" 335).name) ⟨307,341⟩) ⟨295,349⟩}

def head (rev : Bool) : Header := (Lexical.later.1,fn rev)
def graph (rev : Bool) := Lexical.replaceGuard (fn rev)

theorem shape (rev : Bool) : Branch.Interleaved (head rev) := by
  cases rev
  · refine ⟨rfl,_,_,_,_,_,rfl,.step outer (Or.inl ⟨_,_,rfl,?_⟩) (.done
      ⟨Or.inr ⟨_,_,_,_,rfl,.number number (.inl ⟨_,_,rfl⟩)
        (.number relay (.inr ⟨useAt "n" 317,rfl,rfl⟩) (.step recover (Or.inl ⟨_,_,rfl,?_⟩)
          (.done (Or.inl ⟨_,_,rfl,?_⟩))))⟩,Or.inl ⟨_,_,rfl,?_⟩⟩)⟩
    all_goals intro x eq; cases eq <;> exact .inl rfl
  · refine ⟨rfl,_,_,_,_,_,rfl,.step outer (Or.inl ⟨_,_,rfl,?_⟩)
      (.number number (.inl ⟨_,_,rfl⟩) (.done
        ⟨Or.inr ⟨_,_,_,_,rfl,.done (Or.inl ⟨_,_,rfl,?_⟩)⟩,
          Or.inr ⟨_,_,_,_,rfl,.step capture (Or.inl ⟨_,_,rfl,?_⟩)
            (.number shadow (.inr ⟨useAt "n" 329,rfl,rfl⟩)
              (.number copy (.inr ⟨useAt "None" 331,rfl,rfl⟩)
                (.step other (Or.inl ⟨_,_,rfl,?_⟩) (.done (Or.inl ⟨_,_,rfl,?_⟩)))))⟩⟩))⟩
    all_goals intro x eq; cases eq <;> exact .inl rfl

theorem valid (rev : Bool) : ∃ src, Valid (graph rev) "tiny" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases rev <;> decide +kernel

theorem boundary :
    rhsFirst 15 left (useAt "None" 335).name = false ∧ rhsFirst 15 grouped (right "x") = true ∧
    rhsFirst 15 grouped (right "f") = true ∧
    wellFormed (Lexical.replaceGuard (reverseFn "f")) = true ∧
    ¬ ∃ src, Valid (Lexical.replaceGuard (reverseFn "f")) "tiny" src := by
  refine ⟨rfl,rfl,rfl,by decide +kernel,?_⟩
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  decide +kernel

theorem wrong_sort : wellFormed (Lexical.replaceGuard (reverseFn "j")) = true ∧
    ¬ ∃ src, Valid (Lexical.replaceGuard (reverseFn "j")) "tiny" src := by
  refine ⟨by decide +kernel,?_⟩
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  decide +kernel

theorem coverage (rev : Bool) : Branch.MixedCoverage (graph rev) := by
  intro f mem
  change f ∈ [Lexical.withGuard (head rev).2] at mem
  obtain rfl := List.mem_singleton.mp mem
  change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),head rev,Lexical.later] : List Header), _
  simp only [List.forall_mem_cons,List.not_mem_nil]
  exact ⟨.inl (.inl (.inl (.inl (.inl ⟨.binding Mono.binding rfl (sp := ⟨141,172⟩) rfl⟩)))),
    .inl (.inl (.inl (.inl (.inl ⟨.copy Mono.copy Mono.param rfl (sp := ⟨211,254⟩) rfl⟩)))),
    .inr (shape rev),.inl (.inl (.inl (.inl (.inr ⟨rfl,rfl⟩)))),fun _ bad => bad.elim⟩

theorem prefix_tail {h K ns ss e} (b : Sequential.Binding)
    (p : Prefix h K ns (b.stmt :: ss) e) : Prefix h K (b.binder.text :: ns) ss e := by
  generalize eq : b.stmt :: ss = stmts at p
  cases p with
  | done => contradiction
  | step a path rest => cases b; cases a; cases eq; exact rest

theorem split {I K ns ss e} (b : Sequential.Binding)
    (p : Branch.Steps I K ns (b.stmt :: ss) e) :
    I ns b.value ∧ Branch.Steps I K (b.binder.text :: ns) ss e := by
  generalize eq : b.stmt :: ss = stmts at p
  cases p with
  | done => contradiction
  | step a path rest => cases b; cases a; cases eq; exact ⟨path,rest⟩

theorem not_number {h d ns} : ¬ Branch.Form h (d+1) ns number.value := by
  rintro (⟨_,_,bad,_⟩ | ⟨_,_,_,_,bad,_⟩) <;> cases bad

theorem outside (rev : Bool) : ¬ Branch.Covered (head rev) := by
  rintro ((old | ⟨_,ss,l,r,sp,p,body,paths⟩) | ⟨_,ss,l,r,sp,p,body,steps⟩)
  · rcases old with (prior | ⟨_,seen⟩) | ⟨_,u⟩
    · obtain ⟨t⟩ := prior
      cases t with
      | visit v =>
        cases v with
        | predicate _ shape nest => cases rev <;> cases shape
        | receiver | parameter => cases rev <;> contradiction
      | comparison _ shape =>
        obtain ⟨_,eq⟩ := shape.body
        cases rev <;> cases eq
      | literal | binding | copy => cases rev <;> contradiction
    · cases rev <;> contradiction
    · have eq := u.body
      cases rev <;> simp [head,fn,reverseFn,TagLet.Copy.test,LocalRef.name,left] at eq
  · cases rev <;> cases body
    · obtain ⟨_,lhs,_⟩ := NestedCopies.endpoint paths
      rcases lhs with ⟨_,_,bad,_⟩ | ⟨_,_,_,_,eq,inner⟩
      · cases bad
      cases eq
      obtain ⟨_,_,bad,_⟩ := Initializers.path_first number inner
      cases bad
    obtain ⟨_,_,bad,_⟩ := Initializers.path_first number (prefix_tail outer paths)
    cases bad
  cases rev <;> cases body
  · have endpt := (split outer steps).2
    cases endpt with
    | done t =>
      rcases t.1 with ⟨_,_,bad,_⟩ | ⟨_,_,_,_,eq,inner⟩
      · cases bad
      cases eq
      exact not_number (split number inner).1
  exact not_number (split number (split outer steps).2).1

theorem gain (rev : Bool) : ¬ Branch.Coverage (graph rev) :=
  fun covers => outside rev (covers _ (.head _) (head rev) (.tail _ (.tail _ (.head _))))

end Pipeline.Surface.Tr.Fragment.Witness.Interleave
