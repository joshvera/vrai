import Pipeline.Surface.Tr.FragmentIntScopeOrder

/-! # Experimental F0019 / #248, a variant prefix under an integer result -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Derived
open _root_.Surface Variant TypedChain
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)
open Interleave (bind)

/-- The inner None is a local of type F. Its scope ends before the
equality selects E for the ambiguous constructor in the other block. -/
def shadow := bind "None" 307
  (.mk (.path ⟨[ident "F" 312,ident "X" 315],⟨312,316⟩⟩) ⟨312,316⟩)
def relay := bind "z" 316 (useAt "None" 317).name
def number := bind "n" 305
  (.mk (.block (.mk [shadow.stmt,relay.stmt] (.mk (.int 7) ⟨322,323⟩) ⟨306,324⟩)) ⟨306,324⟩)
def reuse := bind "j" 325 (useAt "n" 326).name
def sibling := bind "m" 335 (useAt "n" 336).name
def first := bind "y" 296 (.mk (.int 0) ⟨297,298⟩)

def anchor (rev : Bool) : SExpr :=
  let p : Span := ⟨if rev then 304 else 324,333⟩
  let ss := if rev then [number.stmt,reuse.stmt] else [reuse.stmt]
  .mk (.block (.mk ss
    (.mk (.path ⟨[ident "E" 328,ident "B" 331],⟨328,332⟩⟩) ⟨328,332⟩) p)) p

def selected (e : SExpr) : SExpr :=
  .mk (.block (.mk [sibling.stmt] e ⟨334,347⟩)) ⟨334,347⟩

def grouped := Initializers.group 298 304 (useAt "None" 299).name
def bare := (useAt "None" 338).name

def forward (e : SExpr) :=
  {Lexical.copyB with
    body := .mk [number.stmt]
      (.mk (.binary .eq (anchor false) (selected e)) ⟨324,347⟩) ⟨295,349⟩}
def fn (rev : Bool) := if rev then
  {Lexical.copyB with
    body := .mk [first.stmt]
      (.mk (.binary .eq grouped (anchor true)) ⟨298,333⟩) ⟨295,349⟩}
  else forward bare

def head (rev : Bool) : Header := (Lexical.later.1,fn rev)
def graph (rev : Bool) := Lexical.replaceGuard (fn rev)

theorem shape (rev : Bool) : Branch.recognized (head rev) = true := by
  cases rev <;> decide +kernel

theorem valid (rev : Bool) : ∃ src, Valid (graph rev) "tiny" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases rev <;> decide +kernel

theorem selection (rev : Bool) :
    rhsFirst 15 (anchor false) (selected bare) = false ∧ rhsFirst 15 grouped (anchor true) = true ∧
    (bounded (graph rev) "tiny").map (fun src =>
      let e := if rev then grouped else selected bare
      let env := ((if rev then "y" else "n"),SortTy.int) :: Sequential.locals (head rev) []
      let infer := fun ns want => (expr src.layout true 15 ns false want e).map (·.ty)
      (infer env (some (.tag "E")),infer env none,infer (("None",.tag "F")::env) (some (.tag "E")))) =
      some (some (.tag "E"),none,some (.tag "F")) := by
  cases rev <;> decide +kernel

def conflict := forward (.mk (.path ⟨[ident "F" 337,ident "None" 340],⟨337,344⟩⟩) ⟨337,344⟩)

theorem boundary :
    Branch.recognized (Lexical.first .boundB) = false ∧
    Branch.recognized (Lexical.later.1,conflict) = true ∧
    wellFormed (Lexical.replaceGuard conflict) = true ∧
    ¬ ∃ src, Valid (Lexical.replaceGuard conflict) "tiny" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  decide +kernel

theorem coverage (rev : Bool) : Branch.StructuralCoverage (graph rev) := by
  intro f mem
  change f ∈ [Lexical.withGuard (head rev).2] at mem
  obtain rfl := List.mem_singleton.mp mem
  change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),head rev,Lexical.later] : List Header), _
  simp only [List.forall_mem_cons,List.not_mem_nil]
  exact ⟨.inl (.inl (.inl (.inl (.inl ⟨.binding Mono.binding rfl (sp := ⟨141,172⟩) rfl⟩)))),
    .inl (.inl (.inl (.inl (.inl ⟨.copy Mono.copy Mono.param rfl (sp := ⟨211,254⟩) rfl⟩)))),
    .inr (shape rev),.inl (.inl (.inl (.inl (.inr ⟨rfl,rfl⟩)))),fun _ bad => bad.elim⟩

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
      cases rev <;> simp [head,fn,forward,anchor,TagLet.Copy.test,LocalRef.name] at eq
  · cases rev <;> cases body
    · obtain ⟨_,_,bad,_⟩ := Initializers.path_first number paths
      cases bad
    obtain ⟨_,_,bad,_⟩ := Initializers.path_first first paths
    cases bad
  cases rev <;> cases body
  · rcases (Interleave.split number steps).1 with ⟨_,_,bad,_⟩ | ⟨_,_,_,_,eq,inner⟩
    · cases bad
    cases eq
    have last := (Interleave.split relay (Interleave.split shadow inner).2).2
    cases last with
    | done t => rcases t with ⟨_,_,bad,_⟩ | ⟨_,_,_,_,bad,_⟩ <;> cases bad
  rcases (Interleave.split first steps).1 with ⟨_,_,bad,_⟩ | ⟨_,_,_,_,bad,_⟩ <;> cases bad

theorem first_kind {N I K ns ss e} (b : Sequential.Binding)
    (c : Branch.Series N I K ns (b.stmt :: ss) e) : N ns b.value ∨ I ns b.value := by
  generalize eq : b.stmt :: ss = stmts at c
  cases c with
  | done => contradiction
  | step a init _ => cases b; cases a; cases eq; exact .inr init
  | number a init _ => cases b; cases a; cases eq; exact .inl init

/-- Its integer result excludes the old variant alternative. Its
qualified initializer is impossible in the old all-integer prefix. -/
theorem excluded {ns h d} :
    ¬ (Branch.Numeric ns number.value ∨ Branch.Side Branch.Numeric h (d+2) ns number.value) := by
  rintro (num | side)
  · unfold number Interleave.bind at num
    dsimp only at num
    cases num with
    | atom b => rcases b with ⟨_,_,bad⟩ | ⟨_,bad,_⟩ <;> cases bad
    | block body =>
      have bad := (first_kind shadow body).resolve_right id
      have hit := bad.classified (h := h)
      unfold Branch.Classified shadow Interleave.bind at hit
      dsimp only at hit
      rw [Branch.classify] at hit
      cases hit
  rcases side with ⟨_,_,bad,_⟩ | ⟨_,_,_,_,eq,code⟩
  · cases bad
  cases eq
  obtain ⟨_,tail⟩ := IntScope.last_site code
  rcases tail with ⟨_,_,bad,_⟩ | ⟨_,_,_,_,bad,_⟩ <;> cases bad

theorem gain (rev : Bool) : ¬ Branch.BlockCoverage (graph rev) := by
  intro old
  obtain ⟨_,ss,l,r,sp,p,body,code⟩ :=
    (old _ (.head _) (head rev) (.tail _ (.tail _ (.head _)))).resolve_left (outside rev)
  cases rev <;> cases body
  · exact excluded (d := 14) (h := head false) (first_kind number code)
  obtain ⟨_,_,side⟩ := IntScope.last_site code
  rcases side with ⟨_,_,bad,_⟩ | ⟨_,_,_,_,eq,inner⟩
  · cases bad
  cases eq
  exact excluded (d := 12) (h := head true) (first_kind number inner)

end Pipeline.Surface.Tr.Fragment.Witness.Derived
