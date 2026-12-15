import Pipeline.Surface.Tr.FragmentInterleaveOrder

/-! # Experimental F0019 / #248, integer groups and scoped shadowing -/

namespace Pipeline.Surface.Tr.Fragment.Witness.IntScope
open _root_.Surface Variant TypedChain
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)
open TagCopies (outer)
open Initializers (group)
open Interleave (number grouped)

/-- The forward case adds just an empty integer group at the top level.
In the right-first case the only new site is inside the right operand. -/
def seven := Interleave.bind "n" 307 (group 308 312 (.mk (.int 7) ⟨310,311⟩))
def shadow := Interleave.bind "None" 322 (group 326 329 (useAt "n" 327).name)
def relay := Interleave.bind "z" 329 (useAt "None" 330).name
def inner := Interleave.bind "j" 320
  (.mk (.block (.mk [shadow.stmt,relay.stmt] (.mk (.int 7) ⟨334,335⟩) ⟨321,336⟩)) ⟨321,336⟩)
def reuse := Interleave.bind "k" 336 (useAt "j" 337).name

def right (name : String) : SExpr :=
  .mk (.block (.mk [inner.stmt,reuse.stmt] (useAt name 339).name ⟨319,347⟩)) ⟨319,347⟩

def reverseFn (name : String) :=
  {Lexical.copyB with
    body := .mk [outer.stmt,number.stmt]
      (.mk (.binary .eq grouped (right name)) ⟨312,347⟩) ⟨295,349⟩}

def fn (rev : Bool) := if rev then reverseFn "None" else
  {Lexical.copyB with
    body := .mk [outer.stmt,seven.stmt]
      (.mk (.binary .eq (useAt "None" 313).name (useAt "None" 339).name) ⟨312,347⟩) ⟨295,349⟩}

def head (rev : Bool) : Header := (Lexical.later.1,fn rev)
def graph (rev : Bool) := Lexical.replaceGuard (fn rev)

theorem shape (rev : Bool) : Branch.BlockShape (head rev) := by
  cases rev
  · refine ⟨rfl,_,_,_,_,_,rfl,.step outer (Or.inl ⟨_,_,rfl,?_⟩)
      (.number seven (.block (.done (.atom (.inl ⟨_,_,rfl⟩))))
        (.done ⟨Or.inl ⟨_,_,rfl,?_⟩,Or.inl ⟨_,_,rfl,?_⟩⟩))⟩
    all_goals intro x eq; cases eq <;> exact .inl rfl
  · refine ⟨rfl,_,_,_,_,_,rfl,.step outer (Or.inl ⟨_,_,rfl,?_⟩)
      (.number number (.atom (.inl ⟨_,_,rfl⟩)) (.done
        ⟨Or.inr ⟨_,_,_,_,rfl,.done (Or.inl ⟨_,_,rfl,?_⟩)⟩,
          Or.inr ⟨_,_,_,_,rfl,.number inner (.block
            (.number shadow (.block (.done (.atom (.inr ⟨useAt "n" 327,rfl,rfl⟩))))
              (.number relay (.atom (.inr ⟨useAt "None" 330,rfl,rfl⟩))
                (.done (.atom (.inl ⟨_,_,rfl⟩))))))
            (.number reuse (.atom (.inr ⟨useAt "j" 337,rfl,rfl⟩))
              (.done (Or.inl ⟨_,_,rfl,?_⟩)))⟩⟩))⟩
    all_goals intro x eq; cases eq <;> exact .inl rfl

theorem valid (rev : Bool) : ∃ src, Valid (graph rev) "tiny" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases rev <;> decide +kernel

theorem flags :
    Branch.flag .int seven.value = some 7 ∧ Branch.flag .int shadow.value = none ∧
    Branch.flag .int inner.value = none := ⟨rfl,rfl,rfl⟩

theorem boundary :
    rhsFirst 15 (useAt "None" 313).name (useAt "None" 339).name = false ∧
    rhsFirst 15 grouped (right "None") = true ∧ rhsFirst 15 grouped (right "k") = true ∧
    wellFormed (Lexical.replaceGuard (reverseFn "k")) = true ∧
    ¬ ∃ src, Valid (Lexical.replaceGuard (reverseFn "k")) "tiny" src := by
  refine ⟨rfl,rfl,rfl,by decide +kernel,?_⟩
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  decide +kernel

theorem coverage (rev : Bool) : Branch.BlockCoverage (graph rev) := by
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
      cases rev <;> simp [head,fn,reverseFn,TagLet.Copy.test,LocalRef.name] at eq
  · cases rev <;> cases body
    · obtain ⟨_,_,bad,_⟩ := Initializers.path_first seven (Interleave.prefix_tail outer paths)
      cases bad
    obtain ⟨_,_,bad,_⟩ := Initializers.path_first number (Interleave.prefix_tail outer paths)
    cases bad
  cases rev <;> cases body
  · have x := (Interleave.split seven (Interleave.split outer steps).2).1
    rcases x with ⟨_,_,bad,_⟩ | ⟨_,_,_,_,eq,inside⟩
    · cases bad
    cases eq
    cases inside with
    | done t => rcases t with ⟨_,_,bad,_⟩ | ⟨_,_,_,_,bad,_⟩ <;> cases bad
  exact Interleave.not_number (Interleave.split number (Interleave.split outer steps).2).1

theorem last_site {N A K ns ss e} (c : Branch.Series N A K ns ss e) : ∃ ys, K ys e := by
  induction c with
  | done t => exact ⟨_,t⟩
  | step _ _ _ ih | number _ _ _ ih => exact ih

theorem no_group {h d ns K ss e v sp zs p q} (b : Sequential.Binding)
    (block : b.value = .mk (.block (.mk zs (.mk (.int v) sp) p)) q)
    (code : Branch.Code (Branch.Allowed h (d+2)) K ns (b.stmt :: ss) e) : False := by
  generalize eq : b.stmt :: ss = stmts at code
  cases code with
  | done => contradiction
  | step a shape _ =>
    cases b; cases a; cases eq
    rw [block] at shape
    rcases shape with ⟨_,_,bad,_⟩ | ⟨_,_,_,_,eq,inner⟩
    · cases bad
    cases eq
    obtain ⟨_,tail⟩ := last_site inner
    rcases tail with ⟨_,_,bad,_⟩ | ⟨_,_,_,_,bad,_⟩ <;> cases bad
  | number a init _ =>
    cases b; cases a; cases eq
    rw [block] at init
    rcases init with ⟨_,_,bad⟩ | ⟨_,bad,_⟩ <;> cases bad

theorem gain (rev : Bool) : ¬ Branch.MixedCoverage (graph rev) := by
  intro old
  obtain ⟨_,ss,l,r,sp,p,body,code⟩ :=
    (old _ (.head _) (head rev) (.tail _ (.tail _ (.head _)))).resolve_left (outside rev)
  cases rev <;> cases body
  · generalize eq : outer.stmt :: [seven.stmt] = stmts at code
    cases code with
    | done => contradiction
    | step a _ rest | number a _ rest =>
      rw [← (List.cons.inj eq).2] at rest
      exact no_group (h := head false) (d := 14) seven rfl rest
  obtain ⟨_,_,side⟩ := last_site code
  rcases side with ⟨_,_,bad,_⟩ | ⟨_,_,_,_,eq,innerCode⟩
  · cases bad
  cases eq
  exact no_group (h := head true) (d := 12) inner rfl innerCode

end Pipeline.Surface.Tr.Fragment.Witness.IntScope
