import Pipeline.Surface.Tr.FragmentLetWitness

/-! # Experimental F0019 / #248, repeated local uses and reversed visits -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Tails
open _root_.Surface Inventory LocalTail
open Numbers (arg count)

def a : LocalRef := ⟨ident "arg" 322,⟨322,325⟩,⟨322,325⟩⟩
def b : LocalRef := ⟨ident "arg" 329,⟨329,332⟩,⟨328,333⟩⟩
def c : LocalRef := ⟨ident "arg" 336,⟨336,339⟩,⟨336,339⟩⟩

def shadow : Form :=
  ⟨ident "arg" 301,⟨301,304⟩,⟨301,304⟩,⟨297,317⟩, count 307 ⟨307,310⟩ 311 ⟨307,316⟩,
   .mk (.binary .lt
     (.mk (.binary .sub
       (.mk (.binary .sub (.mk (.int 9) ⟨318,319⟩) a.name) ⟨318,325⟩) b.name) ⟨318,333⟩)
     (.mk (.binary .add c.name (.mk (.int 1) ⟨342,343⟩)) ⟨336,343⟩)) ⟨318,343⟩,⟨295,352⟩⟩

def specialRef (p : Nat) : LocalRef := ⟨ident "None" p,⟨p,p+4⟩,⟨p,p+4⟩⟩

def special : Form :=
  ⟨ident "None" 386,⟨386,390⟩,⟨386,390⟩,⟨382,393⟩,.mk (.int 0) ⟨391,392⟩,
   .mk (.binary .eq (specialRef 393).name
     (.mk (.binary .add (specialRef 399).name (specialRef 404).name) ⟨399,408⟩))
       ⟨393,408⟩,⟨380,411⟩⟩

def initial : TypeWrites := [(⟨307,316⟩,.number),(⟨307,310⟩,.state)]

theorem projection : GroupedOperand shadow.value initial [] [(⟨307,310⟩,"arg")] 2 :=
  .plain (.field (arg 307) _ _ _)

theorem zero : GroupedOperand special.value [(⟨391,392⟩,.number)] [] [] 1 := .plain (.lit 0 _)

/-- Reverse order. The flattened difference checks arg before 9,
omits the first subtraction node and visits the parenthesized arg next. -/
def chain : Writes :=
  ⟨[(⟨318,343⟩,.flag),(⟨336,343⟩,.number),(⟨342,343⟩,.number),(⟨336,339⟩,.number),
    (⟨318,333⟩,.number),(⟨328,333⟩,.number),(⟨318,319⟩,.number),(⟨322,325⟩,.number)],
   [(⟨336,339⟩,"arg"),(⟨329,332⟩,"arg"),(⟨322,325⟩,"arg")]⟩

/-- The outer equality defers its left path to the sum on the right.
Both inner paths need context, so the sum checks them left first. -/
def reversed : Writes :=
  ⟨[(⟨393,408⟩,.flag),(⟨393,397⟩,.number),(⟨399,408⟩,.number),
    (⟨404,408⟩,.number),(⟨399,403⟩,.number)],
   [(⟨393,397⟩,"None"),(⟨404,408⟩,"None"),(⟨399,403⟩,"None")]⟩

/-- No literal is needed when the binder itself anchors equality. -/
theorem bare : Test shadow.binder.text (.mk (.binary .eq a.name c.name) ⟨322,339⟩)
    ⟨[(⟨322,339⟩,.flag),(⟨336,339⟩,.number),(⟨322,325⟩,.number)],
      [(⟨336,339⟩,"arg"),(⟨322,325⟩,"arg")]⟩ 2 :=
  .compare _ (.inr ⟨rfl,.inl rfl⟩) (.use a) (.use c)

theorem difference : Test shadow.binder.text shadow.test chain 4 :=
  .compare _ (.inl rfl)
    (.more _ (.inr rfl) rfl (.pair _ (.inr rfl) rfl (.lit 9 _) (.use a)) (.use b))
    (.pair _ (.inl rfl) rfl (.use c) (.lit 1 _))

theorem sum : Test special.binder.text special.test reversed 3 :=
  .compare _ (.inr ⟨rfl,.inr rfl⟩) (.use (specialRef 393))
    (.pair _ (.inl rfl) rfl (.use (specialRef 399)) (.use (specialRef 404)))

def first := chain.types ++ initial
def second : TypeWrites := reversed.types ++ [(⟨391,392⟩,.number)]
def xs := chain.names ++ [(⟨307,310⟩,"arg")]
def ys := reversed.names

def allow := { Numbers.allow with body := shadow.body }
def safe := { Numbers.safe with body := special.body }
def impl := { Numbers.impl with items := [allow,safe] }

def file : SourceFile := ⟨"tails.spock", some "tails", ⟨[
  .model Receiver.model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100, ty "Int" 107, ⟨100,110⟩⟩], [], ⟨87,112⟩⟩,
  .fn Mono.reset, .fn Mono.advance, .impl impl, .spec Numbers.spec]⟩⟩

def graph : Graph := ⟨"tails.spock", ".", ["tiny"], [("tiny", none)], [file]⟩

theorem outside : ¬ WithLets (some impl.ty,allow) := by
  rintro (prev | ⟨r,_,_,_,_,shape,_⟩)
  case inr =>
    unfold IntLet.body IntLet.test at shape
    split at shape <;> injection shape with _ test <;> injection test with kind <;>
      injection kind with _ lhs <;> cases lhs
  rcases prev with (((old | ⟨r,_,body⟩) | ⟨e,ps,qs,n,outer,shape,tree⟩) | ⟨e,ps,qs,xs,n,outer,shape,tree⟩)
  · obtain ⟨c⟩ := old
    cases c with
    | literal _ act | binding _ act | copy _ _ act => cases act
    | comparison _ shape => obtain ⟨_,eq⟩ := shape.body; cases eq
    | visit v =>
      cases v with
      | receiver act | parameter act => cases act
      | predicate _ shape nest => cases nest <;> cases shape
  · cases body
  · cases shape
  · cases shape

theorem inputs :
    (∃ src, Valid graph "tiny" src) ∧
    (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, WithTails h) ∧
    ¬ (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, WithLets h) := by
  refine ⟨?_, ?_, fun old => outside (old file (.head _) _ (.tail _ (.tail _ (.head _))))⟩
  · simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  · intro f hf
    obtain rfl : f = file := List.mem_singleton.mp hf
    change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),(some impl.ty,allow),(some impl.ty,safe)] :
      List Header), WithTails h
    simp only [List.forall_mem_cons, List.not_mem_nil]
    exact ⟨.inl (.inl (.inl (.inl (.inl ⟨.binding Mono.binding rfl (sp := ⟨141,172⟩) rfl⟩)))),
      .inl (.inl (.inl (.inl (.inl ⟨.copy Mono.copy Mono.param rfl (sp := ⟨211,254⟩) rfl⟩)))),
      .inr ⟨shadow,_,_,_,_,_,_,rfl,projection,difference⟩, .inr ⟨special,_,_,_,_,_,_,rfl,zero,sum⟩,
      fun _ bad => bad.elim⟩

theorem recordings :
    ∃ last id, Front.run graph "tiny" = .ok last ∧ last.stateTy = some (.def_ id) ∧
      let a := NamedLt.bound (some impl.ty,allow) last
      let b := NamedLt.bound (some impl.ty,safe) last
      Mixed.Reads id a first ∧ Mixed.Names a xs ∧ Mixed.Reads id b second ∧ Mixed.Names b ys ∧
      a.tyAtRec a.unit ⟨318,325⟩ = none ∧ a.resAtRec a.unit ⟨328,333⟩ = none ∧
      b.resAtRec b.unit ⟨386,390⟩ = none := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := inputs
  have mem : (some impl.ty,allow) ∈ file.ast.items.flatMap headers := .tail _ (.tail _ (.head _))
  have mem' : (some impl.ty,safe) ∈ file.ast.items.flatMap headers := .tail _ (.tail _ (.tail _ (.head _)))
  obtain ⟨last,id,front,state,_,⟨hit,miss⟩,names,gap⟩ :=
    tail_reads shadow v (f := file) (.head _) forms mem rfl projection difference
  obtain ⟨other,j,run,ty,_,⟨saved,_⟩,locals,skip⟩ :=
    tail_reads special v (f := file) (.head _) forms mem' rfl zero sum
  rw [front] at run
  cases run
  rw [state] at ty
  cases ty
  refine ⟨last,id,front,state,hit,names,saved,locals,miss _ ?_ ?_,gap _ ?_ ?_,
    skip _ ?_ ?_⟩
  all_goals first
    | unfold Syntax.Inside; decide
    | simp [chain,reversed,initial]

end Pipeline.Surface.Tr.Fragment.Witness.Tails
