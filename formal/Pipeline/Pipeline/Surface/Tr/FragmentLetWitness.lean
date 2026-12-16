import Pipeline.Surface.Tr.FragmentGroupWitness

/-! # Experimental F0019 / #248, local reads after shadowing and context reversal -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Lets
open _root_.Surface Inventory
open Numbers (arg count)

/-- The old arg is a state parameter. The new arg is an integer.
The occurrence in parentheses has a narrower path than its expression. -/
def shadow : IntLet :=
  ⟨ident "arg" 301,⟨301,304⟩,⟨301,304⟩,⟨297,326⟩,
    .mk (.binary .sub
      (.mk (.binary .sub (.mk (.int 12) ⟨307,309⟩)
        (count 312 ⟨312,315⟩ 316 ⟨312,321⟩)) ⟨307,321⟩)
      (.mk (.int 1) ⟨324,325⟩)) ⟨307,325⟩,
    ident "arg" 332,⟨332,335⟩,⟨331,336⟩,3,⟨327,328⟩,⟨327,336⟩,⟨295,352⟩,true,false⟩

def special : IntLet :=
  ⟨ident "None" 386,⟨386,390⟩,⟨386,390⟩,⟨382,395⟩,.mk (.int 0) ⟨393,394⟩,
    ident "None" 397,⟨397,401⟩,⟨396,402⟩,4,⟨406,407⟩,⟨396,407⟩,⟨380,411⟩,false,true⟩

def initial : TypeWrites :=
  [(⟨307,325⟩,.number),(⟨324,325⟩,.number),(⟨307,309⟩,.number),
   (⟨312,321⟩,.number),(⟨312,315⟩,.state)]

theorem difference : GroupedOperand shadow.value initial initial.tail [(⟨312,315⟩,"arg")] 4 :=
  .plain (.more _ (.inr rfl) rfl
    (.pair _ (.inr rfl) rfl (.lit 12 _) (.field (arg 312) _ _ _)) (.lit 1 _))

theorem zero : GroupedOperand special.value [(⟨393,394⟩,.number)] [] [] 1 :=
  .plain (.lit 0 _)

def first : TypeWrites :=
  [(⟨327,336⟩,.flag),(⟨327,328⟩,.number),(⟨331,336⟩,.number)] ++ initial
def second : TypeWrites :=
  [(⟨396,407⟩,.flag),(⟨396,402⟩,.number),(⟨406,407⟩,.number),(⟨393,394⟩,.number)]
def xs : LocalWrites := [(⟨332,335⟩,"arg"),(⟨312,315⟩,"arg")]
def ys : LocalWrites := [(⟨397,401⟩,"None")]

def allow := { Numbers.allow with body := shadow.body }
def safe := { Numbers.safe with body := special.body }
def impl := { Numbers.impl with items := [allow,safe] }

def file : SourceFile := ⟨"lets.spock", some "lets", ⟨[
  .model Receiver.model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100, ty "Int" 107, ⟨100,110⟩⟩], [], ⟨87,112⟩⟩,
  .fn Mono.reset, .fn Mono.advance, .impl impl, .spec Numbers.spec]⟩⟩

def graph : Graph := ⟨"lets.spock", ".", ["tiny"], [("tiny", none)], [file]⟩

theorem outside : ¬ WithGroups (some impl.ty,allow) := by
  intro prev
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
    (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, WithLets h) ∧
    ¬ (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, WithGroups h) := by
  refine ⟨?_, ?_, fun old => outside (old file (.head _) _ (.tail _ (.tail _ (.head _))))⟩
  · simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  · intro f hf
    obtain rfl : f = file := List.mem_singleton.mp hf
    change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),(some impl.ty,allow),(some impl.ty,safe)] :
      List Header), WithLets h
    simp only [List.forall_mem_cons, List.not_mem_nil]
    exact ⟨.inl (.inl (.inl (.inl ⟨.binding Mono.binding rfl (sp := ⟨141,172⟩) rfl⟩))),
      .inl (.inl (.inl (.inl ⟨.copy Mono.copy Mono.param rfl (sp := ⟨211,254⟩) rfl⟩))),
      .inr ⟨shadow,_,_,_,_,rfl,difference⟩, .inr ⟨special,_,_,_,_,rfl,zero⟩,
      fun _ bad => bad.elim⟩

theorem recordings :
    ∃ last id, Front.run graph "tiny" = .ok last ∧ last.stateTy = some (.def_ id) ∧
      let a := NamedLt.bound (some impl.ty,allow) last
      let b := NamedLt.bound (some impl.ty,safe) last
      Mixed.Reads id a first ∧ Mixed.Names a xs ∧ Mixed.Reads id b second ∧ Mixed.Names b ys ∧
      a.tyAtRec a.unit ⟨307,321⟩ = none ∧ a.resAtRec a.unit ⟨331,336⟩ = none ∧
      b.resAtRec b.unit ⟨396,402⟩ = none := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := inputs
  have mem : (some impl.ty,allow) ∈ file.ast.items.flatMap headers := .tail _ (.tail _ (.head _))
  have mem' : (some impl.ty,safe) ∈ file.ast.items.flatMap headers := .tail _ (.tail _ (.tail _ (.head _)))
  obtain ⟨last,id,front,state,_,⟨hit,miss⟩,names,gap⟩ := let_reads shadow v (f := file) (.head _) forms mem
    rfl difference
  obtain ⟨other,j,run,ty,_,⟨saved,_⟩,locals,skip⟩ := let_reads special v (f := file) (.head _) forms mem'
    rfl zero
  rw [front] at run
  cases run
  rw [state] at ty
  cases ty
  refine ⟨last,id,front,state,hit,names,saved,locals,miss _ ?_ ?_,gap _ ?_ ?_,
    skip _ ?_ ?_⟩
  all_goals first
    | unfold Syntax.Inside; decide
    | simp [IntLet.marks,IntLet.names,IntLet.pair,shadow,special,initial,ident]

end Pipeline.Surface.Tr.Fragment.Witness.Lets
