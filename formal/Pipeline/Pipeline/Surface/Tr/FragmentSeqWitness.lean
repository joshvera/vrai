import Pipeline.Surface.Tr.FragmentTailWitness

/-! # Experimental F0019 / #248, copying and shadowing in the same block -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Seq
open _root_.Surface Inventory LocalTail

def useAt (x : String) (p : Nat) : LocalRef :=
  ⟨ident x p,⟨p,p+x.utf8ByteSize⟩,⟨p,p+x.utf8ByteSize⟩⟩

def initial : Sequential.Binding :=
  ⟨ident "arg" 301,⟨301,304⟩,⟨301,304⟩,Tails.shadow.value,⟨297,317⟩⟩

def copy : Sequential.Binding :=
  ⟨ident "y" 322,⟨322,323⟩,⟨322,323⟩,(useAt "arg" 324).name,⟨318,328⟩⟩

def again : Sequential.Binding :=
  ⟨ident "arg" 333,⟨333,336⟩,⟨333,336⟩,
    .mk (.binary .sub (useAt "y" 337).name (useAt "arg" 339).name) ⟨337,342⟩,⟨329,343⟩⟩

def shadow : Sequential.Form :=
  ⟨initial,[copy.stmt,again.stmt],
    .mk (.binary .lt (useAt "arg" 344).name (useAt "y" 348).name) ⟨344,349⟩,⟨295,352⟩⟩

def increment : Sequential.Binding :=
  ⟨ident "z" 394,⟨394,395⟩,⟨394,395⟩,
    .mk (.binary .add (useAt "z" 396).name (.mk (.int 1) ⟨398,399⟩)) ⟨396,399⟩,⟨390,400⟩⟩

def repeatZ : Sequential.Form :=
  ⟨⟨ident "z" 386,⟨386,387⟩,⟨386,387⟩,.mk (.int 1) ⟨388,389⟩,⟨382,390⟩⟩,[increment.stmt],
    .mk (.binary .eq (useAt "z" 400).name (.mk (.int 2) ⟨403,404⟩)) ⟨400,404⟩,⟨380,411⟩⟩

def chain : Writes :=
  ⟨[(⟨344,349⟩,.flag),(⟨348,349⟩,.number),(⟨344,347⟩,.number),
    (⟨337,342⟩,.number),(⟨339,342⟩,.number),(⟨337,338⟩,.number),(⟨324,327⟩,.number)],
   [(⟨348,349⟩,"y"),(⟨344,347⟩,"arg"),(⟨339,342⟩,"arg"),(⟨337,338⟩,"y"),(⟨324,327⟩,"arg")]⟩

def added : Writes :=
  ⟨[(⟨400,404⟩,.flag),(⟨403,404⟩,.number),(⟨400,401⟩,.number),
    (⟨396,399⟩,.number),(⟨398,399⟩,.number),(⟨396,397⟩,.number)],
   [(⟨400,401⟩,"z"),(⟨396,397⟩,"z")]⟩

theorem dependency : Sequential.More ["arg"] shadow.rest shadow.test chain :=
  .step copy (.head _) rfl (.use (useAt "arg" 324))
    (.step again (.head _) rfl
      (.pair _ (.inr rfl) rfl (.use (useAt "y" 337)) (.use (useAt "arg" 339)))
      (.done (.head _) (.compare _ (.inl rfl) (.use (useAt "arg" 344)) (.use (useAt "y" 348)))))

theorem one : GroupedOperand repeatZ.first.value [(⟨388,389⟩,.number)] [] [] 1 := .plain (.lit 1 _)

theorem rebinding : Sequential.More ["z"] repeatZ.rest repeatZ.test added :=
  .step increment (.head _) rfl (.pair _ (.inl rfl) rfl (.use (useAt "z" 396)) (.lit 1 _))
    (.done (.head _) (.compare _ (.inr ⟨rfl,.inl rfl⟩) (.use (useAt "z" 400)) (.lit 2 _)))

def first := chain.types ++ Tails.initial
def second : TypeWrites := added.types ++ [(⟨388,389⟩,.number)]
def xs := chain.names ++ [(⟨307,310⟩,"arg")]
def ys := added.names

def allow := { Numbers.allow with body := shadow.body }
def safe := { Numbers.safe with body := repeatZ.body }
def impl := { Numbers.impl with items := [allow,safe] }

def file : SourceFile := ⟨"seq.spock", some "seq", ⟨[
  .model Receiver.model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100, ty "Int" 107, ⟨100,110⟩⟩], [], ⟨87,112⟩⟩,
  .fn Mono.reset, .fn Mono.advance, .impl impl, .spec Numbers.spec]⟩⟩

def graph : Graph := ⟨"seq.spock", ".", ["tiny"], [("tiny", none)], [file]⟩

theorem outside : ¬ WithTails (some impl.ty,allow) := by
  rintro ((prev | ⟨r,_,_,_,_,shape,_⟩) | ⟨r,_,_,_,_,_,_,shape,_⟩)
  case inr =>
    have bad : (3 : Nat) = 1 := congrArg (fun | .mk ss _ _ => ss.length) shape
    contradiction
  case inl.inr =>
    have bad : (3 : Nat) = 1 := congrArg (fun | .mk ss _ _ => ss.length) shape
    contradiction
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
    (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, WithSeq h) ∧
    ¬ (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, WithTails h) := by
  refine ⟨?_, ?_, fun old => outside (old file (.head _) _ (.tail _ (.tail _ (.head _))))⟩
  · simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  · intro f hf
    obtain rfl : f = file := List.mem_singleton.mp hf
    change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),(some impl.ty,allow),(some impl.ty,safe)] :
      List Header), WithSeq h
    simp only [List.forall_mem_cons, List.not_mem_nil]
    exact ⟨.inl (.inl (.inl (.inl (.inl (.inl ⟨.binding Mono.binding rfl (sp := ⟨141,172⟩) rfl⟩))))),
      .inl (.inl (.inl (.inl (.inl (.inl ⟨.copy Mono.copy Mono.param rfl (sp := ⟨211,254⟩) rfl⟩))))),
      .inr ⟨shadow,_,_,_,_,_,rfl,Tails.projection,dependency⟩, .inr ⟨repeatZ,_,_,_,_,_,rfl,one,rebinding⟩,
      fun _ bad => bad.elim⟩

theorem recordings :
    ∃ last id, Front.run graph "tiny" = .ok last ∧ last.stateTy = some (.def_ id) ∧
      let a := NamedLt.bound (some impl.ty,allow) last
      let b := NamedLt.bound (some impl.ty,safe) last
      Mixed.Reads id a first ∧ Mixed.Names a xs ∧ Mixed.Reads id b second ∧ Mixed.Names b ys ∧
      a.tyAtRec a.unit ⟨329,343⟩ = none ∧ a.resAtRec a.unit ⟨333,336⟩ = none ∧
      b.resAtRec b.unit ⟨394,395⟩ = none := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := inputs
  have mem : (some impl.ty,allow) ∈ file.ast.items.flatMap headers := .tail _ (.tail _ (.head _))
  have mem' : (some impl.ty,safe) ∈ file.ast.items.flatMap headers := .tail _ (.tail _ (.tail _ (.head _)))
  obtain ⟨last,id,front,state,_,⟨hit,miss⟩,names,gap⟩ :=
    seq_reads shadow v (f := file) (.head _) forms mem rfl Tails.projection dependency
  obtain ⟨other,j,run,ty,_,⟨saved,_⟩,locals,skip⟩ :=
    seq_reads repeatZ v (f := file) (.head _) forms mem' rfl one rebinding
  rw [front] at run
  cases run
  rw [state] at ty
  cases ty
  refine ⟨last,id,front,state,hit,names,saved,locals,miss _ ?_ ?_,gap _ ?_ ?_,
    skip _ ?_ ?_⟩
  all_goals first
    | unfold Syntax.Inside; decide
    | simp [chain,added,Tails.initial]

end Pipeline.Surface.Tr.Fragment.Witness.Seq
