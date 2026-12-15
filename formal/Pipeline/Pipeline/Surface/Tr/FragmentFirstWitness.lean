import Pipeline.Surface.Tr.FragmentNestedWitness

/-! # Experimental F0019 / #248, nested first values with and without a state read -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Initial
open _root_.Surface Inventory LocalTail
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)

def innerX : Sequential.Binding :=
  ⟨ident "x" 315,⟨315,316⟩,⟨315,316⟩,Numbers.count 317 ⟨317,320⟩ 321 ⟨317,326⟩,⟨311,327⟩⟩

def innerY : Sequential.Binding :=
  ⟨ident "y" 308,⟨308,309⟩,⟨308,309⟩,
   .mk (.block (.mk [innerX.stmt] (useAt "x" 327).name ⟨310,329⟩)) ⟨310,329⟩,⟨304,330⟩⟩

def outerX : Sequential.Binding :=
  ⟨ident "x" 301,⟨301,302⟩,⟨301,302⟩,
   .mk (.block (.mk [innerY.stmt] (useAt "y" 330).name ⟨303,332⟩)) ⟨303,332⟩,⟨297,333⟩⟩

def nextZ : Sequential.Binding :=
  ⟨ident "z" 337,⟨337,338⟩,⟨337,338⟩,
   .mk (.binary .add (useAt "x" 339).name (.mk (.int 1) ⟨341,342⟩)) ⟨339,342⟩,⟨333,343⟩⟩

def shadow : Sequential.Form :=
  ⟨outerX,[nextZ.stmt],
   .mk (.binary .lt (useAt "x" 343).name (useAt "z" 345).name) ⟨343,346⟩,⟨295,352⟩⟩

def innerU : Sequential.Binding :=
  ⟨ident "u" 393,⟨393,394⟩,⟨393,394⟩,.mk (.int 2) ⟨395,396⟩,⟨389,397⟩⟩

def outerT : Sequential.Binding :=
  ⟨ident "t" 386,⟨386,387⟩,⟨386,387⟩,
   .mk (.block (.mk [innerU.stmt] (useAt "u" 397).name ⟨388,399⟩)) ⟨388,399⟩,⟨382,400⟩⟩

def one : Sequential.Binding :=
  ⟨ident "z" 404,⟨404,405⟩,⟨404,405⟩,.mk (.int 1) ⟨406,407⟩,⟨400,408⟩⟩

def separate : Sequential.Form :=
  ⟨outerT,[one.stmt],
   .mk (.binary .eq (useAt "t" 408).name (useAt "z" 411).name) ⟨408,412⟩,⟨380,414⟩⟩

def start : Writes :=
  ⟨[(⟨303,332⟩,.number),(⟨330,331⟩,.number),(⟨310,329⟩,.number),
    (⟨327,328⟩,.number),(⟨317,326⟩,.number),(⟨317,320⟩,.state)],
   [(⟨330,331⟩,"y"),(⟨327,328⟩,"x"),(⟨317,320⟩,"arg")]⟩

def chain : Writes :=
  ⟨[(⟨343,346⟩,.flag),(⟨345,346⟩,.number),(⟨343,344⟩,.number),
    (⟨339,342⟩,.number),(⟨341,342⟩,.number),(⟨339,340⟩,.number)],
   [(⟨345,346⟩,"z"),(⟨343,344⟩,"x"),(⟨339,340⟩,"x")]⟩

def literal : Writes :=
  ⟨[(⟨388,399⟩,.number),(⟨397,398⟩,.number),(⟨395,396⟩,.number)],[(⟨397,398⟩,"u")]⟩

def other : Writes :=
  ⟨[(⟨408,412⟩,.flag),(⟨411,412⟩,.number),(⟨408,409⟩,.number),(⟨406,407⟩,.number)],
   [(⟨411,412⟩,"z"),(⟨408,409⟩,"t")]⟩

theorem projection : First.Tree shadow.first.value start 6 :=
  .block innerY _ _
    (.block innerX _ _
      (.base (.plain (.field (Numbers.arg 317) _ _ _)))
      (.value (.head _) rfl (.use (useAt "x" 327))))
    (.value (.head _) rfl (.use (useAt "y" 330)))

theorem dependency : Nested.Tree true ["x"] shadow.rest shadow.test chain 1 :=
  .step nextZ (.head _) rfl (.pair _ (.inl rfl) rfl (.use (useAt "x" 339)) (.lit 1 _))
    (.test (.head _) (.compare _ (.inl rfl) (.use (useAt "x" 343)) (.use (useAt "z" 345))))

theorem constant : First.Tree separate.first.value literal 3 :=
  .block innerU _ _ (.base (.plain (.lit 2 _))) (.value (.head _) rfl (.use (useAt "u" 397)))

theorem distinct : Nested.Tree true ["t"] separate.rest separate.test other 1 :=
  .step one (.head _) rfl (.lit 1 _)
    (.test (.head _) (.compare _ (.inr ⟨rfl,.inr rfl⟩) (.use (useAt "t" 408)) (.use (useAt "z" 411))))

def first := chain.types ++ start.types
def second := other.types ++ literal.types
def xs := chain.names ++ start.names
def ys := other.names ++ literal.names

def allow := { Scopes.allow with body := shadow.body }
def safe := { Scopes.safe with body := separate.body }
def impl := { Scopes.impl with items := [allow,safe] }

def file : SourceFile := ⟨"first.spock", some "first", ⟨[
  .model Receiver.model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100, ty "Int" 107, ⟨100,110⟩⟩], [], ⟨87,112⟩⟩,
  .fn Mono.reset, .fn Mono.advance, .impl impl, .spec Scopes.spec]⟩⟩

def graph : Graph := ⟨"first.spock", ".", ["tiny"], [("tiny", none)], [file]⟩

private def starts : _root_.Surface.Block → Bool
  | .mk (.let_ _ _ (.mk (.block (.mk (_ :: _) _ _)) _) _ :: _) _ _ => true
  | _ => false

private theorem plain (f : Sequential.Form) {ps qs xs n}
    (tree : GroupedOperand f.first.value ps qs xs n) : starts f.body = false := by
  unfold Sequential.Form.body Sequential.Binding.stmt
  generalize f.first.value = e at tree ⊢
  cases tree with
  | plain old => cases old <;> rfl
  | _ => rfl

theorem outside : ¬ WithNested (some impl.ty,allow) := by
  rintro ((old | ⟨f,_,_,_,_,_,shape,tree,_⟩) | ⟨f,_,_,_,_,_,_,shape,tree,_⟩)
  case inr | inl.inr =>
    have bad : true = false := (congrArg starts shape).trans (plain f tree)
    contradiction
  rcases old with ((prev | ⟨r,_,_,_,_,shape,_⟩) | ⟨r,_,_,_,_,_,_,shape,_⟩)
  case inr =>
    have bad : (2 : Nat) = 1 := congrArg (fun | .mk ss _ _ => ss.length) shape
    contradiction
  case inl.inr =>
    have bad : (2 : Nat) = 1 := congrArg (fun | .mk ss _ _ => ss.length) shape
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
    (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, WithFirst h) ∧
    ¬ (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, WithNested h) := by
  refine ⟨?_, ?_, fun old => outside (old file (.head _) _ (.tail _ (.tail _ (.head _))))⟩
  · simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  · intro f hf
    obtain rfl : f = file := List.mem_singleton.mp hf
    change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),(some impl.ty,allow),(some impl.ty,safe)] :
      List Header), WithFirst h
    simp only [List.forall_mem_cons, List.not_mem_nil]
    exact ⟨.inl (.inl (.inl (.inl (.inl (.inl (.inl ⟨.binding Mono.binding rfl (sp := ⟨141,172⟩) rfl⟩)))))),
      .inl (.inl (.inl (.inl (.inl (.inl (.inl ⟨.copy Mono.copy Mono.param rfl (sp := ⟨211,254⟩) rfl⟩)))))),
      .inr ⟨shadow,_,_,_,_,rfl,projection,dependency⟩,
      .inr ⟨separate,_,_,_,_,rfl,constant,distinct⟩,
      fun _ bad => bad.elim⟩

theorem recordings :
    ∃ last id, Front.run graph "tiny" = .ok last ∧ last.stateTy = some (.def_ id) ∧
      let a := NamedLt.bound (some impl.ty,allow) last
      let b := NamedLt.bound (some impl.ty,safe) last
      Mixed.Reads id a first ∧ Mixed.Names a xs ∧ Mixed.Reads id b second ∧ Mixed.Names b ys ∧
      a.tyAtRec a.unit ⟨304,330⟩ = none ∧ a.resAtRec a.unit ⟨315,316⟩ = none ∧
      b.resAtRec b.unit ⟨393,394⟩ = none := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := inputs
  have mem : (some impl.ty,allow) ∈ file.ast.items.flatMap headers := .tail _ (.tail _ (.head _))
  have mem' : (some impl.ty,safe) ∈ file.ast.items.flatMap headers := .tail _ (.tail _ (.tail _ (.head _)))
  obtain ⟨last,id,front,state,_,⟨hit,miss⟩,names,gap⟩ :=
    first_reads shadow v (f := file) (.head _) forms mem rfl projection dependency
  obtain ⟨later,j,run,ty,_,⟨saved,_⟩,locals,skip⟩ :=
    first_reads separate v (f := file) (.head _) forms mem' rfl constant distinct
  rw [front] at run
  cases run
  rw [state] at ty
  cases ty
  refine ⟨last,id,front,state,hit,names,saved,locals,miss _ ?_ ?_,gap _ ?_ ?_,
    skip _ ?_ ?_⟩
  all_goals first
    | unfold Syntax.Inside; decide
    | simp [chain,other,start,literal]

end Pipeline.Surface.Tr.Fragment.Witness.Initial
