import Pipeline.Surface.Tr.FragmentSeqWitness

/-! # Experimental F0019 / #248, shadowing and scope exit in two predicates -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Scopes
open _root_.Surface Inventory LocalTail
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)

def initial : Sequential.Binding :=
  ⟨ident "x" 301,⟨301,302⟩,⟨301,302⟩,Numbers.count 303 ⟨303,306⟩ 307 ⟨303,312⟩,⟨297,313⟩⟩

def innerX : Sequential.Binding :=
  ⟨ident "x" 324,⟨324,325⟩,⟨324,325⟩,
   .mk (.binary .add (useAt "x" 326).name (.mk (.int 1) ⟨328,329⟩)) ⟨326,329⟩,⟨320,330⟩⟩

def outerY : Sequential.Binding :=
  ⟨ident "y" 317,⟨317,318⟩,⟨317,318⟩,
   .mk (.block (.mk [innerX.stmt] (useAt "x" 330).name ⟨319,332⟩)) ⟨319,332⟩,⟨313,333⟩⟩

def shadow : Sequential.Form :=
  ⟨initial,[outerY.stmt],
   .mk (.binary .lt (useAt "x" 333).name (useAt "y" 335).name) ⟨333,336⟩,⟨295,352⟩⟩

def innerU : Sequential.Binding :=
  ⟨ident "u" 401,⟨401,402⟩,⟨401,402⟩,.mk (.int 2) ⟨403,404⟩,⟨397,405⟩⟩

def outerT : Sequential.Binding :=
  ⟨ident "t" 394,⟨394,395⟩,⟨394,395⟩,
   .mk (.block (.mk [innerU.stmt] (useAt "u" 405).name ⟨396,407⟩)) ⟨396,407⟩,⟨390,408⟩⟩

def separate : Sequential.Form :=
  ⟨Seq.repeatZ.first,[outerT.stmt],
   .mk (.binary .eq (useAt "t" 408).name (useAt "z" 411).name) ⟨408,412⟩,⟨380,414⟩⟩

def chain : Writes :=
  ⟨[(⟨333,336⟩,.flag),(⟨335,336⟩,.number),(⟨333,334⟩,.number),(⟨319,332⟩,.number),
    (⟨330,331⟩,.number),(⟨326,329⟩,.number),(⟨328,329⟩,.number),(⟨326,327⟩,.number)],
   [(⟨335,336⟩,"y"),(⟨333,334⟩,"x"),(⟨330,331⟩,"x"),(⟨326,327⟩,"x")]⟩

def other : Writes :=
  ⟨[(⟨408,412⟩,.flag),(⟨411,412⟩,.number),(⟨408,409⟩,.number),
    (⟨396,407⟩,.number),(⟨405,406⟩,.number),(⟨403,404⟩,.number)],
   [(⟨411,412⟩,"z"),(⟨408,409⟩,"t"),(⟨405,406⟩,"u")]⟩

def start : TypeWrites := [(⟨303,312⟩,.number),(⟨303,306⟩,.state)]

theorem projection : GroupedOperand shadow.first.value start [] [(⟨303,306⟩,"arg")] 2 :=
  .plain (.field (Numbers.arg 303) _ _ _)

theorem dependency : Nested.Tree true ["x"] shadow.rest shadow.test chain 4 :=
  .inner outerY rfl
    (.step innerX (.head _) rfl (.pair _ (.inl rfl) rfl (.use (useAt "x" 326)) (.lit 1 _))
      (.value (.head _) rfl (.use (useAt "x" 330))))
    (.test (.head _) (.compare _ (.inl rfl) (.use (useAt "x" 333)) (.use (useAt "y" 335))))

theorem distinct : Nested.Tree true ["z"] separate.rest separate.test other 4 :=
  .inner outerT rfl
    (.step innerU (.head _) rfl (.lit 2 _) (.value (.head _) rfl (.use (useAt "u" 405))))
    (.test (.head _) (.compare _ (.inr ⟨rfl,.inl rfl⟩) (.use (useAt "t" 408)) (.use (useAt "z" 411))))

def first := chain.types ++ start
def second : TypeWrites := other.types ++ [(⟨388,389⟩,.number)]
def xs := chain.names ++ [(⟨303,306⟩,"arg")]
def ys := other.names

def allow := { Numbers.allow with body := shadow.body }
def safe := { Numbers.safe with body := separate.body, span := ⟨353,414⟩ }
def impl := { Numbers.impl with items := [allow,safe], span := ⟨255,416⟩ }

def spec : SpecItem := ⟨ident "pathfinder" 422, [
  .set (ident "next" 435) (ref "__law_advance" 442) ⟨435,456⟩,
  .set (ident "init" 457) (ref "__law_reset" 464) ⟨457,476⟩], ⟨417,478⟩⟩

def file : SourceFile := ⟨"nested.spock", some "nested", ⟨[
  .model Receiver.model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100, ty "Int" 107, ⟨100,110⟩⟩], [], ⟨87,112⟩⟩,
  .fn Mono.reset, .fn Mono.advance, .impl impl, .spec spec]⟩⟩

def graph : Graph := ⟨"nested.spock", ".", ["tiny"], [("tiny", none)], [file]⟩

private def secondBlock : _root_.Surface.Block → Bool
  | .mk (_ :: .let_ _ _ (.mk (.block _) _) _ :: _) _ _ => true
  | _ => false

private theorem plain (f : Sequential.Form) {w}
    (more : Sequential.More [f.first.binder.text] f.rest f.test w) :
    secondBlock f.body = false := by
  unfold Sequential.Form.body
  generalize f.rest = ss at more ⊢
  cases more with
  | done => rfl
  | step b _ _ tree =>
    unfold Sequential.Binding.stmt
    generalize b.value = e at tree ⊢
    cases tree <;> rfl

theorem outside : ¬ WithSeq (some impl.ty,allow) := by
  rintro (old | ⟨f,_,_,_,_,_,shape,_,more⟩)
  case inr =>
    have bad : true = false := (congrArg secondBlock shape).trans (plain f more)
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
    (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, WithNested h) ∧
    ¬ (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, WithSeq h) := by
  refine ⟨?_, ?_, fun old => outside (old file (.head _) _ (.tail _ (.tail _ (.head _))))⟩
  · simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  · intro f hf
    obtain rfl : f = file := List.mem_singleton.mp hf
    change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),(some impl.ty,allow),(some impl.ty,safe)] :
      List Header), WithNested h
    simp only [List.forall_mem_cons, List.not_mem_nil]
    exact ⟨.inl (.inl (.inl (.inl (.inl (.inl (.inl ⟨.binding Mono.binding rfl (sp := ⟨141,172⟩) rfl⟩)))))),
      .inl (.inl (.inl (.inl (.inl (.inl (.inl ⟨.copy Mono.copy Mono.param rfl (sp := ⟨211,254⟩) rfl⟩)))))),
      .inr ⟨shadow,_,_,_,_,_,_,rfl,projection,dependency⟩,
      .inr ⟨separate,_,_,_,_,_,_,rfl,Seq.one,distinct⟩,
      fun _ bad => bad.elim⟩

theorem recordings :
    ∃ last id, Front.run graph "tiny" = .ok last ∧ last.stateTy = some (.def_ id) ∧
      let a := NamedLt.bound (some impl.ty,allow) last
      let b := NamedLt.bound (some impl.ty,safe) last
      Mixed.Reads id a first ∧ Mixed.Names a xs ∧ Mixed.Reads id b second ∧ Mixed.Names b ys ∧
      a.tyAtRec a.unit ⟨320,330⟩ = none ∧ a.resAtRec a.unit ⟨324,325⟩ = none ∧
      b.resAtRec b.unit ⟨401,402⟩ = none := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := inputs
  have mem : (some impl.ty,allow) ∈ file.ast.items.flatMap headers := .tail _ (.tail _ (.head _))
  have mem' : (some impl.ty,safe) ∈ file.ast.items.flatMap headers := .tail _ (.tail _ (.tail _ (.head _)))
  obtain ⟨last,id,front,state,_,⟨hit,miss⟩,names,gap⟩ :=
    nested_reads shadow v (f := file) (.head _) forms mem rfl projection dependency
  obtain ⟨later,j,run,ty,_,⟨saved,_⟩,locals,skip⟩ :=
    nested_reads separate v (f := file) (.head _) forms mem' rfl Seq.one distinct
  rw [front] at run
  cases run
  rw [state] at ty
  cases ty
  refine ⟨last,id,front,state,hit,names,saved,locals,miss _ ?_ ?_,gap _ ?_ ?_,
    skip _ ?_ ?_⟩
  all_goals first
    | unfold Syntax.Inside; decide
    | simp [chain,other,start]

end Pipeline.Surface.Tr.Fragment.Witness.Scopes
