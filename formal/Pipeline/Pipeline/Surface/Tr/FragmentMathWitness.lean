import Pipeline.Surface.Tr.FragmentFirstWitness

/-! # Experimental F0019 / #248, nonempty operands on two flattened chains -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Chains
open _root_.Surface Inventory LocalTail
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)

def innerY : Sequential.Binding :=
  ⟨ident "y" 318,⟨318,319⟩,⟨318,319⟩,.mk (.int 1) ⟨320,321⟩,⟨314,322⟩⟩

def innerZ : Sequential.Binding :=
  ⟨ident "z" 330,⟨330,331⟩,⟨330,331⟩,.mk (.int 2) ⟨332,333⟩,⟨326,334⟩⟩

def localValue (b : Sequential.Binding) (p : Nat) (sp : Span) : SExpr :=
  .mk (.block (.mk [b.stmt] (useAt b.binder.text p).name sp)) sp

def outerX : Sequential.Binding :=
  ⟨ident "x" 301,⟨301,302⟩,⟨301,302⟩,
   .mk (.binary .sub
     (.mk (.binary .sub (Numbers.count 303 ⟨303,306⟩ 307 ⟨303,312⟩)
       (localValue innerY 322 ⟨313,324⟩)) ⟨303,324⟩)
     (localValue innerZ 334 ⟨325,336⟩)) ⟨303,336⟩,⟨297,337⟩⟩

def nextK : Sequential.Binding :=
  ⟨ident "k" 341,⟨341,342⟩,⟨341,342⟩,.mk (.int 1) ⟨343,344⟩,⟨337,345⟩⟩

def minus : Sequential.Form :=
  ⟨outerX,[nextK.stmt],
   .mk (.binary .lt (useAt "x" 345).name (useAt "k" 347).name) ⟨345,348⟩,⟨295,352⟩⟩

def innerU : Sequential.Binding :=
  ⟨ident "u" 395,⟨395,396⟩,⟨395,396⟩,.mk (.int 2) ⟨397,398⟩,⟨391,399⟩⟩

def outerT : Sequential.Binding :=
  ⟨ident "t" 386,⟨386,387⟩,⟨386,387⟩,
   .mk (.binary .add
     (.mk (.binary .add (.mk (.int 1) ⟨388,389⟩) (localValue innerU 399 ⟨390,401⟩)) ⟨388,401⟩)
     (.mk (.int 3) ⟨402,403⟩)) ⟨388,403⟩,⟨382,404⟩⟩

def plus : Sequential.Form :=
  ⟨outerT,[],.mk (.binary .eq (useAt "t" 404).name (.mk (.int 2) ⟨407,408⟩)) ⟨404,408⟩,⟨380,414⟩⟩

def subMarks : TypeWrites :=
  [(⟨325,336⟩,.number),(⟨334,335⟩,.number),(⟨332,333⟩,.number),
   (⟨313,324⟩,.number),(⟨322,323⟩,.number),(⟨320,321⟩,.number),
   (⟨303,312⟩,.number),(⟨303,306⟩,.state)]

def start : Writes :=
  ⟨(⟨303,336⟩,.number) :: subMarks,[(⟨334,335⟩,"z"),(⟨322,323⟩,"y"),(⟨303,306⟩,"arg")]⟩

def chain : Writes :=
  ⟨[(⟨345,348⟩,.flag),(⟨347,348⟩,.number),(⟨345,346⟩,.number),(⟨343,344⟩,.number)],
   [(⟨347,348⟩,"k"),(⟨345,346⟩,"x")]⟩

def addMarks : TypeWrites :=
  [(⟨402,403⟩,.number),(⟨390,401⟩,.number),(⟨399,400⟩,.number),
   (⟨397,398⟩,.number),(⟨388,389⟩,.number)]

def literal : Writes :=
  ⟨(⟨388,403⟩,.number) :: addMarks,[(⟨399,400⟩,"u")]⟩

def other : Writes :=
  ⟨[(⟨404,408⟩,.flag),(⟨407,408⟩,.number),(⟨404,405⟩,.number)],[(⟨404,405⟩,"t")]⟩

theorem subtraction : BlockMath.Tree minus.first.value start.types subMarks start.names 20 :=
  .more _ (.inr rfl) rfl
    (.pair _ (.inr rfl) rfl (.base (.plain (.field (Numbers.arg 303) _ _ _)))
      (.block innerY _ _ (.base (.plain (.lit 1 _))) (.value (.head _) rfl (.use (useAt "y" 322)))))
    (.block innerZ _ _ (.base (.plain (.lit 2 _))) (.value (.head _) rfl (.use (useAt "z" 334))))

theorem dependency : Nested.Tree true ["x"] minus.rest minus.test chain 1 :=
  .step nextK (.head _) rfl (.lit 1 _)
    (.test (.head _) (.compare _ (.inl rfl) (.use (useAt "x" 345)) (.use (useAt "k" 347))))

theorem addition : BlockMath.Tree plus.first.value literal.types addMarks literal.names 20 :=
  .more _ (.inl rfl) rfl
    (.pair _ (.inl rfl) rfl (.base (.plain (.lit 1 _)))
      (.block innerU _ _ (.base (.plain (.lit 2 _))) (.value (.head _) rfl (.use (useAt "u" 399)))))
    (.base (.plain (.lit 3 _)))

theorem distinct : Nested.Tree true ["t"] plus.rest plus.test other 0 :=
  .test (.head _) (.compare _ (.inr ⟨rfl,.inr rfl⟩) (.use (useAt "t" 404)) (.lit 2 _))

def first := chain.types ++ start.types
def second := other.types ++ literal.types
def xs := chain.names ++ start.names
def ys := other.names ++ literal.names

def allow := { Scopes.allow with body := minus.body }
def safe := { Scopes.safe with body := plus.body }
def impl := { Scopes.impl with items := [allow,safe] }

def file : SourceFile := ⟨"math.spock", some "math", ⟨[
  .model Receiver.model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100, ty "Int" 107, ⟨100,110⟩⟩], [], ⟨87,112⟩⟩,
  .fn Mono.reset, .fn Mono.advance, .impl impl, .spec Scopes.spec]⟩⟩

def graph : Graph := ⟨"math.spock", ".", ["tiny"], [("tiny", none)], [file]⟩

private def nonempty : SExpr → Bool
  | .mk (.block (.mk (_ :: _) _ _)) _ => true
  | _ => false

private def starts : _root_.Surface.Block → Bool
  | .mk (.let_ _ _ (.mk (.binary _ _ r) _) _ :: _) _ _ => nonempty r
  | _ => false

private theorem no_block {e ps qs xs n}
    (tree : GroupedOperand e ps qs xs n) : nonempty e = false := by
  cases tree with
  | plain old => cases old <;> rfl
  | _ => rfl

private theorem plain (f : Sequential.Form) {ps qs xs n}
    (tree : GroupedOperand f.first.value ps qs xs n) : starts f.body = false := by
  unfold Sequential.Form.body Sequential.Binding.stmt
  generalize f.first.value = e at tree ⊢
  cases tree with
  | plain old =>
    cases old with
    | pair _ _ _ _ r | more _ _ _ _ r => exact no_block (.plain r)
    | _ => rfl
  | pair _ _ _ _ r | more _ _ _ _ r => exact no_block r
  | group => rfl

private theorem before (f : Sequential.Form) {u n}
    (tree : First.Tree f.first.value u n) : starts f.body = false := by
  generalize eq : f.first.value = e at tree
  cases tree with
  | base old => rw [← eq] at old; exact plain f old
  | block =>
    unfold Sequential.Form.body Sequential.Binding.stmt
    rw [eq]; rfl

theorem outside : ¬ WithFirst (some impl.ty,allow) := by
  rintro ((old | ⟨f,_,_,_,_,_,shape,tree,_⟩) | ⟨f,_,_,_,_,shape,tree,_⟩)
  case inr =>
    have bad : true = false := (congrArg starts shape).trans (before f tree)
    contradiction
  case inl.inr =>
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
    (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, WithMath h) ∧
    ¬ (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, WithFirst h) := by
  refine ⟨?_, ?_, fun old => outside (old file (.head _) _ (.tail _ (.tail _ (.head _))))⟩
  · simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  · intro f hf
    obtain rfl : f = file := List.mem_singleton.mp hf
    change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),(some impl.ty,allow),(some impl.ty,safe)] :
      List Header), WithMath h
    simp only [List.forall_mem_cons, List.not_mem_nil]
    exact ⟨.inl (.inl (.inl (.inl (.inl (.inl (.inl ⟨.binding Mono.binding rfl (sp := ⟨141,172⟩) rfl⟩)))))),
      .inl (.inl (.inl (.inl (.inl (.inl (.inl ⟨.copy Mono.copy Mono.param rfl (sp := ⟨211,254⟩) rfl⟩)))))),
      .inr ⟨minus,_,_,_,_,_,_,rfl,subtraction,dependency⟩,
      .inr ⟨plus,_,_,_,_,_,_,rfl,addition,distinct⟩,
      fun _ bad => bad.elim⟩

theorem recordings :
    ∃ last id, Front.run graph "tiny" = .ok last ∧ last.stateTy = some (.def_ id) ∧
      let a := NamedLt.bound (some impl.ty,allow) last
      let b := NamedLt.bound (some impl.ty,safe) last
      Mixed.Reads id a first ∧ Mixed.Names a xs ∧ Mixed.Reads id b second ∧ Mixed.Names b ys ∧
      a.tyAtRec a.unit ⟨303,324⟩ = none ∧ a.resAtRec a.unit ⟨318,319⟩ = none ∧
      b.tyAtRec b.unit ⟨388,401⟩ = none ∧ b.resAtRec b.unit ⟨395,396⟩ = none := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := inputs
  have mem : (some impl.ty,allow) ∈ file.ast.items.flatMap headers := .tail _ (.tail _ (.head _))
  have mem' : (some impl.ty,safe) ∈ file.ast.items.flatMap headers := .tail _ (.tail _ (.tail _ (.head _)))
  obtain ⟨last,id,front,state,_,⟨hit,miss⟩,names,gap⟩ :=
    math_reads minus v (f := file) (.head _) forms mem rfl subtraction dependency
  obtain ⟨later,j,run,ty,_,⟨saved,omitted⟩,locals,skip⟩ :=
    math_reads plus v (f := file) (.head _) forms mem' rfl addition distinct
  rw [front] at run
  cases run
  rw [state] at ty
  cases ty
  refine ⟨last,id,front,state,hit,names,saved,locals,miss _ ?_ ?_,gap _ ?_ ?_,
    omitted _ ?_ ?_,skip _ ?_ ?_⟩
  all_goals first
    | unfold Syntax.Inside; decide
    | simp [chain,other,start,literal,subMarks,addMarks]

end Pipeline.Surface.Tr.Fragment.Witness.Chains
