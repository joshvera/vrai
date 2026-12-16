import Pipeline.Surface.Tr.FragmentParamWitness

/-! # Experimental F0019 / #248, integer pairs and reversed inference order -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Numbers
open _root_.Surface Inventory

def arg (p : Nat) : FieldCopy.Base := .named (ident "arg" p) ⟨p,p+3⟩

def count (p : Nat) (base : Span) (field : Nat) (sp : Span) : _root_.Surface.Expr :=
  .mk (.field (.mk (arg p).kind base) (ident "count" field)) sp

def low : _root_.Surface.Expr :=
  .mk (.binary .lt (.mk (.unary .neg (.mk (.int 2) ⟨298,299⟩)) ⟨297,299⟩)
    (.mk (.binary .add (count 303 ⟨302,307⟩ 308 ⟨302,313⟩) (.mk (.int 1) ⟨316,317⟩))
      ⟨302,317⟩)) ⟨297,317⟩

def chain : _root_.Surface.Expr :=
  .mk (.binary .and
    (.mk (.binary .and low (.mk (.bool true) ⟨321,325⟩)) ⟨297,325⟩)
    (.mk (.binary .lt (count 329 ⟨329,332⟩ 333 ⟨329,338⟩) (count 341 ⟨341,344⟩ 345 ⟨341,350⟩))
      ⟨329,350⟩)) ⟨297,350⟩

def same : _root_.Surface.Expr :=
  .mk (.binary .eq (.mk (.int 0) ⟨382,383⟩)
    (.mk (.binary .sub (.mk (.int 9) ⟨387,388⟩)
      (.mk (.binary .add (count 393 ⟨392,397⟩ 398 ⟨392,403⟩)
        (.mk (.unary .neg (.mk (.int 3) ⟨407,408⟩)) ⟨406,408⟩)) ⟨391,409⟩))
        ⟨387,409⟩)) ⟨382,409⟩

/-- Reverse trace. The inner conjunction is skipped. The sum is checked
before the negated literal. -/
def first : TypeWrites :=
  [(⟨297,350⟩,.flag),(⟨329,350⟩,.flag),(⟨341,350⟩,.number),(⟨341,344⟩,.state),
   (⟨329,338⟩,.number),(⟨329,332⟩,.state),(⟨321,325⟩,.flag),(⟨297,317⟩,.flag),
   (⟨297,299⟩,.number),(⟨298,299⟩,.number),(⟨302,317⟩,.number),(⟨316,317⟩,.number),
   (⟨302,313⟩,.number),(⟨302,307⟩,.state)]

/-- The ordinary trace checks the sum before 9, then the difference before 0. -/
def second : TypeWrites :=
  [(⟨382,409⟩,.flag),(⟨382,383⟩,.number),(⟨387,409⟩,.number),(⟨387,388⟩,.number),
   (⟨391,409⟩,.number),(⟨406,408⟩,.number),(⟨407,408⟩,.number),
   (⟨392,403⟩,.number),(⟨392,397⟩,.state)]

def xs : LocalWrites := [(⟨341,344⟩,"arg"),(⟨329,332⟩,"arg"),(⟨303,306⟩,"arg")]
def ys : LocalWrites := [(⟨393,396⟩,"arg")]

theorem conjunction : NumericFormula chain first first.tail xs 6 :=
  .conj _ (.conj _ (.test _ (.inl rfl) (.negative 2 _ _)
    (.arithPair _ (.inl rfl) rfl (.field (arg 303) _ _ _) (.lit 1 _))) (.lit true _))
    (.test _ (.inl rfl) (.field (arg 329) _ _ _) (.field (arg 341) _ _ _))

theorem equality : NumericFormula same second second ys 5 :=
  .test _ (.inr rfl) (.lit 0 _)
    (.arithPair _ (.inr rfl) rfl (.lit 9 _)
      (.arithPair _ (.inl rfl) rfl (.field (arg 393) _ _ _) (.negative 3 _ _)))

def allow : _root_.Surface.FnItem :=
  { Arguments.allow with body := .mk [] chain ⟨295,352⟩, span := ⟨266,352⟩ }

def safe : _root_.Surface.FnItem := ⟨false, .fn, ident "plain" 356, none,
  [⟨ident "arg" 362, ty "Box" 367, ⟨362,370⟩⟩], ty "Bool" 375, .mk [] same ⟨380,411⟩, ⟨353,411⟩, []⟩

def impl : ImplItem :=
  { Receiver.impl with span := ⟨255,413⟩, items := [allow,safe] }

def spec : SpecItem := ⟨ident "pathfinder" 419, [
  .set (ident "next" 432) (ref "__law_advance" 439) ⟨432,453⟩,
  .set (ident "init" 454) (ref "__law_reset" 461) ⟨454,473⟩], ⟨414,475⟩⟩

def file : SourceFile := ⟨"numbers.spock", some "numbers", ⟨[
  .model Receiver.model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100, ty "Int" 107, ⟨100,110⟩⟩], [], ⟨87,112⟩⟩,
  .fn Mono.reset, .fn Mono.advance, .impl impl, .spec spec]⟩⟩

def graph : Graph := ⟨"numbers.spock", ".", ["tiny"], [("tiny", none)], [file]⟩

theorem outside : ¬ WithParams (some impl.ty,allow) := by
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
    cases tree with
    | conj _ _ right => cases right
  · cases shape
    cases tree with
    | conj _ left _ =>
      cases left with
      | conj _ first _ => cases first

theorem inputs :
    (∃ src, Valid graph "tiny" src) ∧
    (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, WithIntegers h) ∧
    ¬ (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, WithParams h) := by
  refine ⟨?_, ?_, fun old => outside (old file (.head _) _ (.tail _ (.tail _ (.head _))))⟩
  · simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  · intro f hf
    obtain rfl : f = file := List.mem_singleton.mp hf
    change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),(some impl.ty,allow),(some impl.ty,safe)] :
      List Header), WithIntegers h
    simp only [List.forall_mem_cons, List.not_mem_nil]
    exact ⟨.inl (.inl (.inl ⟨.binding Mono.binding rfl (sp := ⟨141,172⟩) rfl⟩)),
      .inl (.inl (.inl ⟨.copy Mono.copy Mono.param rfl (sp := ⟨211,254⟩) rfl⟩)),
      .inr ⟨chain,_,_,_,_,⟨295,352⟩,rfl,conjunction⟩, .inr ⟨same,_,_,_,_,⟨380,411⟩,rfl,equality⟩,
      fun _ bad => bad.elim⟩

theorem recordings :
    ∃ last id, Front.run graph "tiny" = .ok last ∧ last.stateTy = some (.def_ id) ∧
      let a := NamedLt.bound (some impl.ty,allow) last
      let b := NamedLt.bound (some impl.ty,safe) last
      Mixed.Reads id a first ∧ Mixed.Names a xs ∧ Mixed.Reads id b second ∧ Mixed.Names b ys ∧
      a.tyAtRec a.unit ⟨297,325⟩ = none ∧ a.tyAtRec a.unit ⟨303,306⟩ = none ∧
      a.resAtRec a.unit ⟨302,307⟩ = none ∧ b.tyAtRec b.unit ⟨393,396⟩ = none ∧
      b.resAtRec b.unit ⟨392,397⟩ = none := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := inputs
  have mem : (some impl.ty,allow) ∈ file.ast.items.flatMap headers := .tail _ (.tail _ (.head _))
  have mem' : (some impl.ty,safe) ∈ file.ast.items.flatMap headers := .tail _ (.tail _ (.tail _ (.head _)))
  obtain ⟨last,id,front,state,_,⟨hit,miss⟩,names,absent⟩ := numeric_reads v (f := file) (.head _) forms mem
    (outer := ⟨295,352⟩) rfl conjunction
  obtain ⟨other,j,run,ty,_,⟨saved,skip⟩,locals,empty⟩ := numeric_reads v (f := file) (.head _) forms mem'
    (outer := ⟨380,411⟩) rfl equality
  rw [front] at run
  cases run
  rw [state] at ty
  cases ty
  refine ⟨last,id,front,state,hit,names,saved,locals,miss _ ?_ ?_,miss _ ?_ ?_,
    absent _ ?_ ?_,skip _ ?_ ?_,empty _ ?_ ?_⟩
  all_goals first
    | unfold Syntax.Inside; decide
    | simp [first,second,xs,ys]

end Pipeline.Surface.Tr.Fragment.Witness.Numbers
