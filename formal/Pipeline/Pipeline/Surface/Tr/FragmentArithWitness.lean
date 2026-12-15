import Pipeline.Surface.Tr.FragmentIntWitness

/-! # Experimental F0019 / #248, left arithmetic chains at both recording sites -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Arithmetic
open _root_.Surface Inventory
open Numbers (arg count)

/-- 12 - (arg).count - 3 - arg.count < 0 + arg.count + -1 -/
def less : _root_.Surface.Expr :=
  .mk (.binary .lt
    (.mk (.binary .sub
      (.mk (.binary .sub
        (.mk (.binary .sub (.mk (.int 12) ⟨297,299⟩) (count 303 ⟨302,307⟩ 308 ⟨302,313⟩)) ⟨297,313⟩)
        (.mk (.int 3) ⟨316,317⟩)) ⟨297,317⟩)
      (count 320 ⟨320,323⟩ 324 ⟨320,329⟩)) ⟨297,329⟩)
    (.mk (.binary .add
      (.mk (.binary .add (.mk (.int 0) ⟨332,333⟩) (count 336 ⟨336,339⟩ 340 ⟨336,345⟩)) ⟨332,345⟩)
      (.mk (.unary .neg (.mk (.int 1) ⟨349,350⟩)) ⟨348,350⟩)) ⟨332,350⟩)) ⟨297,350⟩

/-- 19 - arg.count - 2 - 4 == 0 -/
def same : _root_.Surface.Expr :=
  .mk (.binary .eq
    (.mk (.binary .sub
      (.mk (.binary .sub
        (.mk (.binary .sub (.mk (.int 19) ⟨382,384⟩) (count 387 ⟨387,390⟩ 391 ⟨387,396⟩)) ⟨382,396⟩)
        (.mk (.int 2) ⟨399,400⟩)) ⟨382,400⟩)
      (.mk (.int 4) ⟨403,404⟩)) ⟨382,404⟩)
    (.mk (.int 0) ⟨408,409⟩)) ⟨382,409⟩

/-- Reverse traces. The first difference visits the field before 12.
The sum visits 0 before the field. Both omit inner operator spans. -/
def first : TypeWrites :=
  [(⟨297,350⟩,.flag),(⟨332,350⟩,.number),(⟨348,350⟩,.number),(⟨349,350⟩,.number),
   (⟨336,345⟩,.number),(⟨336,339⟩,.state),(⟨332,333⟩,.number),(⟨297,329⟩,.number),
   (⟨320,329⟩,.number),(⟨320,323⟩,.state),(⟨316,317⟩,.number),(⟨297,299⟩,.number),
   (⟨302,313⟩,.number),(⟨302,307⟩,.state)]

def second : TypeWrites :=
  [(⟨382,409⟩,.flag),(⟨408,409⟩,.number),(⟨382,404⟩,.number),(⟨403,404⟩,.number),
   (⟨399,400⟩,.number),(⟨382,384⟩,.number),(⟨387,396⟩,.number),(⟨387,390⟩,.state)]

def xs : LocalWrites := [(⟨336,339⟩,"arg"),(⟨320,323⟩,"arg"),(⟨303,306⟩,"arg")]
def ys : LocalWrites := [(⟨387,390⟩,"arg")]

theorem comparison : ArithFormula less first first xs 6 :=
  .test _ (.inl rfl)
    (.more _ (.inr rfl) rfl
      (.more _ (.inr rfl) rfl
        (.pair _ (.inr rfl) rfl (.lit 12 _) (.field (arg 303) _ _ _)) (.lit 3 _))
      (.field (arg 320) _ _ _))
    (.more _ (.inl rfl) rfl
      (.pair _ (.inl rfl) rfl (.lit 0 _) (.field (arg 336) _ _ _)) (.negative 1 _ _))

theorem equality : ArithFormula same second second ys 6 :=
  .test _ (.inr rfl)
    (.more _ (.inr rfl) rfl
      (.more _ (.inr rfl) rfl
        (.pair _ (.inr rfl) rfl (.lit 19 _) (.field (arg 387) _ _ _)) (.lit 2 _))
      (.lit 4 _))
    (.lit 0 _)

def allow := { Numbers.allow with body := .mk [] less ⟨295,352⟩ }
def safe := { Numbers.safe with body := .mk [] same ⟨380,411⟩ }
def impl := { Numbers.impl with items := [allow,safe] }

def file : SourceFile := ⟨"arith.spock", some "arith", ⟨[
  .model Receiver.model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100, ty "Int" 107, ⟨100,110⟩⟩], [], ⟨87,112⟩⟩,
  .fn Mono.reset, .fn Mono.advance, .impl impl, .spec Numbers.spec]⟩⟩

def graph : Graph := ⟨"arith.spock", ".", ["tiny"], [("tiny", none)], [file]⟩

theorem outside : ¬ WithIntegers (some impl.ty,allow) := by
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
  · cases shape; cases tree
  · cases shape
    cases tree with
    | test _ _ left _ =>
      cases left with
      | arithPair _ _ single => contradiction

theorem inputs :
    (∃ src, Valid graph "tiny" src) ∧
    (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, WithArithmetic h) ∧
    ¬ (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, WithIntegers h) := by
  refine ⟨?_, ?_, fun old => outside (old file (.head _) _ (.tail _ (.tail _ (.head _))))⟩
  · simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  · intro f hf
    obtain rfl : f = file := List.mem_singleton.mp hf
    change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),(some impl.ty,allow),(some impl.ty,safe)] :
      List Header), WithArithmetic h
    simp only [List.forall_mem_cons, List.not_mem_nil]
    exact ⟨.inl (.inl (.inl ⟨.binding Mono.binding rfl (sp := ⟨141,172⟩) rfl⟩)),
      .inl (.inl (.inl ⟨.copy Mono.copy Mono.param rfl (sp := ⟨211,254⟩) rfl⟩)),
      .inr ⟨less,_,_,_,_,⟨295,352⟩,rfl,comparison⟩, .inr ⟨same,_,_,_,_,⟨380,411⟩,rfl,equality⟩,
      fun _ bad => bad.elim⟩

theorem recordings :
    ∃ last id, Front.run graph "tiny" = .ok last ∧ last.stateTy = some (.def_ id) ∧
      let a := NamedLt.bound (some impl.ty,allow) last
      let b := NamedLt.bound (some impl.ty,safe) last
      Mixed.Reads id a first ∧ Mixed.Names a xs ∧ Mixed.Reads id b second ∧ Mixed.Names b ys ∧
      a.tyAtRec a.unit ⟨297,313⟩ = none ∧ a.tyAtRec a.unit ⟨297,317⟩ = none ∧
      a.tyAtRec a.unit ⟨332,345⟩ = none ∧ b.tyAtRec b.unit ⟨382,396⟩ = none ∧
      b.tyAtRec b.unit ⟨382,400⟩ = none := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := inputs
  have mem : (some impl.ty,allow) ∈ file.ast.items.flatMap headers := .tail _ (.tail _ (.head _))
  have mem' : (some impl.ty,safe) ∈ file.ast.items.flatMap headers := .tail _ (.tail _ (.tail _ (.head _)))
  obtain ⟨last,id,front,state,_,⟨hit,miss⟩,names,_⟩ := arith_reads v (f := file) (.head _) forms mem
    (outer := ⟨295,352⟩) rfl comparison
  obtain ⟨other,j,run,ty,_,⟨saved,skip⟩,locals,_⟩ := arith_reads v (f := file) (.head _) forms mem'
    (outer := ⟨380,411⟩) rfl equality
  rw [front] at run
  cases run
  rw [state] at ty
  cases ty
  refine ⟨last,id,front,state,hit,names,saved,locals,miss _ ?_ ?_,miss _ ?_ ?_,
    miss _ ?_ ?_,skip _ ?_ ?_,skip _ ?_ ?_⟩
  all_goals first
    | unfold Syntax.Inside; decide
    | simp [first,second]

end Pipeline.Surface.Tr.Fragment.Witness.Arithmetic
