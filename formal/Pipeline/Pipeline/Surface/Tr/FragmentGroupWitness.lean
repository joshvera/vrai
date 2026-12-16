import Pipeline.Surface.Tr.FragmentArithWitness

/-! # Experimental F0019 / #248, statement-free integer blocks

This is a constructed graph. In operand position the parser reads a
braced singleton as a set. The independent judgment also admits a block
node with no statements and an integer tail. -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Groups
open _root_.Surface Inventory
open Numbers (arg count)

def block (p : Span) (e : _root_.Surface.Expr) : _root_.Surface.Expr :=
  .mk (.block (.mk [] e p)) p

def less : _root_.Surface.Expr :=
  .mk (.binary .lt
    (.mk (.binary .sub
      (.mk (.binary .sub
        (block ⟨297,313⟩ (.mk (.binary .sub
          (.mk (.int 12) ⟨298,300⟩) (count 303 ⟨303,306⟩ 307 ⟨303,312⟩)) ⟨298,312⟩))
        (.mk (.int 3) ⟨316,317⟩)) ⟨297,317⟩)
      (block ⟨320,331⟩ (count 321 ⟨321,324⟩ 325 ⟨321,330⟩))) ⟨297,331⟩)
    (.mk (.binary .add
      (.mk (.binary .add (.mk (.int 0) ⟨334,335⟩)
        (block ⟨338,344⟩ (block ⟨339,343⟩
          (.mk (.unary .neg (.mk (.int 1) ⟨341,342⟩)) ⟨340,342⟩)))) ⟨334,344⟩)
      (block ⟨347,350⟩ (.mk (.int 4) ⟨348,349⟩))) ⟨334,350⟩)) ⟨297,350⟩

def same : _root_.Surface.Expr :=
  .mk (.binary .eq
    (.mk (.binary .sub
      (.mk (.binary .sub (.mk (.int 19) ⟨382,384⟩)
        (block ⟨387,398⟩ (count 388 ⟨388,391⟩ 392 ⟨388,397⟩))) ⟨382,398⟩)
      (.mk (.int 2) ⟨401,402⟩)) ⟨382,402⟩)
    (block ⟨406,409⟩ (.mk (.int 0) ⟨407,408⟩))) ⟨382,409⟩

/-- Reverse traces. The block stops the outer subtraction scan, so the
inner subtraction at 298 is recorded. Its field is visited before 12. -/
def first : TypeWrites :=
  [(⟨297,350⟩,.flag),(⟨334,350⟩,.number),(⟨347,350⟩,.number),(⟨348,349⟩,.number),
   (⟨338,344⟩,.number),(⟨339,343⟩,.number),(⟨340,342⟩,.number),(⟨341,342⟩,.number),
   (⟨334,335⟩,.number),(⟨297,331⟩,.number),(⟨320,331⟩,.number),(⟨321,330⟩,.number),
   (⟨321,324⟩,.state),(⟨316,317⟩,.number),(⟨297,313⟩,.number),(⟨298,312⟩,.number),
   (⟨298,300⟩,.number),(⟨303,312⟩,.number),(⟨303,306⟩,.state)]

def second : TypeWrites :=
  [(⟨382,409⟩,.flag),(⟨406,409⟩,.number),(⟨407,408⟩,.number),(⟨382,402⟩,.number),
   (⟨401,402⟩,.number),(⟨382,384⟩,.number),(⟨387,398⟩,.number),(⟨388,397⟩,.number),
   (⟨388,391⟩,.state)]

def xs : LocalWrites := [(⟨321,324⟩,"arg"),(⟨303,306⟩,"arg")]
def ys : LocalWrites := [(⟨388,391⟩,"arg")]

theorem comparison : GroupedFormula less first first xs 7 :=
  .test _ (.inl rfl)
    (.more _ (.inr rfl) rfl
      (.pair _ (.inr rfl) rfl
        (.group _ _ (.plain (.pair _ (.inr rfl) rfl (.lit 12 _) (.field (arg 303) _ _ _))))
        (.plain (.lit 3 _)))
      (.group _ _ (.plain (.field (arg 321) _ _ _))))
    (.more _ (.inl rfl) rfl
      (.pair _ (.inl rfl) rfl (.plain (.lit 0 _))
        (.group _ _ (.group _ _ (.plain (.negative 1 _ _)))))
      (.group _ _ (.plain (.lit 4 _))))

theorem equality : GroupedFormula same second second ys 6 :=
  .test _ (.inr rfl)
    (.more _ (.inr rfl) rfl
      (.pair _ (.inr rfl) rfl (.plain (.lit 19 _)) (.group _ _ (.plain (.field (arg 388) _ _ _))))
      (.plain (.lit 2 _)))
    (.group _ _ (.plain (.lit 0 _)))

def allow := { Numbers.allow with body := .mk [] less ⟨295,352⟩ }
def safe := { Numbers.safe with body := .mk [] same ⟨380,411⟩ }
def impl := { Numbers.impl with items := [allow,safe] }

def file : SourceFile := ⟨"groups.spock", some "groups", ⟨[
  .model Receiver.model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100, ty "Int" 107, ⟨100,110⟩⟩], [], ⟨87,112⟩⟩,
  .fn Mono.reset, .fn Mono.advance, .impl impl, .spec Numbers.spec]⟩⟩

def graph : Graph := ⟨"groups.spock", ".", ["tiny"], [("tiny", none)], [file]⟩

theorem outside : ¬ WithArithmetic (some impl.ty,allow) := by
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
      | pair _ _ single => contradiction
      | more _ _ _ inner _ =>
        cases inner with
        | pair _ _ _ grouped _ => cases grouped
        | more _ _ same => contradiction

theorem inputs :
    (∃ src, Valid graph "tiny" src) ∧
    (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, WithGroups h) ∧
    ¬ (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, WithArithmetic h) := by
  refine ⟨?_, ?_, fun old => outside (old file (.head _) _ (.tail _ (.tail _ (.head _))))⟩
  · simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  · intro f hf
    obtain rfl : f = file := List.mem_singleton.mp hf
    change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),(some impl.ty,allow),(some impl.ty,safe)] :
      List Header), WithGroups h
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
      a.tyAtRec a.unit ⟨297,317⟩ = none ∧ a.tyAtRec a.unit ⟨334,344⟩ = none ∧
      b.tyAtRec b.unit ⟨382,398⟩ = none := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := inputs
  have mem : (some impl.ty,allow) ∈ file.ast.items.flatMap headers := .tail _ (.tail _ (.head _))
  have mem' : (some impl.ty,safe) ∈ file.ast.items.flatMap headers := .tail _ (.tail _ (.tail _ (.head _)))
  obtain ⟨last,id,front,state,_,⟨hit,miss⟩,names,_⟩ := group_reads v (f := file) (.head _) forms mem
    (outer := ⟨295,352⟩) rfl comparison
  obtain ⟨other,j,run,ty,_,⟨saved,skip⟩,locals,_⟩ := group_reads v (f := file) (.head _) forms mem'
    (outer := ⟨380,411⟩) rfl equality
  rw [front] at run
  cases run
  rw [state] at ty
  cases ty
  refine ⟨last,id,front,state,hit,names,saved,locals,miss _ ?_ ?_,miss _ ?_ ?_,
    skip _ ?_ ?_⟩
  all_goals first
    | unfold Syntax.Inside; decide
    | simp [first,second]

end Pipeline.Surface.Tr.Fragment.Witness.Groups
