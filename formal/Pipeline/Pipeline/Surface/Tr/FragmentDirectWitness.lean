import Pipeline.Surface.Tr.FragmentMathWitness

/-! # Experimental F0019 / #248, comparing two scoped values directly -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Sides
open _root_.Surface Inventory
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)

/-- Keep the exported positions fixed. Validity still checks all names,
positions, literal bounds, declarations and requests of each instance. -/
structure Args where
  a : String
  b : String
  c : String
  upper : Int
  target : Int
  start : Int
  sub₁ : Int
  sub₂ : Int
  p : Bool
  q : Bool

def sample : Args := ⟨"a","b","c",2,1,2,1,0,true,true⟩

variable (u : Args)

def lhs : Sequential.Binding :=
  ⟨ident u.a 302,⟨302,303⟩,⟨302,303⟩,Numbers.count 304 ⟨304,307⟩ 308 ⟨304,313⟩,⟨298,314⟩⟩

def rhs : Sequential.Binding :=
  ⟨ident u.b 322,⟨322,323⟩,⟨322,323⟩,.mk (.int u.upper) ⟨324,325⟩,⟨318,326⟩⟩

def diff : Sequential.Binding :=
  ⟨ident u.c 390,⟨390,391⟩,⟨390,391⟩,.mk (.int u.start) ⟨392,393⟩,⟨386,394⟩⟩

def less : SExpr :=
  .mk (.binary .and
    (.mk (.binary .and
      (.mk (.binary .lt (Chains.localValue (lhs u) 314 ⟨297,316⟩)
        (Chains.localValue (rhs u) 326 ⟨317,328⟩)) ⟨297,328⟩)
      (.mk (.bool u.p) ⟨330,334⟩)) ⟨297,334⟩)
    (.mk (.bool u.q) ⟨336,340⟩)) ⟨297,340⟩

def same : SExpr :=
  .mk (.binary .eq (.mk (.int u.target) ⟨382,383⟩)
    (.mk (.binary .sub
      (.mk (.binary .sub (Chains.localValue (diff u) 394 ⟨385,396⟩)
        (.mk (.int u.sub₁) ⟨397,398⟩)) ⟨385,398⟩)
      (.mk (.int u.sub₂) ⟨399,400⟩)) ⟨385,400⟩)) ⟨382,400⟩

def allow := { Scopes.allow with body := .mk [] (less u) ⟨295,352⟩ }
def safe := { Scopes.safe with body := .mk [] (same u) ⟨380,414⟩ }
def impl := { Scopes.impl with items := [allow u,safe u] }

def file : SourceFile := ⟨"sides.spock", some "sides", ⟨[
  .model Receiver.model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100, ty "Int" 107, ⟨100,110⟩⟩], [], ⟨87,112⟩⟩,
  .fn Mono.reset, .fn Mono.advance, .impl (impl u), .spec Scopes.spec]⟩⟩

def graph : Graph := ⟨"sides.spock", ".", ["tiny"], [("tiny", none)], [file u]⟩

private theorem local_number (b : Sequential.Binding) (p sp) (init : Direct.Number b.value) :
    Direct.Number (Chains.localValue b p sp) := by
  exact Direct.Number.block b sp sp init
    ⟨_,_,.value (.head _) (by simp [LocalTail.numeric,LocalRef.name,useAt,ident])
      (.use (useAt b.binder.text p))⟩

/-- The family needs no trace, fuel or chain witnesses from the caller. -/
theorem forms : ∀ f ∈ (graph u).files, ∀ h ∈ f.ast.items.flatMap headers, WithDirect h := by
  have a := local_number (lhs u) 314 ⟨297,316⟩
    ⟨_,_,_,_,.base (.plain (.field (Numbers.arg 304) _ _ _))⟩
  have b := local_number (rhs u) 326 ⟨317,328⟩ ⟨_,_,_,_,.base (.plain (.lit u.upper _))⟩
  have c := local_number (diff u) 394 ⟨385,396⟩ ⟨_,_,_,_,.base (.plain (.lit u.start _))⟩
  have lt : Direct.Predicate (less u) :=
    .conj _ (.conj _ (.compare _ (.inl rfl) a b) ⟨_,_,_,_,.lit u.p _⟩) ⟨_,_,_,_,.lit u.q _⟩
  have eq : Direct.Predicate (same u) :=
    .compare _ (.inr rfl) ⟨_,_,_,_,.base (.plain (.lit u.target _))⟩
      (.arith _ (.inr rfl) (.arith _ (.inr rfl) c ⟨_,_,_,_,.base (.plain (.lit u.sub₁ _))⟩)
        ⟨_,_,_,_,.base (.plain (.lit u.sub₂ _))⟩)
  intro f hf
  obtain rfl : f = file u := List.mem_singleton.mp hf
  change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),((some (impl u).ty),allow u),
    (some (impl u).ty,safe u)] : List Header), WithDirect h
  simp only [List.forall_mem_cons, List.not_mem_nil]
  exact ⟨.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl
      ⟨.binding Mono.binding rfl (sp := ⟨141,172⟩) rfl⟩))))))),
    .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl
      ⟨.copy Mono.copy Mono.param rfl (sp := ⟨211,254⟩) rfl⟩))))))),
    .inr ⟨_,_,rfl,lt⟩,.inr ⟨_,_,rfl,eq⟩,fun _ bad => bad.elim⟩

theorem outside : ¬ WithMath (some (impl u).ty,allow u) := by
  rintro ((((prev | ⟨_,_,_,_,_,shape,_⟩) | ⟨_,_,_,_,_,_,_,shape,_⟩) |
    ⟨_,_,_,_,_,_,shape,_⟩) | ⟨_,_,_,_,_,_,_,shape,_⟩)
  all_goals try cases shape
  rcases prev with (((old | ⟨r,_,body⟩) | ⟨e,ps,qs,n,outer,shape,tree⟩) |
    ⟨e,ps,qs,xs,n,outer,shape,tree⟩)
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
    | conj _ l _ => cases l with
      | conj _ t _ => cases t
  · cases shape
    cases tree with
    | test _ cmp => rcases cmp with h | h <;> contradiction
    | conj _ l _ =>
      cases l with
      | test _ cmp => rcases cmp with h | h <;> contradiction
      | conj _ t _ =>
        cases t with
        | test _ _ left _ => cases left with
          | plain bad => cases bad

theorem valid : ∃ src, Valid (graph sample) "tiny" src := by
  simp only [← bounded_iff, ← Option.isSome_iff_exists]
  decide +kernel

def first : TypeWrites :=
  [(⟨297,340⟩,.flag),(⟨336,340⟩,.flag),(⟨330,334⟩,.flag),(⟨297,328⟩,.flag),
   (⟨317,328⟩,.number),(⟨326,327⟩,.number),(⟨324,325⟩,.number),
   (⟨297,316⟩,.number),(⟨314,315⟩,.number),(⟨304,313⟩,.number),(⟨304,307⟩,.state)]

def second : TypeWrites :=
  [(⟨382,400⟩,.flag),(⟨382,383⟩,.number),(⟨385,400⟩,.number),(⟨399,400⟩,.number),
   (⟨397,398⟩,.number),(⟨385,396⟩,.number),(⟨394,395⟩,.number),(⟨392,393⟩,.number)]

def xs : LocalWrites := [(⟨326,327⟩,"b"),(⟨314,315⟩,"a"),(⟨304,307⟩,"arg")]
def ys : LocalWrites := [(⟨394,395⟩,"c")]

theorem comparison : Direct.Tree (less sample) first first.tail xs 21 :=
  .conj _ (.conj _ (Direct.Formula.test (operand := BlockMath.Tree) _ (.inl rfl)
    (.block (lhs sample) _ _ (.base (.plain (.field (Numbers.arg 304) _ _ _)))
      (.value (.head _) rfl (.use (useAt "a" 314))))
    (.block (rhs sample) _ _ (.base (.plain (.lit 2 _)))
      (.value (.head _) rfl (.use (useAt "b" 326))))) (.lit true _)) (.lit true _)

theorem equality : Direct.Tree (same sample) second second ys 21 :=
  Direct.Formula.test (operand := BlockMath.Tree) _ (.inr rfl) (.base (.plain (.lit 1 _)))
    (.more _ (.inr rfl) rfl
      (.pair _ (.inr rfl) rfl
        (.block (diff sample) _ _ (.base (.plain (.lit 2 _)))
          (.value (.head _) rfl (.use (useAt "c" 394)))) (.base (.plain (.lit 1 _))))
      (.base (.plain (.lit 0 _))))

theorem recordings :
    ∃ last id, Front.run (graph sample) "tiny" = .ok last ∧ last.stateTy = some (.def_ id) ∧
      let a := NamedLt.bound (some (impl sample).ty,allow sample) last
      let b := NamedLt.bound (some (impl sample).ty,safe sample) last
      Mixed.Reads id a first ∧ Mixed.Names a xs ∧ Mixed.Reads id b second ∧ Mixed.Names b ys ∧
      a.tyAtRec a.unit ⟨297,334⟩ = none ∧ a.resAtRec a.unit ⟨302,303⟩ = none ∧
      b.tyAtRec b.unit ⟨385,398⟩ = none ∧ b.resAtRec b.unit ⟨390,391⟩ = none := by
  obtain ⟨src,v⟩ := valid
  have mem : (some (impl sample).ty,allow sample) ∈ (file sample).ast.items.flatMap headers :=
    .tail _ (.tail _ (.head _))
  have mem' : (some (impl sample).ty,safe sample) ∈ (file sample).ast.items.flatMap headers :=
    .tail _ (.tail _ (.tail _ (.head _)))
  obtain ⟨last,id,front,state,_,⟨hit,miss⟩,names,gap⟩ :=
    direct_reads v (f := file sample) (.head _) (forms sample) mem rfl comparison
  obtain ⟨later,j,run,ty,_,⟨saved,omitted⟩,locals,skip⟩ :=
    direct_reads v (f := file sample) (.head _) (forms sample) mem' rfl equality
  rw [front] at run
  cases run
  rw [state] at ty
  cases ty
  refine ⟨last,id,front,state,hit,names,saved,locals,miss _ ?_ ?_,gap _ ?_ ?_,
    omitted _ ?_ ?_,skip _ ?_ ?_⟩
  all_goals first
    | unfold Syntax.Inside; decide
    | simp [first,second,xs,ys]

end Pipeline.Surface.Tr.Fragment.Witness.Sides
