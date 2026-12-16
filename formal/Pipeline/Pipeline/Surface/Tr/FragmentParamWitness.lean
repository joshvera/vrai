import Pipeline.Surface.Tr.FragmentMixedWitness

/-! # Experimental F0019 / #248, mixed ordinary and synthetic parameter paths -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Arguments
open _root_.Surface Inventory

def three : NamedLt := ⟨⟨⟨297,302⟩, ident "count" 303, ⟨297,308⟩, 3, ⟨311,312⟩, ⟨297,312⟩⟩,
  ident "arg" 298, ⟨298,301⟩⟩
def five : NamedLt := ⟨⟨⟨324,327⟩, ident "count" 328, ⟨324,333⟩, 5, ⟨336,337⟩, ⟨324,337⟩⟩,
  ident "arg" 324, ⟨324,327⟩⟩
def four : NamedLt := ⟨⟨⟨370,373⟩, ident "count" 374, ⟨370,379⟩, 4, ⟨382,383⟩, ⟨369,384⟩⟩,
  ident "arg" 370, ⟨370,373⟩⟩
def six : NamedLt := ⟨⟨⟨390,395⟩, ident "count" 396, ⟨390,401⟩, 6, ⟨404,405⟩, ⟨389,406⟩⟩,
  ident "arg" 391, ⟨391,394⟩⟩

def chain : _root_.Surface.Expr :=
  .mk (.binary .and
    (.mk (.binary .and (three.term three.kind) (.mk (.bool true) ⟨316,320⟩)) ⟨297,320⟩)
    (five.term five.kind)) ⟨297,337⟩

def same : _root_.Surface.Expr :=
  .mk (.binary .eq (four.term four.kind)
    (.mk (.unary .not (six.term six.kind)) ⟨388,406⟩)) ⟨369,406⟩

def first : TypeWrites := (⟨297,337⟩,.flag) :: (five.marks ++ (⟨316,320⟩,.flag) :: three.marks)
def second : TypeWrites := (⟨369,406⟩,.flag) :: (((⟨388,406⟩,.flag) :: six.marks) ++ four.marks)
def xs : LocalWrites := [(five.path,"arg"),(three.path,"arg")]
def ys : LocalWrites := [(six.path,"arg"),(four.path,"arg")]

theorem conjunction : ParamFormula chain first first.tail xs 5 :=
  .conj _ (.conj _ (.named three) (.lit true _)) (.named five)

theorem equality : ParamFormula same second second ys 5 :=
  .equal _ (.named four) (.neg _ (.named six))

def allow : _root_.Surface.FnItem := ⟨false, .fn, ident "__law_x" 269, none,
  [⟨ident "arg" 277, ty "Box" 282, ⟨277,285⟩⟩], ty "Bool" 290, .mk [] chain ⟨295,339⟩, ⟨266,339⟩, []⟩

def safe : _root_.Surface.FnItem := ⟨false, .fn, ident "plain" 343, none,
  [⟨ident "arg" 349, ty "Box" 354, ⟨349,357⟩⟩], ty "Bool" 362, .mk [] same ⟨367,408⟩, ⟨340,408⟩, []⟩

def impl : ImplItem :=
  { Receiver.impl with span := ⟨255,410⟩, items := [allow,safe] }

def spec : SpecItem := ⟨ident "pathfinder" 416, [
  .set (ident "next" 429) (ref "__law_advance" 436) ⟨429,450⟩,
  .set (ident "init" 451) (ref "__law_reset" 458) ⟨451,470⟩], ⟨411,472⟩⟩

def file : SourceFile := ⟨"args.spock", some "args", ⟨[
  .model Receiver.model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100, ty "Int" 107, ⟨100,110⟩⟩], [], ⟨87,112⟩⟩,
  .fn Mono.reset, .fn Mono.advance, .impl impl, .spec spec]⟩⟩

def graph : Graph := ⟨"args.spock", ".", ["tiny"], [("tiny", none)], [file]⟩

theorem outside : ¬ WithMixed (some impl.ty,allow) := by
  intro prev
  rcases prev with (((old | ⟨r,_,body⟩) | ⟨e,ps,qs,n,outer,shape,tree⟩) | ⟨e,ps,qs,n,outer,shape,tree⟩)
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
    | conj _ _ right => cases right

theorem inputs :
    (∃ src, Valid graph "tiny" src) ∧
    (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, WithParams h) ∧
    ¬ (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, WithMixed h) := by
  refine ⟨?_, ?_, fun old => outside (old file (.head _) _ (.tail _ (.tail _ (.head _))))⟩
  · simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  · intro f hf
    obtain rfl : f = file := List.mem_singleton.mp hf
    change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),(some impl.ty,allow),(some impl.ty,safe)] :
      List Header), WithParams h
    simp only [List.forall_mem_cons, List.not_mem_nil]
    exact ⟨.inl (.inl (.inl ⟨.binding Mono.binding rfl (sp := ⟨141,172⟩) rfl⟩)),
      .inl (.inl (.inl ⟨.copy Mono.copy Mono.param rfl (sp := ⟨211,254⟩) rfl⟩)),
      .inr ⟨chain,_,_,_,_,⟨295,339⟩,rfl,conjunction⟩, .inr ⟨same,_,_,_,_,⟨367,408⟩,rfl,equality⟩,
      fun _ bad => bad.elim⟩

/-- Both modes include a path distinct from its parenthesized expression
and a path sharing its coordinates with the state type. -/
theorem recordings :
    ∃ last id, Front.run graph "tiny" = .ok last ∧ last.stateTy = some (.def_ id) ∧
      let a := NamedLt.bound (some impl.ty,allow) last
      let b := NamedLt.bound (some impl.ty,safe) last
      Mixed.Reads id a first ∧ Mixed.Names a xs ∧ Mixed.Reads id b second ∧ Mixed.Names b ys ∧
      a.tyAtRec a.unit ⟨297,320⟩ = none ∧ a.tyAtRec a.unit three.path = none ∧
      a.resAtRec a.unit three.base = none ∧ b.tyAtRec b.unit six.path = none ∧
      b.resAtRec b.unit six.base = none := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := inputs
  have mem : (some impl.ty,allow) ∈ file.ast.items.flatMap headers := .tail _ (.tail _ (.head _))
  have mem' : (some impl.ty,safe) ∈ file.ast.items.flatMap headers := .tail _ (.tail _ (.tail _ (.head _)))
  obtain ⟨last,id,front,state,_,⟨hit,miss⟩,names,absent⟩ := param_reads v (f := file) (.head _) forms mem
    (outer := ⟨295,339⟩) rfl conjunction
  obtain ⟨other,j,run,ty,_,⟨saved,skip⟩,locals,empty⟩ := param_reads v (f := file) (.head _) forms mem'
    (outer := ⟨367,408⟩) rfl equality
  rw [front] at run
  cases run
  rw [state] at ty
  cases ty
  refine ⟨last,id,front,state,hit,names,saved,locals,miss _ ?_ ?_,miss _ ?_ ?_,
    absent _ ?_ ?_,skip _ ?_ ?_,empty _ ?_ ?_⟩
  all_goals first
    | unfold Syntax.Inside; decide
    | simp [first,second,xs,ys,FieldLt.marks,three,five,four,six]

end Pipeline.Surface.Tr.Fragment.Witness.Arguments
