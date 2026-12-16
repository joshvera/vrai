import Pipeline.Surface.Tr.FragmentAndWitness

/-! # Experimental F0019 / #248, mixed ordinary and synthetic receiver predicates -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Blend
open _root_.Surface Inventory

def five : FieldLt := ⟨⟨319,323⟩, ident "count" 324, ⟨319,329⟩, 5, ⟨332,333⟩, ⟨319,333⟩⟩
def four : FieldLt := ⟨⟨362,366⟩, ident "count" 367, ⟨362,372⟩, 4, ⟨375,376⟩, ⟨361,377⟩⟩
def six : FieldLt := ⟨⟨383,387⟩, ident "count" 388, ⟨383,393⟩, 6, ⟨396,397⟩, ⟨382,398⟩⟩

def chain : _root_.Surface.Expr :=
  .mk (.binary .and
    (.mk (.binary .and (Receiver.three.term .selfValue) (.mk (.bool true) ⟨311,315⟩)) ⟨293,315⟩)
    (five.term .selfValue)) ⟨293,333⟩

def same : _root_.Surface.Expr :=
  .mk (.binary .eq (four.term .selfValue)
    (.mk (.unary .not (six.term .selfValue)) ⟨381,398⟩)) ⟨361,398⟩

def first : TypeWrites :=
  (⟨293,333⟩,.flag) :: (five.marks ++ (⟨311,315⟩,.flag) :: Receiver.three.marks)

def second : TypeWrites :=
  (⟨361,398⟩,.flag) :: (((⟨381,398⟩,.flag) :: six.marks) ++ four.marks)

theorem conjunction : Mixed chain first first.tail 5 :=
  .conj _ (.conj _ (.lt Receiver.three) (.lit true _)) (.lt five)

theorem equality : Mixed same second second 5 :=
  .equal _ (.lt four) (.neg _ (.lt six))

def allow : _root_.Surface.FnItem :=
  { Receiver.allow with body := .mk [] chain ⟨291,335⟩, span := ⟨266,335⟩ }

def safe : _root_.Surface.FnItem := ⟨false, .fn, ident "plain" 339, receiver 345, [],
  ty "Bool" 354, .mk [] same ⟨359,400⟩, ⟨336,400⟩, []⟩

def impl : ImplItem :=
  { Receiver.impl with span := ⟨255,402⟩, items := [allow,safe] }

def spec : SpecItem := ⟨ident "pathfinder" 408, [
  .set (ident "next" 421) (ref "__law_advance" 428) ⟨421,442⟩,
  .set (ident "init" 443) (ref "__law_reset" 450) ⟨443,462⟩], ⟨403,464⟩⟩

def file : SourceFile := ⟨"mixed.spock", some "mixed", ⟨[
  .model Receiver.model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100, ty "Int" 107, ⟨100,110⟩⟩], [], ⟨87,112⟩⟩,
  .fn Mono.reset, .fn Mono.advance, .impl impl, .spec spec]⟩⟩

def graph : Graph := ⟨"mixed.spock", ".", ["tiny"], [("tiny", none)], [file]⟩

theorem outside : ¬ WithFormulas (some impl.ty,allow) := by
  intro prev
  rcases prev with ((old | ⟨r,_,body⟩) | ⟨e,ps,qs,n,outer,shape,tree⟩)
  · obtain ⟨c⟩ := old
    cases c with
    | literal _ act | binding _ act | copy _ _ act => cases act
    | comparison _ shape => cases shape.self
    | visit v =>
      cases v with
      | receiver act | parameter act => cases act
      | predicate _ shape nest => cases nest <;> cases shape
  · cases body
  · cases shape
    cases tree with
    | conj _ _ right => cases right

theorem inputs :
    (∃ src, Valid graph "tiny" src) ∧
    (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, WithMixed h) ∧
    ¬ (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, WithFormulas h) := by
  refine ⟨?_, ?_, fun old => outside (old file (.head _) _ (.tail _ (.tail _ (.head _))))⟩
  · simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  · intro f hf
    obtain rfl : f = file := List.mem_singleton.mp hf
    change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),(some impl.ty,allow),(some impl.ty,safe)] :
      List Header), WithMixed h
    simp only [List.forall_mem_cons, List.not_mem_nil]
    exact ⟨.inl (.inl (.inl ⟨.binding Mono.binding rfl (sp := ⟨141,172⟩) rfl⟩)),
      .inl (.inl (.inl ⟨.copy Mono.copy Mono.param rfl (sp := ⟨211,254⟩) rfl⟩)),
      .inr ⟨chain,_,_,_,⟨291,335⟩,rfl,conjunction⟩, .inr ⟨same,_,_,_,⟨359,400⟩,rfl,equality⟩,
      fun _ bad => bad.elim⟩

theorem recordings :
    ∃ last id, Front.run graph "tiny" = .ok last ∧ last.stateTy = some (.def_ id) ∧
      let a := NamedLt.bound (some impl.ty,allow) last
      let b := NamedLt.bound (some impl.ty,safe) last
      Mixed.Reads id a first ∧ a.tyAtRec a.unit ⟨293,315⟩ = none ∧ Mixed.Reads id b second := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := inputs
  have mem : (some impl.ty,allow) ∈ file.ast.items.flatMap headers := .tail _ (.tail _ (.head _))
  have mem' : (some impl.ty,safe) ∈ file.ast.items.flatMap headers := .tail _ (.tail _ (.tail _ (.head _)))
  obtain ⟨last,id,front,state,_,hit,miss⟩ := mixed_reads v (f := file) (.head _) forms mem
    (outer := ⟨291,335⟩) rfl conjunction
  obtain ⟨other,j,run,ty,_,saved,_⟩ := mixed_reads v (f := file) (.head _) forms mem'
    (outer := ⟨359,400⟩) rfl equality
  rw [front] at run
  cases run
  rw [state] at ty
  cases ty
  refine ⟨last,id,front,state,hit,miss _ (by unfold Syntax.Inside; decide) ?_,?_⟩
  · simp [first,FieldLt.marks,Receiver.three,five]
  · exact saved

end Pipeline.Surface.Tr.Fragment.Witness.Blend
