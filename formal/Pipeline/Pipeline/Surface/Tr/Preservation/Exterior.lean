import Pipeline.Surface.Tr.Preservation.ScalarVerdict

/-! # Experimental #249, the declarations surrounding a scalar implementation

Separate the byte layout of the type, struct, spec and model from the
four methods. The entry path and model token vary independently of method spans.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.BlockAt
open _root_.Surface
open Fragment.Witness (ident ty path)

structure ReferenceSites where
  owner : Nat
  method : Nat
  span : Span

def ReferenceSites.term (r : ReferenceSites) (name : String) : SExpr :=
  .mk (.path ⟨[ident "S" r.owner, ident name r.method], r.span⟩) r.span

structure SettingSites where
  key : Nat
  ref : ReferenceSites
  span : Span

structure Outer where
  selection : InputFile
  enumSpan : Span
  enumName : Nat
  tagA : Nat
  armA : Span
  tagB : Nat
  armB : Span
  structSpan : Span
  state : Nat
  field : Span
  label : Nat
  typeAt : Nat
  specSpan : Span
  behavior : Nat
  init : SettingSites
  next : SettingSites
  modelSpan : Span
  demo : Nat
  target : Nat
  targetSpan : Span
  constraints : SettingSites
  constraintSeq : Span
  invariants : SettingSites
  invariantSeq : Span
  deadlock : Nat
  flag : Span
  setting : Span

namespace Outer
def standard : Outer :=
  ⟨.demo,⟨0,16⟩,5,11,⟨11,12⟩,15,⟨15,16⟩,⟨17,36⟩,24,⟨28,34⟩,28,31,
   ⟨315,365⟩,320,⟨331,⟨338,341,⟨338,346⟩⟩,⟨331,347⟩⟩,⟨348,⟨355,358,⟨355,362⟩⟩,⟨348,363⟩⟩,
   ⟨366,482⟩,372,390,⟨383,399⟩,⟨404,⟨419,422,⟨419,429⟩⟩,⟨404,431⟩⟩,⟨418,430⟩,
   ⟨436,⟨450,453,⟨450,457⟩⟩,⟨436,459⟩⟩,⟨449,458⟩,464,⟨475,479⟩,⟨464,480⟩⟩

variable (d : Outer)
def variant : TypeItem :=
  ⟨ident "E" d.enumName, [], .variant [⟨ident "A" d.tagA, .none, d.armA⟩,
    ⟨ident "B" d.tagB, .none, d.armB⟩], d.enumSpan⟩

def record : StructItem :=
  ⟨ident "S" d.state, [], [⟨ident "n" d.label, ty "Int" d.typeAt, d.field⟩], [], d.structSpan⟩

def spec : SpecItem := ⟨ident "behavior" d.behavior, [
  .set (ident "init" d.init.key) (d.init.ref.term "start") d.init.span,
  .set (ident "next" d.next.key) (d.next.ref.term "step") d.next.span], d.specSpan⟩

def model : ModelItem := ⟨ident d.selection.key d.demo, none, [
  .spec (path "behavior" d.target) d.targetSpan,
  .set (ident "constraints" d.constraints.key)
    (.mk (.seq [d.constraints.ref.term "allowed"]) d.constraintSeq) d.constraints.span,
  .set (ident "invariants" d.invariants.key)
    (.mk (.seq [d.invariants.ref.term "safe"]) d.invariantSeq) d.invariants.span,
  .set (ident "deadlock" d.deadlock) (.mk (.bool true) d.flag) d.setting], d.modelSpan⟩

def file (i : ImplItem) : SourceFile :=
  ⟨d.selection.entry, some "capture", ⟨[.type d.variant,.struct d.record,.impl i,.spec d.spec,.model d.model]⟩⟩

def graph (i : ImplItem) : Graph :=
  ⟨d.selection.entry,".",[d.selection.key],[(d.selection.key,none)],[d.file i]⟩

/-- Check only the four surrounding items, excluding the implementation. -/
def placed : Bool :=
  wellFormed ⟨d.selection.entry,".",[d.selection.key],[(d.selection.key,none)],
    [⟨d.selection.entry,some "capture",⟨[.type d.variant,.struct d.record,.spec d.spec,.model d.model]⟩⟩]⟩

theorem read_eq (i : ImplItem) : read (d.graph i) d.selection.key = read (Witness.withMethods i) "demo" := by
  have same (fs) : requests fs d.spec d.model = requests fs Witness.spec Witness.model := by
    unfold requests
    simp only [model,ident,d.selection.shortName]
    rfl
  unfold graph file Witness.withMethods read
  simp only [List.filterMap_cons,List.filterMap_nil,List.flatMap_cons,List.flatMap_nil,
    List.mapM_cons,List.mapM_nil]
  simp only [same,show d.model.name.text = d.selection.key from rfl,beq_self_eq_true]
  rfl

/-- Isolate the implementation check for reuse when its neighbors move. -/
def single (i : ImplItem) : Bool :=
  wellFormed ⟨"capture.spock",".",["demo"],[("demo",none)],
    [⟨"capture.spock",some "capture",⟨[.impl i]⟩⟩]⟩

private theorem insert_item {walk : Nat → List (Option Span) → Option Nat}
    {a b i c e : Option Span} {left middle right : Span}
    (stop : ∀ n, walk n [] = some n)
    (miss : ∀ n xs, walk n (none :: xs) = none)
    (hit : ∀ n p xs, walk n (some p :: xs) =
      (do guard (n ≤ p.lo && p.lo < p.hi); walk p.hi xs))
    (hb : ∀ z, b = some z → left = z)
    (hi : ∀ z, i = some z → middle = z)
    (hc : ∀ z, c = some z → right = z) :
    (walk 0 [a,b,i,c,e]).isSome ↔ (walk 0 [a,b,c,e]).isSome ∧
      (walk 0 [i]).isSome ∧ left.hi ≤ middle.lo ∧ middle.hi ≤ right.lo := by
  have cons (n : Nat) (p : Span) xs :
      (walk n (some p :: xs)).isSome = true ↔
      n ≤ p.lo ∧ p.lo < p.hi ∧ (walk p.hi xs).isSome = true := by
    rw [hit]
    by_cases h : n ≤ p.lo ∧ p.lo < p.hi
    · simp [guard,h.1,h.2]
    · simp [guard,h,failure,and_assoc.symm]
  cases a with
  | none => simp [miss]
  | some a =>
    cases b with
    | none => simp [cons,miss]
    | some b =>
      obtain rfl := hb b rfl
      cases i with
      | none => simp [cons,miss]
      | some i =>
        obtain rfl := hi i rfl
        cases c with
        | none => simp [cons,miss]
        | some c =>
          obtain rfl := hc c rfl
          simp only [cons,stop,Option.isSome_some]
          constructor
          · rintro ⟨x,y,l,m,u,v,w,z,t⟩
            exact ⟨⟨x,y,l,m,by omega,z,t⟩,⟨by omega,v,trivial⟩,u,w⟩
          · rintro ⟨⟨x,y,l,m,_,z,t⟩,⟨_,v,_⟩,u,w⟩
            exact ⟨x,y,l,m,u,v,w,z,t⟩

theorem separate (i : ImplItem) : wellFormed (d.graph i) ↔ d.placed ∧ single i ∧
    d.structSpan.hi ≤ i.span.lo ∧ i.span.hi ≤ d.specSpan.lo := by
  simp only [graph,file,wellFormed,placed,single,List.map_cons,List.map_nil,Bool.and_eq_true]
  have root : (!"capture.spock".isEmpty) = true ∧ ("capture.spock" == "capture.spock") = true := by decide
  have selected : (!d.selection.entry.isEmpty) = true ∧ (d.selection.entry == d.selection.entry) = true :=
    by simp [d.selection.nonempty]
  simp only [and_iff_right root,and_iff_right selected]
  refine insert_item (by intro n; rfl') (by intro n xs; rfl') (by intro n p xs; rfl') ?_ ?_ ?_
  · intro z h
    change (do
      guard (d.structSpan.lo < d.structSpan.hi)
      let k ← (_ : Option Nat)
      guard (k ≤ d.structSpan.hi)
      return d.structSpan : Option Span) = some z at h
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
    obtain ⟨_,_,_,_,_,_,eq⟩ := h
    exact eq
  · intro z h
    change (do
      guard i.bounds.isEmpty
      guard (i.span.lo < i.span.hi)
      let k ← (_ : Option Nat)
      guard (k ≤ i.span.hi)
      return i.span : Option Span) = some z at h
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
    obtain ⟨_,_,_,_,_,_,_,_,eq⟩ := h
    exact eq
  · intro z h
    change (do
      guard (d.specSpan.lo < d.specSpan.hi)
      let k ← (_ : Option Nat)
      guard (k ≤ d.specSpan.hi)
      return d.specSpan : Option Span) = some z at h
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
    obtain ⟨_,_,_,_,_,_,eq⟩ := h
    exact eq

end Outer
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.BlockAt
