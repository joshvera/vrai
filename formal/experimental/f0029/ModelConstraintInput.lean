import ModelCheck

namespace F0029.Frame
open Surface

/-- A final state-constraint entry, keeping each selected occurrence. -/
structure Filters where
  slot : Slot
  refs : List Ref
  listSpan : Span

def Filters.entry (c : Filters) :=
  c.slot.entry "constraints" (.mk (.seq (c.refs.map Ref.expr)) c.listSpan)

def splitLast (entries : List ModelEntry) : Option (List ModelEntry × Filters) := do
  let .set p (.mk (.seq rs) u) d :: rest := entries.reverse | none
  guard (p.text == "constraints" && !rs.isEmpty)
  return (rest.reverse,⟨⟨p.span,d⟩,← refs? rs,u⟩)

theorem split_exact (h : splitLast es = some (xs,c)) :
    es = xs ++ [c.entry] := by
  unfold splitLast at h
  split at h <;> try contradiction
  rename_i a rs u d rest e
  obtain ⟨_,key,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ys,eq,h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  simp [guard] at key
  have r := congrArg List.reverse e
  simp only [List.reverse_reverse,List.reverse_cons] at r
  simpa [Filters.entry,Slot.entry,← key.1,refs_iff.mp eq] using r

/-- Factor only the selected model's final entry. No declaration or other
model is removed. The plain frontend continues to refuse this graph. -/
def coreGraph (g : Graph) (f : SourceFile) (name : String) (es : List ModelEntry) : Graph :=
  let items := f.ast.items.map fun
    | .model m => if m.name.text == name then Item.model {m with entries := es} else .model m
    | item => item
  {g with files := [{f with ast := ⟨items⟩}]}

structure Filtered where
  base : Graph
  filters : Filters

def selectFiltered (g : Graph) (name : String) : Option Filtered := do
  let [f] := g.files | none
  guard (f.path == g.entry)
  let [m] := named f.ast.items name | none
  guard m.base.isNone
  let (es,c) ← splitLast m.entries
  return ⟨coreGraph g f name es,c⟩

theorem remap (items : List Item) (name : String) (es : List ModelEntry) :
    named (items.map fun
      | .model m => if m.name.text == name then Item.model {m with entries := es} else .model m
      | item => item) name =
    (named items name).map fun m => {m with entries := es} := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    cases item <;> simp [named] at ih ⊢ <;> try exact ih
    rename_i m
    by_cases h : m.name.text = name <;> simp [h,ih]

theorem filtered_exact (origin : selectFiltered g name = some b)
    (sel : Selected b.base name) :
    ∃ f m, g.files = [f] ∧ f.path = g.entry ∧ named f.ast.items name = [m] ∧
      m.base = none ∧ m.entries = sel.header.entries ++ [b.filters.entry] ∧
      b.base = coreGraph g f name sel.header.entries := by
  unfold selectFiltered at origin
  split at origin <;> try contradiction
  rename_i f one
  obtain ⟨_,path,origin⟩ := Option.bind_eq_some_iff.mp origin
  split at origin <;> try contradiction
  rename_i m found
  obtain ⟨_,base,origin⟩ := Option.bind_eq_some_iff.mp origin
  obtain ⟨⟨es,c⟩,cut,origin⟩ := Option.bind_eq_some_iff.mp origin
  cases Option.some.inj origin
  simp [guard] at path base
  have h := sel.origin
  simp only [selectInput,coreGraph,remap,found,List.map_cons,List.map_nil] at h
  simp [guard,path,base] at h
  have he := input_exact h
  exact ⟨f,m,one,path,found,base,(split_exact cut).trans
    (congrArg (· ++ [c.entry]) he),congrArg (coreGraph g f name) he⟩

end F0029.Frame
