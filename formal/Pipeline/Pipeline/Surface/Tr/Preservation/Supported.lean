import Pipeline.Surface.Tr.Preservation.CopyInput

/-!
# Experimental #249, source evidence across choice boundaries

The last index collects the block endpoints proved by the syntax walk.
The legacy flag requests an additional Alternatives witness at the root.
General branches, including choices after integer prefixes, can instead
go directly through DirectIn.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
open _root_.Surface LocalTail

inductive Supported (s : Schema) :
    Bool → Env → Nat → List SExpr → Writes → Prop → Prop where
  | nil {legacy env d} : Supported s legacy env d [] ⟨[],[]⟩ True
  | read {env d es w room} (pos : Nat) (rest : Supported s true env d es w room) :
      Supported s true env d (readX pos :: es) ((localResult pos).thenWrite w) room
  | leaf {env d e u es w room} (head : Leaf e u) (rest : Supported s false env d es w room) :
      Supported s false env d (e :: es) (u.thenWrite w) room
  | named {legacy env out d start stop pos ss f es w room} (z : String) (ok : LocalName z)
      (pre : IntegerPrefix s d env out ss f) (rest : Supported s legacy env (d+1) es w room) :
      Supported s legacy env (d+1) (blockAt ⟨start,stop⟩ (ss,readName z pos) :: es)
        ((f (nameResult z pos)).thenWrite w) (nameEnd z pos < stop ∧ room)
  | fork {legacy env d a as u inner es w room} (p : Span)
      (children : Supported s false env d (a::as) u inner)
      (rest : Supported s legacy env (d+1) es w room) :
      Supported s legacy env (d+1) (anyAt p (a::as) :: es) (u.thenWrite w) (inner ∧ room)
  | after {env out d start stop ss f a as u inner es w room} (p : Span)
      (pre : IntegerPrefix s (d+1) env out ss f)
      (children : Supported s false out d (a::as) u inner)
      (rest : Supported s false env (d+2) es w room) :
      Supported s false env (d+2) (blockAt ⟨start,stop⟩ (ss,anyAt p (a::as)) :: es)
        ((f u).thenWrite w) (p.hi < stop ∧ inner ∧ room)

variable {s : Schema} {legacy : Bool} {env : Env} {d j : Nat} {p : Span}
  {es : List SExpr} {w : Writes} {room : Prop} {ns : List String}

/-- Only the children of a prefixed choice inherit its new bindings.
Every sibling starts with the original names, size charge and fuel. -/
theorem Supported.derive (tree : Supported s legacy env d es w room) (cover : Covers ns env)
    (inputs : ∀ e ∈ es, InputIn s env j d e) (sites : ∀ e ∈ es, Syntax.Located p e) :
    room ∧ Branches ns es w ∧ (legacy = true → ns = ["x"] → Alternatives es w) := by
  induction tree generalizing j p ns with
  | nil => exact ⟨trivial,.nil,fun _ _ => .nil⟩
  | read pos _ ih =>
    obtain ⟨bounds,tail,alt⟩ := ih cover (List.forall_mem_cons.mp inputs).2 (List.forall_mem_cons.mp sites).2
    exact ⟨bounds,.cons (.read pos) tail,fun h eq => .cons (.read pos) (alt h eq)⟩
  | leaf head _ ih =>
    obtain ⟨bounds,tail,_⟩ := ih cover (List.forall_mem_cons.mp inputs).2 (List.forall_mem_cons.mp sites).2
    exact ⟨bounds,.cons head tail,by simp⟩
  | named z ok pre _ ih =>
    obtain ⟨input,more⟩ := List.forall_mem_cons.mp inputs
    obtain ⟨loc,later⟩ := List.forall_mem_cons.mp sites
    obtain ⟨_,shape,_,_⟩ := pre.derive input.source_loop cover
    have placed (u : Writes) := (shape u).place (prefix_sites loc)
    obtain ⟨bounds,tail,alt⟩ := ih cover more later
    refine ⟨⟨block_room loc,bounds⟩,.named z ok (placed _) (block_room loc) tail,?_⟩
    rintro h rfl
    exact .cons (.lexical z ok (placed _) (block_room loc)) (alt h rfl)
  | fork sp _ _ children ih =>
    obtain ⟨input,more⟩ := List.forall_mem_cons.mp inputs
    obtain ⟨loc,later⟩ := List.forall_mem_cons.mp sites
    obtain ⟨inner,branches,_⟩ := children cover input.children.2.2
      (fun e mem => (choice_placed loc e mem).1)
    obtain ⟨bounds,tail,alt⟩ := ih cover more later
    refine ⟨⟨inner,bounds⟩,.fork sp branches tail,?_⟩
    rintro h rfl
    exact .choice sp branches (alt h rfl)
  | after sp pre _ _ children ih =>
    obtain ⟨input,more⟩ := List.forall_mem_cons.mp inputs
    obtain ⟨loc,later⟩ := List.forall_mem_cons.mp sites
    obtain ⟨_,shape,scope,ret⟩ := pre.derive input.source_loop cover
    obtain ⟨inner,branches,_⟩ := children scope ret.children.2.2
      (fun e mem => (choice_placed loc.group e mem).1)
    obtain ⟨bounds,tail,_⟩ := ih cover more later
    exact ⟨⟨block_room loc,inner,bounds⟩,
      .after sp ((shape _).place (prefix_sites loc)) branches (block_room loc) tail,by simp⟩

theorem Supported.atRoot {req : InputFile} {src} (tree : Supported src.layout legacy [("x",.int),("self",.state)] 15 es w room)
    (v : Valid (modelFor req es) req.key src) :
    room ∧ Branches ["x"] es w ∧ (legacy = true → Alternatives es w) := by
  obtain ⟨bounds,branches,alt⟩ := tree.derive (j := 0) Covers.start (inputs v).2.2.2
    (fun e mem => (root_placed v e mem).1)
  exact ⟨bounds,branches,fun h => alt h rfl⟩

/-- Recover the step trace from the same scoped traversal in both modes.
The extra root witness is available only for the legacy grammar. -/
theorem Supported.trace {req : InputFile} {src} (tree : Supported src.layout legacy [("x",.int),("self",.state)] 15 es w room)
    (v : Valid (modelFor req es) req.key src) :
    room ∧ (legacy = true → Arms 143 es w) ∧ 1 ≤ es.length ∧ es.length ≤ 8 ∧
      Trace [lexicalLet] (choiceOf es) (w.types ++ sumWrites) w.names := by
  obtain ⟨bounds,branches,alt⟩ := tree.atRoot v
  obtain ⟨enums,min,max,each⟩ := inputs v
  have field : src.layout.fields.lookup "n" = some .int := by
    rw [(Witness.select_methods (template v)).fields]
    rfl
  have ranges := root_ranges v
  exact ⟨bounds,fun h => (alt h).place ranges,min,max,
    ((branches.place ranges).atRoot enums field each).trace⟩

theorem Supported.resolved {req : InputFile} {src} (tree : Supported src.layout legacy [("x",.int),("self",.state)] 15 es w room)
    (v : Valid (modelFor req es) req.key src) :
    room ∧ 1 ≤ es.length ∧ es.length ≤ 8 ∧ Resolved (name := req.key) (modelFor req es) src (w.types ++ sumWrites) w.names := by
  obtain ⟨bounds,_,min,max,step⟩ := tree.trace v
  exact ⟨bounds,min,max,step.resolved v⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
