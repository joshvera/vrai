import Pipeline.Surface.Tr.Whole2.Batch

/-! Select a checked unit in place. The spelling of both qualified
references, their declaration units and the source of the spec are retained.
Other declarations in the root and imported units are unconstrained. -/

namespace Pipeline.Surface.Tr.Fragment.Whole2
open _root_.Surface TypedTLA

abbrev Entries := Inventory.Entries

structure Ref where
  owner : Ident
  member : Ident
  pathSpan : Span
  valueSpan : Span
  keySpan : Span
  settingSpan : Span
  decl : SFn
  unit : Nat
  key : String

def Ref.path (x : Ref) : _root_.Surface.Path := ⟨[x.owner,x.member],x.pathSpan⟩
def Ref.entry (x : Ref) (k : String) : _root_.Surface.ModelEntry :=
  .set ⟨k,x.keySpan⟩ (.mk (.path x.path) x.valueSpan) x.settingSpan

def Ref.resolved (x : Ref) : ResolvedFn := (x.decl,x.unit,x.key)

structure Ref.Installed (g : Graph) (st : Check.St) (u : Nat) (x : Ref) : Prop where
  source : ∃ f, ∃ o : Ident, g.files[x.unit]? = some f ∧ (some o,x.decl) ∈ f.ast.items.flatMap headers ∧
    o.text = x.owner.text ∧ x.decl.name.text = x.member.text
  action : x.decl.kind = .action
  site : st.resAt.get? (u,x.pathSpan.lo,x.pathSpan.hi) = some (.fn x.key)
  table : st.fnDefs.get? x.key = some (x.decl,x.unit)

structure Flag where
  key : Span
  value : Span
  setting : Span
  on : Bool

def flags : Option Flag → Entries
  | none => []
  | some d => [.set ⟨"deadlock",d.key⟩ (.mk (.bool d.on) d.value) d.setting]

structure Plan where
  init : Ref
  next : Ref
  flag : Option Flag
  layout : Schema

def Plan.actions (p : Plan) : Entries := [p.init.entry "init",p.next.entry "next"]
def Plan.entries (p : Plan) : Entries := p.actions ++ flags p.flag
def Plan.deadlock (p : Plan) := (p.flag.map (·.on)).getD true
def Plan.request (p : Plan) (u : Nat) : Behavior :=
  ⟨u,p.init.owner.text,p.init.resolved,p.next.resolved⟩

inductive Uses (g : Graph) (st : Check.St) (p : Plan) : Nat → Prop where
  | direct (entries : st.model.entries = p.entries) : Uses g st p 0
  | named {u} (f : SourceFile) (s : SpecItem) (q : _root_.Surface.Path) (loc : Span)
      (file : g.files[u]? = some f) (declared : .spec s ∈ f.ast.items)
      (entries : st.model.entries = .spec q loc :: flags p.flag)
      (lookup : (Check.findSpec q).run { st with cur := 0 } = .ok ((s,u),{ st with cur := 0 }))
      (actions : s.entries = p.actions) : Uses g st p u

structure Selected (j : Job Plan) (st : Check.St) (u : Nat) : Prop where
  entry : ∃ f m, j.graph.files.head? = some f ∧ m ∈ Effects.models f.ast ∧
    m.name.text = j.name ∧ m.base = none ∧ st.model.entries = m.entries
  listed : j.name ∈ j.graph.models
  checked : Check.checkModel j.graph j.name true = .ok st
  plain : NamedLt.Plain st
  uses : Uses j.graph st j.source u
  init : j.source.init.Installed j.graph st u
  next : j.source.next.Installed j.graph st u
  owner : st.units[j.source.init.unit]!.pre ++ j.source.init.owner.text = j.source.layout.state
  receiver : j.source.next.owner.text = j.source.init.owner.text ∧ j.source.next.unit = j.source.init.unit
  record : ∃ f r enums, j.graph.files[j.source.init.unit]? = some f ∧ .struct r ∈ f.ast.items ∧
    (∀ e ∈ enums, .type e ∈ f.ast.items) ∧ schema r enums = some { j.source.layout with state := j.source.init.owner.text }

variable {j : Job Plan} {st : Check.St} {u : Nat} {g : Graph} {p : Plan}

theorem Uses.expanded (h : Uses g st p u) :
    entriesIn st = .ok (p.entries,u) ∧ stateless st = false := by
  cases h with
  | direct entries =>
    rw [entriesIn,stateless,entries,Plan.entries,Plan.actions]
    cases p.flag <;> constructor <;> rfl
  | named f s q loc _ _ entries lookup actions =>
    rw [entriesIn,stateless,entries]
    dsimp only
    rw [List.forIn_cons]
    dsimp only
    rw [lookup]
    simp only [Except.mapError,Bind.bind,Except.bind,pure,Except.pure,actions]
    unfold Plan.entries Plan.actions
    cases p.flag <;> constructor <;> rfl

theorem Selected.behavior (v : Selected j st u) :
    behaviorOf st = .ok (j.source.request u) := by
  have first : settingIn j.source.entries "init" =
      some (.mk (.path j.source.init.path) j.source.init.valueSpan) := by
    unfold Plan.entries Plan.actions
    cases j.source.flag <;> rfl
  have step : settingIn j.source.entries "next" =
      some (.mk (.path j.source.next.path) j.source.next.valueSpan) := by
    unfold Plan.entries Plan.actions
    cases j.source.flag <;> rfl
  simp only [behaviorOf,v.uses.expanded.1,Bind.bind,Except.bind,first,step,refPath,
    pure,Except.pure,Ref.path,v.init.site,v.init.table,v.next.site,v.next.table,v.plain.effects]
  rfl

end Pipeline.Surface.Tr.Fragment.Whole2
