import Pipeline.Surface.Tr.FragmentComplete
import Pipeline.Surface.Tr.Whole.Selection
import Pipeline.Surface.Tr.FragmentRequestModel
import Pipeline.Surface.Tr.FragmentTypeOk

/-! # Experimental F0019 / #248. Source and checker boundary for whole models.

The source inventory is independent of body coverage. In particular extra
helper declarations are permitted, extra requests are not. Check the actual
recording frontend and require its tables to agree with the selected source
sites. Nothing in Valid runs a translator or mentions target terms. -/

namespace Pipeline.Surface.Tr.Fragment.Whole
open _root_.Surface _root_.Surface.Check Inventory
open Capture (requested refsFor)

structure Input where
  file : SourceFile
  model : ModelItem
  spec : SpecItem
  before : Entries
  after : Entries
  paths : Paths
  src : Source
  id : Nat
  st : St

def Found (st : St) (p : _root_.Surface.Path) (b : Binding) :=
  st.fnDefs.get? (Paths.key p) = some (b.decl, 0)

structure Valid (g : Graph) (m : String) (p : Input) : Prop where
  source : Selection g m p.file p.model p.spec
  identity : Identity p.st p.file p.model
  name : p.model.name.text = m
  base : p.model.base = none
  record : ∃ r, (p.file.ast.items.filterMap fun | .struct s => some s | _ => none) = [r] ∧
    schema r [] = some p.src.layout
  fields : p.src.layout.fields = [("n",.int)]
  plan : Plan p.file p.src p.model p.spec p.before p.after p.paths
  checked : Check.checkModel g m true = .ok p.st
  plain : NamedLt.Plain p.st
  root : p.st.units[0]!.pre = ""
  entries : p.st.model.entries = p.model.entries
  spec : p.st.specs.get? p.spec.name.text = some (p.spec,0)
  refs : p.paths.Resolved p.st
  init : Found p.st p.paths.init p.src.init
  next : Found p.st p.paths.next p.src.next
  allow : Found p.st p.paths.allow p.src.constraint
  safe : Found p.st p.paths.safe p.src.invariant
  state : p.st.stateTy = some (.def_ p.id)
  slot : p.st.types[p.id]? = some ⟨p.src.layout.state, Capture.state⟩
  unit : p.st.typeUnits[p.id]? = some 0

variable {g : Graph} {m : String} {p : Input}

/-- The same model and spec are selected in syntax and checker tables.
No premise mentions the result of translating the graph. -/
theorem Valid.selection (v : Valid g m p) :
    select? g m = some (p.file,p.model,p.spec) ∧ Identity p.st p.file p.model ∧
    p.st.model.entries = p.model.entries ∧
    p.st.specs.get? p.spec.name.text = some (p.spec,0) := by
  obtain ⟨_,used,named⟩ := v.plan.targets.spec
  exact ⟨v.source.resolve used named,v.identity,v.entries,v.spec⟩

private theorem reference {st : St} {path : _root_.Surface.Path} {b : Binding}
    (rec : Paths.Recorded st path) (hit : Found st path b)
    (name : path.segments.map (·.text) = b.path) (loc : Span) :
    refFn st (.mk (.path path) loc) = .ok b.resolved := by
  rw [rec.ref hit, Paths.key, name]
  rfl

theorem Valid.inventory (v : Valid g m p) :
    Result p.src p.paths p.id (p.before ++ p.spec.entries ++ p.after) p.st := by
  have h := v.plan
  have entries := h.expansion.entries v.entries v.root v.spec
  have pred {path : _root_.Surface.Path} {b : Binding} {key : String}
      (rec : Paths.Recorded p.st path) (hit : Found p.st path b)
      (name : path.segments.map (·.text) = b.path)
      (other : key ≠ "init" ∧ key ≠ "next")
      (slot : ∃ e loc, settingIn p.model.entries key = some e ∧ listOf e = [.mk (.path path) loc]) :
      Predicate p.st key b := by
    obtain ⟨e,loc,found,form⟩ := slot
    have settingEq : setting p.st key = some e := by
      rw [setting, entriesOf, entries]
      exact (h.expansion.local_setting other).trans found
    refine ⟨_, ?_, reference rec hit name loc⟩
    rw [refsFor, settingEq]
    exact form
  refine ⟨entries, v.refs, v.plain.effects, v.state, h.stateful v.entries, ?_,
    reference v.refs.init v.init h.selected.initName,
    reference v.refs.next v.next h.selected.nextName,
    pred v.refs.allow v.allow h.selected.allowName (by decide) h.allow,
    pred v.refs.safe v.safe h.selected.safeName (by decide) h.safe,
    h.deadlock_on entries, ?_, h.expansion.ignored entries⟩
  · obtain ⟨_, first⟩ := h.first
    obtain ⟨_, step⟩ := h.step
    have i := (h.expansion.action (.inl rfl)).trans first
    have n := (h.expansion.action (.inr rfl)).trans step
    have a := v.refs.init
    have b := v.refs.next
    have ai := v.init
    have bn := v.next
    unfold Paths.Recorded at a b
    unfold Found at ai bn
    simp only [behaviorOf, entries, Bind.bind, Except.bind, i, n, refPath, pure, Except.pure,
      a, b, ai, bn, v.plain.effects, requested]
    rw [Paths.key, Paths.key, h.selected.initName, h.selected.nextName]
    have shape := h.targets.init.shape
    rw [← h.selected.initName] at shape
    generalize p.paths.init = path at shape ⊢
    obtain ⟨parts, loc⟩ := path
    cases parts with
    | nil => simp at shape
    | cons x rest =>
      cases rest with
      | nil => simp [v.state, v.slot]
      | cons y tail =>
        simp at shape
        rw [shape.2.2]
        simp [shape.1]
  · intro key other
    rw [setting, entriesOf, entries]
    exact h.expansion.no_other other

def Translates (g : Graph) (m : String) (src : Source) : Prop :=
  ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
    t.model.M.Typed t.model.S ∧ Retains src st t

/-- Only the four body obligations depend on a body grammar. -/
theorem Valid.assemble (v : Valid g m p) {i n c a}
    (first : stepActOf p.st .int p.src.init.resolved (fun _ => none) false = .ok i)
    (step : stepActOf p.st .int p.src.next.resolved (Model.selfTy .int) true = .ok n)
    (allow : statePredFn p.st .int (fun _ => none) p.src.constraint.resolved = .ok c)
    (safe : statePredFn p.st .int (fun _ => none) p.src.invariant.resolved = .ok a) :
    Translates g m p.src := by
  have front : Front.run g m = .ok p.st := by rw [Front.run, v.checked]; rfl
  have r := v.inventory
  have state := Capture.state_of v.state v.plain.clear v.slot
  have range := Capture.type_ok_of v.plain.clear v.slot v.unit
  obtain ⟨t, tr, ty, target⟩ := r.model state range first step allow safe
  have full := r.with_names tr (by rw [ty]; exact state) (by rw [ty]; exact range)
  have accepted := accept_iff.mpr ⟨p.file,p.st,v.source.entry,front,full,by
    simp only [disciplineOf, boundOf, v.plain.effects]; rfl⟩
  refine ⟨p.st, Capture.withNames t p.src, front, full, accepted, t.ok, ?_⟩
  obtain ⟨model, s, ok⟩ := t
  change s = .int at ty
  subst s
  refine ⟨_,_,_,_,first,step,allow,safe,target,?_⟩
  repeat constructor

end Pipeline.Surface.Tr.Fragment.Whole
