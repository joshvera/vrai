import Pipeline.Surface.Tr.Whole.Selection
import Pipeline.Surface.Tr.Whole.Records.Model

/-! F0019 / #248. The model supplies labels in binding order. The checker
allocates types in declaration order, and numbers each type from zero. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records
open _root_.Surface

namespace Atoms

structure Binding where
  pos : Nat
  ty : Ident
  values : List Ident
  span : Span
  id : Nat

def Binding.labels (d : Binding) := d.values.map (·.text)
def Binding.entry (d : Binding) : Nat × _root_.Surface.ModelEntry :=
  (d.pos,.atoms d.ty d.values d.span)

def bindings (es : List _root_.Surface.ModelEntry) :=
  es.zipIdx.filterMap fun
    | (e@(.atoms ..),i) => some (i,e)
    | _ => none

def requests (es : List _root_.Surface.ModelEntry) :=
  es.filter fun | .atoms .. => false | _ => true

def declarations (f : SourceFile) :=
  f.ast.items.filterMap fun
    | .type ⟨n,[],.atoms,_⟩ => some n.text
    | _ => none

/-- A spelling can occur in several types. Match the complete list of
occurrences, including positions, in the order of checker type allocation. -/
def occurrences (ds : List Binding) (label : String) : List (Nat × Nat) :=
  (ds.mergeSort (fun a b => a.id ≤ b.id)).flatMap fun d =>
    d.labels.zipIdx.filterMap fun (x,i) => if x == label then some (d.id,i) else none

structure Slot (st : Check.St) (d : Binding) : Prop where
  name : st.names.get? d.ty.text = some (.def_ d.id)
  home : st.typeUnits[d.id]? = some 0
  labels : st.types[d.id]? = some ⟨d.ty.text,.atoms d.labels⟩

structure Tables (st : Check.St) (ds : List Binding) : Prop where
  bases : st.atomBases = []
  slot : ∀ d ∈ ds, Slot st d
  index : ∀ d ∈ ds, ∀ x ∈ d.labels, st.atoms.get? x = some (occurrences ds x)

open TypedTLA

def domain {Φ Γ} (d : Binding) : Tm Φ Γ (.set .atom) :=
  setLit .atom ((List.range d.labels.length).map Tm.atomLit)

structure Meaning (st : Check.St) (d : Binding) : Prop where
  layout : Front.lay st Front.layDepth (.def_ d.id) = some .atom
  values : ∀ (k : Nat) Φ Γ (cx : Cx), cx.st = st →
    typeDom (k+2) Φ Γ cx (.def_ d.id) = .ok ⟨.set .atom,domain d⟩

theorem Meaning.binder {st d} (h : Meaning st d) {cx : Cx} (eq : cx.st = st)
    {sp} (hit : cx.patTyRec cx.unit sp = some (.def_ d.id)) (k : Nat) Φ Γ t :
    binderDom (k+3) Φ Γ cx sp (.type t) =
      .ok (⟨.set .atom,domain d⟩,.def_ d.id,true) := by
  rw [binderDom,hit]
  simp only [h.values k Φ Γ cx eq]
  rfl

theorem Tables.meaning {st ds} (h : Tables st ds) (plain : NamedLt.Plain st)
    {d} (mem : d ∈ ds) : Meaning st d := by
  have slot := (h.slot d mem).labels
  constructor
  · rw [Front.layDepth,Front.lay,plain.clear]
    simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte,slot]
    rfl
  · intro k Φ Γ cx eq
    simp only [typeDom,tyDom,eq,slot,h.bases]
    simp [domain,pure,Except.pure]

end Atoms


structure FromAtoms (ds : List Atoms.Binding) (g : Graph) (m : String) (p : Input) : Prop where
  unit : p.unit = 0
  root : p.st.units[0]!.pre = ""
  listed : m ∈ g.models
  source : ∃ f mo, g.files.head? = some f ∧ f.path = g.entry ∧
    modelsNamed f m = [mo] ∧ mo.name.text = m ∧ mo.base = none ∧
    Identity p.st f mo ∧ p.st.model.entries = mo.entries ∧
    (Atoms.declarations f).Perm (ds.map (·.ty.text))
  distinct : (ds.map (·.ty.text)).Nodup
  ids : (ds.map (·.id)).Nodup
  present : ds ≠ []
  inventory : Atoms.bindings p.st.model.entries = ds.map (·.entry)
  rest : Atoms.requests p.st.model.entries = p.entries
  tables : Atoms.Tables p.st ds

structure AtomDomains (st : Check.St) (ds : List Atoms.Binding) : Prop where
  tables : Atoms.Tables st ds
  domains : ∀ d ∈ ds, Atoms.Meaning st d

end Pipeline.Surface.Tr.Fragment.Whole.Records
