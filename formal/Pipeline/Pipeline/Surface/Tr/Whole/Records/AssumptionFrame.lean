import Pipeline.Surface.Tr.Whole.Records.ConstantFrame
import Pipeline.Surface.Tr.Whole.Records.BodySites

/-! F0019, #248. Stateful inline requests. Only the atom and constant
entries are transparent to settings lookup. Keep the original recording
and select each nullary declaration independently from the source. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records
open _root_.Surface
open Preservation.Extension (Readings refs)

def asRoot (r : Whole2.Ref) : BodyLimits.Root :=
  ⟨r.key,r.decl,r.unit,r.pathSpan⟩

def Signatures (p : Input) :=
  ∀ r ∈ p.predicates, BodyLimits.BooleanAt p.st (.def_ p.id) (asRoot r)

namespace Assumptions

structure Occurrence where
  id : Ident
  site : Span
  value : Span
  decl : SFn

def Occurrence.key (r : Occurrence) := r.id.text
def Occurrence.expr (r : Occurrence) : SExpr := .mk (.path ⟨[r.id],r.site⟩) r.value
def Occurrence.cx (r : Occurrence) (st : Check.St) : Cx :=
  { st, unit := 0, key := r.key, fn := r.decl.name.text, stack := [r.decl.name.text] }

inductive Request where
  | absent
  | single (key setting : Span) (r : Occurrence)
  | many (key setting value : Span) (rs : List Occurrence)

def Request.roots : Request → List Occurrence
  | .absent => []
  | .single _ _ r => [r]
  | .many _ _ _ rs => rs

def Request.entry : Request → Whole2.Entries
  | .absent => []
  | .single k s r => [.set ⟨"assumptions",k⟩ r.expr s]
  | .many k s v rs => [.set ⟨"assumptions",k⟩ (.mk (.seq (rs.map Occurrence.expr)) v) s]

def entries (p : Input) (a : Request) := p.actions ++ a.entry ++ p.requests

def functions (file : SourceFile) (key : String) : List SFn :=
  file.ast.items.filterMap fun
    | .fn f => if f.name.text == key then some f else none
    | _ => none

structure Installed (file : SourceFile) (st : Check.St) (r : Occurrence) : Prop where
  source : functions file r.key = [r.decl]
  name : r.decl.name.text = r.key
  uniqueSite : st.resClash.contains (none,0,r.site.lo,r.site.hi) = false
  site : st.resAt.get? (0,r.site.lo,r.site.hi) = some (.fn r.key)
  table : st.fnDefs.get? r.key = some (r.decl,0)
  signature : st.callables.get? r.key = some (.fn [] .bool)
  kind : r.decl.kind = .fn
  mono : r.decl.typeParams = []
  free : r.decl.selfParam = none
  args : r.decl.params = []

/-- Also keep the checker's ordered list. checkModel projects it away. -/
def Recorded (g : Graph) (m : String) (st : Check.St) (a : Request) :=
  ∃ info, Check.checkModelInfo g m true false = .ok (info,st) ∧
    info.assumptions = a.roots.map Occurrence.key

end Assumptions

open Assumptions (Request entries)

structure FromAssumptions (ds : List Atoms.Binding) (cs : List Constants.Binding)
    (a : Request) (g : Graph) (m : String) (p : Input) : Prop where
  unit : p.unit = 0
  root : p.st.units[0]!.pre = ""
  listed : m ∈ g.models
  source : ∃ f mo, g.files.head? = some f ∧ f.path = g.entry ∧
    modelsNamed f m = [mo] ∧ mo.name.text = m ∧ mo.base = none ∧
    Identity p.st f mo ∧ p.st.model.entries = mo.entries ∧
    (Atoms.declarations f).Perm (ds.map (·.ty.text)) ∧
    (Constants.declarations f).Perm (cs.map (·.item)) ∧
    ∀ r ∈ a.roots, Assumptions.Installed f p.st r
  clearRoots : ∀ r ∈ p.init :: p.next :: p.predicates,
    p.st.resClash.contains (none,0,r.pathSpan.lo,r.pathSpan.hi) = false
  recorded : Assumptions.Recorded g m p.st a
  distinct : (ds.map (·.ty.text)).Nodup
  ids : (ds.map (·.id)).Nodup
  atoms : Atoms.bindings p.st.model.entries = ds.map (·.entry)
  tables : Atoms.Tables p.st ds
  unique : (cs.map (·.key)).Nodup
  inventory : Constants.bindings p.st.model.entries = cs.map (·.entry)
  slots : ∀ b ∈ cs, Constants.Slot p.st b
  rest : Constants.requests p.st.model.entries = entries p a
  bounds : p.st.boundExprs = {}

namespace Assumptions
variable {ds : List Atoms.Binding} {cs : List Constants.Binding}
  {a : Request} {g : Graph} {m : String} {p : Input}

theorem interleave (h : FromAssumptions ds cs a g m p) :
    Constants.Interleaves 0 (ds.map (·.entry)) (cs.map (·.entry)) (entries p a)
      p.st.model.entries := by
  rw [← h.atoms,← h.inventory,← h.rest]
  unfold Atoms.bindings Constants.bindings Constants.requests
  generalize p.st.model.entries = es
  generalize (0 : Nat) = i
  induction es generalizing i with
  | nil => exact .nil
  | cons e es ih =>
    cases e <;> simp only [List.zipIdx_cons,List.filterMap_cons,List.filter_cons,
      Bool.false_eq_true,↓reduceIte] <;> first
      | exact .atom (ih _)
      | exact .constant (ih _)
      | exact .other (ih _)

private theorem skip {α} (f : Atoms.Entry → Option α) (es : List Atoms.Entry)
    (atom : ∀ n xs sp, f (.atoms n xs sp) = none)
    (constant : ∀ n v sp, f (.const n v sp) = none) :
    es.filterMap f = (Constants.requests es).filterMap f := by
  unfold Constants.requests
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp only [List.filter_cons,List.filterMap_cons,Bool.false_eq_true,
      ↓reduceIte,atom,constant,ih]

theorem expansion (h : FromAssumptions ds cs a g m p) :
    entriesIn p.st = .ok (p.st.model.entries,0) := by
  apply Atoms.expanded
  rw [skip Atoms.spec _ (by intros; rfl) (by intros; rfl),h.rest]
  unfold entries Input.actions Input.requests
  cases a <;> cases p.constraints <;> cases p.invariants <;> cases p.flag <;> rfl

theorem readings (h : FromAssumptions ds cs a g m p) :
    Readings p.st (settingIn (entries p a)) p.unit := by
  refine ⟨⟨_,by rw [h.unit]; exact expansion h,Constants.lookup (interleave h)⟩,?_⟩
  intro _
  have mem : p.init.entry "init" ∈ Constants.requests p.st.model.entries := by
    rw [h.rest]; exact .head _
  unfold stateless
  apply (show ∀ x : Bool, x = true → (!x) = false from fun x hx => by rw [hx]; rfl)
  exact List.any_eq_true.mpr ⟨_,(List.mem_filter.mp mem).1,rfl⟩

theorem ignored (h : FromAssumptions ds cs a g m p) : ignoredOf p.st true [] = [] := by
  rw [ignoredOf,entriesOf,expansion h]
  simp only [Except.toOption,Option.map_some,Option.getD_some]
  rw [skip _ _ (by intros; rfl) (by intros; rfl),h.rest]
  unfold entries Input.requests Input.actions
  cases a <;> cases p.constraints <;> cases p.invariants <;> cases p.flag <;> rfl

theorem requested (p : Input) (a : Request) :
    refs (settingIn (entries p a)) "assumptions" = a.roots.map Occurrence.expr := by
  unfold entries Input.requests Input.actions
  cases a <;> cases p.constraints <;> cases p.invariants <;> cases p.flag <;> rfl

theorem otherwise (p : Input) (a : Request) (k : String) (ne : "assumptions" ≠ k) :
    settingIn (entries p a) k = settingIn p.entries k := by
  unfold entries Input.entries settingIn
  cases a <;> simp [Request.entry,List.findSome?_append,ne]

end Assumptions
end Pipeline.Surface.Tr.Fragment.Whole.Records
