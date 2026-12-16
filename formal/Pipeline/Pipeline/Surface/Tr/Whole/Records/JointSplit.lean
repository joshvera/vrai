import Pipeline.Surface.Tr.Whole.Records.AssumptionFrame
import Pipeline.Surface.Tr.Whole.Records.TemporalFrame

/-! F0019 / #449. Split a single entry stream, without rearranging the
recording or requiring a particular order between distinct settings. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Joint
open _root_.Surface
open Preservation.Extension (Points Readings refs)

structure Raw where
  pos : Nat
  keySpan : Span
  value : SExpr
  span : Span

def Raw.pair (key : String) (r : Raw) : _root_.Surface.ModelEntry × Nat :=
  (.set ⟨key,r.keySpan⟩ r.value r.span,r.pos)

def selectKey (es : List (_root_.Surface.ModelEntry × Nat)) (k : String) :=
  es.filter fun x => Requests.named k x.1

def keys := ["init","next","constraints","invariants","deadlock","assumptions",
  "terminal","step_constraints"] ++ Requests.keys

def supported : _root_.Surface.ModelEntry → Bool
  | .atoms .. | .const .. => true
  | .set n _ _ => keys.contains n.text
  | _ => false

structure Inventory where
  indexed : List (_root_.Surface.ModelEntry × Nat)
  ds : List Atoms.Binding
  cs : List Constants.Binding
  raw : String → Option Raw
  assumptions : Assumptions.Request
  fair : Option FairList

def Inventory.read (j : Inventory) (k : String) := (j.raw k).map Raw.value

/-- Positions, spans, order and whole lists, including duplicate items.
The optional singleton is per key, never per item within a setting. -/
structure IndexedSplit (es : Whole2.Entries) (j : Inventory) : Prop where
  source : j.indexed = es.zipIdx
  vocabulary : ∀ e ∈ es, supported e = true
  atoms : Atoms.bindings es = j.ds.map Atoms.Binding.entry
  constants : Constants.bindings es = j.cs.map Constants.Binding.entry
  settings : ∀ k, selectKey j.indexed k = ((j.raw k).map (Raw.pair k)).toList
  assumptions : es.filter (Requests.named "assumptions") = j.assumptions.entry
  fair : es.filter (Requests.named "fairness") =
    (j.fair.map fun f => _root_.Surface.ModelEntry.set ⟨"fairness",f.key⟩ f.expr f.setting).toList

variable {es : Whole2.Entries} {j : Inventory} {st : Check.St}

theorem IndexedSplit.reconstruct (h : IndexedSplit es j) :
    j.indexed.map Prod.fst = es := by
  rw [h.source,List.zipIdx_map_fst]

theorem IndexedSplit.interleave (h : IndexedSplit es j) :
    Constants.Interleaves 0 (j.ds.map Atoms.Binding.entry)
      (j.cs.map Constants.Binding.entry) (Constants.requests es) es := by
  rw [← h.atoms,← h.constants]
  clear h
  unfold Atoms.bindings Constants.bindings Constants.requests
  generalize (0 : Nat) = i
  induction es generalizing i with
  | nil => exact .nil
  | cons e es ih =>
    cases e <;> simp only [List.zipIdx_cons,List.filterMap_cons,List.filter_cons,
      Bool.false_eq_true,↓reduceIte] <;> first
      | exact .atom (ih _)
      | exact .constant (ih _)
      | exact .other (ih _)

private theorem erase (xs : List (_root_.Surface.ModelEntry × Nat)) (k : String) :
    (xs.map Prod.fst).filter (Requests.named k) = (selectKey xs k).map Prod.fst := by
  unfold selectKey
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases b : Requests.named k x.1 = true <;> simp [b,ih]

theorem IndexedSplit.lookup (h : IndexedSplit es j) (k : String) :
    settingIn es k = j.read k := by
  rw [Requests.project es k (Requests.named k) (by intro n e sp eq; simp [Requests.named,eq])]
  have eq := erase j.indexed k
  rw [h.reconstruct,h.settings] at eq
  rw [eq]
  unfold Inventory.read
  cases j.raw k <;> simp [Raw.pair,settingIn]

theorem IndexedSplit.projected (h : IndexedSplit es j) (k : String) :
    j.read k = settingIn (es.filter (Requests.named k)) k := by
  rw [← h.lookup]
  exact Requests.project es k _ (by intro n e sp eq; simp [Requests.named,eq])

theorem IndexedSplit.absent (h : IndexedSplit es j) {k : String} (outside : k ∉ keys) :
    j.read k = none := by
  rw [h.projected]
  have empty : es.filter (Requests.named k) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he hit
    have ok := h.vocabulary e he
    cases e <;> simp [Requests.named] at hit
    simp [supported,hit,outside] at ok
  simp [empty,settingIn]

theorem IndexedSplit.expansion (h : IndexedSplit st.model.entries j) :
    entriesIn st = .ok (st.model.entries,0) := by
  apply Atoms.expanded
  have go (xs : Whole2.Entries) (ok : ∀ e ∈ xs, supported e = true) :
      xs.filterMap Atoms.spec = [] := by
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      have one := ok e (.head _)
      have ne : Atoms.spec e = none := by
        cases e <;> first | rfl | simp [supported] at one
      simp only [List.filterMap_cons,ne,ih (fun x hx => ok x (.tail _ hx))]
  exact go _ h.vocabulary

/-- The base projection only fixes the normalized predicates. A path
singleton and a list of length one share the same body judgment. -/
structure Projects (p : Input) (j : Inventory) : Prop where
  split : IndexedSplit p.st.model.entries j
  unit : p.unit = 0
  init : p.st.model.entries.filter (Requests.named "init") = [p.init.entry "init"]
  next : p.st.model.entries.filter (Requests.named "next") = [p.next.entry "next"]
  constraints : refs j.read "constraints" = (items p.constraints).map expr
  invariants : refs j.read "invariants" = (items p.invariants).map expr
  deadlock : p.st.model.entries.filter (Requests.named "deadlock") = Whole2.flags p.flag

theorem Projects.readings {p : Input} (h : Projects p j) : Readings p.st j.read p.unit := by
  rw [h.unit]
  refine ⟨⟨_,h.split.expansion,h.split.lookup⟩,?_⟩
  intro _
  have mem : p.init.entry "init" ∈ p.st.model.entries.filter (Requests.named "init") := by
    rw [h.init]; exact .head _
  unfold stateless
  apply (show ∀ x : Bool, x = true → (!x) = false from fun x hx => by rw [hx]; rfl)
  exact List.any_eq_true.mpr ⟨_,(List.mem_filter.mp mem).1,rfl⟩

theorem Projects.points {p : Input} {g : Graph} (h : Projects p j)
    (i : p.init.Installed g p.st p.unit) (n : p.next.Installed g p.st p.unit) :
    Points p.st j.read p.unit "init" p.init.resolved ∧
    Points p.st j.read p.unit "next" p.next.resolved := by
  refine ⟨⟨p.init.path,p.init.valueSpan,?_,i.site,i.table⟩,
          ⟨p.next.path,p.next.valueSpan,?_,n.site,n.table⟩⟩
  · rw [h.split.projected,h.init]; rfl
  · rw [h.split.projected,h.next]; rfl

theorem Projects.flag {p : Input} (h : Projects p j) :
    (match j.read "deadlock" with
     | none => p.deadlock = true
     | some (.mk (.bool b) _) => p.deadlock = b
     | _ => False) := by
  rw [h.split.projected,h.deadlock]
  unfold Input.deadlock
  cases p.flag <;> rfl

theorem IndexedSplit.assumptionItems (h : IndexedSplit es j) :
    refs j.read "assumptions" = j.assumptions.roots.map Assumptions.Occurrence.expr := by
  unfold refs
  rw [h.projected,h.assumptions]
  cases j.assumptions <;> rfl

theorem IndexedSplit.fairValue (h : IndexedSplit es j) :
    j.read "fairness" = j.fair.map FairList.expr := by
  rw [h.projected,h.fair]
  cases j.fair <;> rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.Joint
