import Pipeline.Surface.Tr.Whole.Records.AtomFrame

/-! F0019 / #248. Partition one inline entry list. Base requests retain
their order. Each additional setting has its own singleton projection,
including all spans, so a later winner cannot hide a duplicate. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records
open _root_.Surface
open Preservation.Extension (Readings refs)
open Whole2 (Ref)

structure FairList where
  key : Span
  value : Span
  setting : Span
  clauses : List SExpr

def FairList.expr (f : FairList) : SExpr := .mk (.seq f.clauses) f.value

structure Requests where
  fair : Option FairList
  props : Option Group
  steps : Option Group

namespace Requests
def keys := ["fairness","properties","step_properties"]

def extra (r : Requests) (k : String) : Whole2.Entries :=
  if k == "fairness" then
    (r.fair.map fun f => _root_.Surface.ModelEntry.set ⟨k,f.key⟩ f.expr f.setting).toList
  else if k == "properties" then group k r.props
  else group k r.steps

def base : Atoms.Entry → Bool
  | .set k _ _ => !keys.contains k.text
  | _ => true

def named (k : String) : Atoms.Entry → Bool
  | .set n _ _ => n.text == k
  | _ => false

def read (p : Input) (r : Requests) (k : String) :=
  if keys.contains k then settingIn (r.extra k) k else settingIn p.entries k
end Requests

structure FromTemporal (ds : List Atoms.Binding) (r : Requests) (g : Graph)
    (m : String) (p : Input) : Prop where
  unit : p.unit = 0
  root : p.st.units[0]!.pre = ""
  listed : m ∈ g.models
  source : ∃ f mo, g.files.head? = some f ∧ f.path = g.entry ∧
    modelsNamed f m = [mo] ∧ mo.name.text = m ∧ mo.base = none ∧
    Identity p.st f mo ∧ p.st.model.entries = mo.entries ∧
    (Atoms.declarations f).Perm (ds.map (·.ty.text))
  distinct : (ds.map (·.ty.text)).Nodup
  ids : (ds.map (·.id)).Nodup
  inventory : Atoms.bindings p.st.model.entries = ds.map (·.entry)
  tables : Atoms.Tables p.st ds
  present : r.fair ≠ none ∨ r.props ≠ none ∨ r.steps ≠ none
  first : ∃ es, Atoms.requests p.st.model.entries = p.actions ++ es
  rest : (Atoms.requests p.st.model.entries).filter Requests.base = p.entries
  groups : ∀ k ∈ Requests.keys, p.st.model.entries.filter (Requests.named k) = r.extra k

namespace Requests
variable {ds : List Atoms.Binding} {r : Requests} {g : Graph} {m : String} {p : Input}

private theorem project (es : Whole2.Entries) (k : String) (keep : Atoms.Entry → Bool)
    (yes : ∀ n e sp, n.text = k → keep (.set n e sp) = true) :
    settingIn es k = settingIn (es.filter keep) k := by
  unfold settingIn
  rw [← List.filter_reverse]
  generalize es.reverse = xs
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    by_cases h : keep e = true
    · simp only [List.filter_cons,h,↓reduceIte,List.findSome?_cons,ih]
    · rw [List.filter_cons_of_neg h,List.findSome?_cons]
      cases e <;> try exact ih
      rename_i n x sp
      have ne : n.text ≠ k := fun eq => h (yes _ _ _ eq)
      simpa [ne] using ih

private theorem skip {α} (f : Atoms.Entry → Option α)
    (atom : ∀ n xs sp, f (.atoms n xs sp) = none)
    (extraKey : ∀ (k : Ident) e sp, k.text ∈ keys → f (.set k e sp) = none)
    (es : Whole2.Entries) :
    es.filterMap f = ((Atoms.requests es).filter base).filterMap f := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold Atoms.requests at *
    cases e <;> simp only [List.filter_cons,base,Bool.false_eq_true,↓reduceIte,
      List.filterMap_cons,atom,ih] <;> try rfl
    rename_i n x sp
    by_cases h : n.text ∈ keys
    · simp [h,extraKey n x sp h]
    · simp [h,List.filterMap_cons]

private def spec : Atoms.Entry → Option Span
  | .spec _ sp => some sp
  | _ => none

theorem expanded (h : FromTemporal ds r g m p) :
    entriesIn p.st = .ok (p.st.model.entries,0) := by
  have noneSpec : p.st.model.entries.filterMap spec = [] := by
    rw [skip _ (by intros; rfl) (by intros; rfl),h.rest]
    unfold Input.entries Input.requests Input.actions
    cases p.constraints <;> cases p.invariants <;> cases p.flag <;> rfl
  unfold entriesIn
  dsimp only
  generalize stepEq : (fun (_ : Atoms.Entry) (_ : List Atoms.Entry × Nat) => _) = step
  have go (xs acc : List Atoms.Entry) (ok : xs.filterMap spec = []) :
      forIn xs (acc,0) step = .ok (xs.reverse ++ acc,0) := by
    induction xs generalizing acc with
    | nil => rfl
    | cons e xs ih =>
      have one : step e (acc,0) = .ok (.yield (e::acc,0)) := by
        have ne : spec e = none := by
          cases eq : spec e with
          | none => rfl
          | some => simp [eq] at ok
        rw [← stepEq]
        cases e <;> first | rfl | simp [spec] at ne
      rw [List.forIn_cons,one,List.reverse_cons,List.append_assoc]
      apply ih
      cases eq : spec e <;> simp [eq] at ok
      simpa using ok
  simp only [go _ [] noneSpec,List.append_nil,Bind.bind,Except.bind,pure,Except.pure,
    List.reverse_reverse]

theorem readings (h : FromTemporal ds r g m p) :
    Readings p.st (read p r) p.unit := by
  rw [h.unit]
  refine ⟨⟨_,expanded h,?_⟩,?_⟩
  · intro k
    unfold read
    split
    · rename_i mem
      rw [← h.groups k (List.contains_iff_mem.mp mem)]
      exact project _ k _ (by intros; simp [named, *])
    · rename_i missing; simp only [List.contains_iff_mem] at missing
      rw [Atoms.lookup,← h.rest]
      exact project _ k _ (by intros; simp [base, *])
  · intro _
    obtain ⟨es,first⟩ := h.first
    have mem : p.init.entry "init" ∈ Atoms.requests p.st.model.entries := by
      rw [first]; exact .head _
    unfold stateless
    apply (show ∀ x : Bool, x = true → (!x) = false from fun x hx => by rw [hx]; rfl)
    exact List.any_eq_true.mpr ⟨_,(List.mem_filter.mp mem).1,rfl⟩

theorem ignored (h : FromTemporal ds r g m p) : ignoredOf p.st true [] = [] := by
  rw [ignoredOf,entriesOf,expanded h]
  simp only [Except.toOption,Option.map_some,Option.getD_some]
  rw [skip _ (by intros; rfl) (by
    intro n e sp hk
    simp [keys] at hk
    dsimp only
    rcases hk with h|h|h <;> rw [h] <;> rfl) p.st.model.entries,h.rest]
  unfold Input.entries Input.requests Input.actions
  cases p.constraints <;> cases p.invariants <;> cases p.flag <;> rfl

theorem settings (p : Input) (r : Requests) :
    read p r "init" = some (expr p.init) ∧ read p r "next" = some (expr p.next) ∧
    refs (read p r) "constraints" = (items p.constraints).map expr ∧
    refs (read p r) "invariants" = (items p.invariants).map expr ∧
    (match read p r "deadlock" with
      | none => p.deadlock = true
      | some (.mk (.bool b) _) => p.deadlock = b
      | _ => False) := by
  unfold read Input.entries Input.requests Input.actions Input.deadlock
  cases p.constraints <;> cases p.invariants <;> cases p.flag <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem absent (p : Input) (r : Requests) (k : String)
    (hk : k ∉ ["init","next","constraints","invariants","deadlock"]) (other : k ∉ keys) :
    read p r k = none := by
  simp at hk
  unfold read Input.entries Input.requests Input.actions
  cases p.constraints <;> cases p.invariants <;> cases p.flag <;>
    simp [other,group,Whole2.flags,Ref.entry,settingIn,Ne.symm hk.1,Ne.symm hk.2.1,
      Ne.symm hk.2.2.1,Ne.symm hk.2.2.2.1,Ne.symm hk.2.2.2.2]

theorem fairness (p : Input) (r : Requests) : read p r "fairness" = r.fair.map FairList.expr := by
  unfold read extra
  cases r.fair <;> rfl

theorem properties (p : Input) (r : Requests) :
    refs (read p r) "properties" = (items r.props).map expr := by
  unfold refs read extra
  cases r.props <;> rfl

theorem edges (p : Input) (r : Requests) :
    refs (read p r) "step_properties" = (items r.steps).map expr := by
  unfold refs read extra
  cases r.steps <;> rfl
end Requests
end Pipeline.Surface.Tr.Fragment.Whole.Records
