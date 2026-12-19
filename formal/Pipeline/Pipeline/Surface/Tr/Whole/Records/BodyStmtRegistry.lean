import Pipeline.Surface.Tr.Whole.Records.CheckerSchedule

/-! F0019, #440. Carry a property of the original methods from the
two impl registries to the pending list and on to the visits. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Registry
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory

variable {P : Nat → FnItem → Prop} {s t z : St} {i : ImplItem} {u : Nat}

def Methods (P : Nat → FnItem → Prop) (u : Nat) (i : ImplItem) :=
  ∀ f ∈ i.items, P u f

structure Sources (P : Nat → FnItem → Prop) (s : St) : Prop where
  generic : ∀ k xs, s.genericImpls.get? k = some xs → ∀ u i, (u,i) ∈ xs → Methods P u i
  builtin : ∀ u i, (u,i) ∈ s.builtinImpls → Methods P u i
  pending : ∀ mb ∈ s.pending, P mb.unit mb.item

def Keep (s t : St) := ∀ P, Sources P s → Sources P t

theorem Keep.same (impls : t.genericImpls = s.genericImpls)
    (builtins : t.builtinImpls = s.builtinImpls) (queue : t.pending = s.pending) :
    Keep s t := by
  intro P h
  constructor
  · rw [impls]; exact h.generic
  · rw [builtins]; exact h.builtin
  · rw [queue]; exact h.pending

theorem Keep.trans (a : Keep s t) (b : Keep t z) : Keep s z := fun P => b P ∘ a P

theorem Sources.start (st : St) : Sources P (BodyEntry.recordingStart st) := by
  constructor
  · simp [show (BodyEntry.recordingStart st).genericImpls = ∅ from rfl]
  · simp [show (BodyEntry.recordingStart st).builtinImpls = [] from rfl]
  · simp [show (BodyEntry.recordingStart st).pending = [] from rfl]

theorem Sources.addBuiltin (h : Sources P s) (ok : Methods P u i) :
    Sources P {s with builtinImpls := s.builtinImpls ++ [(u,i)]} := by
  refine ⟨h.generic,?_,h.pending⟩
  intro a j mem
  rcases List.mem_append.mp mem with prior | last
  · exact h.builtin _ _ prior
  · cases List.mem_singleton.mp last; exact ok

theorem Sources.addGeneric (h : Sources P s) (ok : Methods P u i) (k : String) :
    Sources P {s with genericImpls :=
      s.genericImpls.insert k ((s.genericImpls.getD k []) ++ [(u,i)])} := by
  refine ⟨?_,h.builtin,h.pending⟩
  intro key xs read a j mem
  dsimp only at read
  rw [Std.HashMap.get?_insert] at read
  split at read
  · cases read
    rcases List.mem_append.mp mem with prior | last
    · rw [Std.HashMap.getD_eq_getD_getElem?] at prior
      cases eq : s.genericImpls[k]? with
      | none => rw [eq] at prior; contradiction
      | some entries =>
        rw [eq] at prior
        exact h.generic k entries eq _ _ prior
    · cases List.mem_singleton.mp last; exact ok
  · exact h.generic _ _ read _ _ mem

theorem Sources.push {mb : Check.Pending} (h : Sources P s) (ok : P mb.unit mb.item) :
    Sources P {s with pending := s.pending ++ [mb]} := by
  refine ⟨h.generic,h.builtin,?_⟩
  intro a mem
  rcases List.mem_append.mp mem with prior | last
  · exact h.pending _ prior
  · cases List.mem_singleton.mp last; exact ok

/-- At a pop the old head belongs to this visit. A completed visit
may enqueue more methods before the next pop. -/
theorem Sources.drain {n} {vs : List Visit} (h : Sources P s)
    (run : (queue n).run s = .ok (vs,t))
    (steps : ∀ v ∈ vs, Keep v.before v.after) :
    Sources P t ∧ ∀ v ∈ vs, ∃ mb, v.job = .instanceOf mb ∧ P mb.unit mb.item := by
  let inv (b : St) (xs : List Visit) := Sources P b ∧
    ∀ v ∈ xs, ∃ mb, v.job = .instanceOf mb ∧ P mb.unit mb.item
  suffices inv t ([] ++ vs) from this
  refine (BodyHistory.drain (P := inv) (Q := fun v => Keep v.before v.after)
    ?_ run ⟨h,by simp⟩ steps).2
  intro b prev mb ms a pop prior step
  have rest : Sources P {b with pending := ms} :=
    ⟨prior.1.generic,prior.1.builtin,fun x m => prior.1.pending x (by rw [pop]; exact .tail _ m)⟩
  refine ⟨step _ rest,List.forall_mem_append.mpr ⟨prior.2,?_⟩⟩
  intro v mem
  cases List.mem_singleton.mp mem
  exact ⟨mb,rfl,prior.1.pending mb (by rw [pop]; exact .head _)⟩

/-- Follow the direct pass, including methods first requested while
checking another body, and both drains around model lowering. -/
theorem Sources.visits {st g m} {w : History g m st} (p : Phases w)
    (start : Sources P p.declared) (steps : ∀ v ∈ w.visits, Keep v.before v.after)
    (model : Keep p.defined p.lowered) :
    ∀ v ∈ p.early ++ p.late, ∃ mb, v.job = .instanceOf mb ∧ P mb.unit mb.item := by
  rw [p.visits] at steps
  obtain ⟨pre,late⟩ := List.forall_mem_append.mp steps
  obtain ⟨direct,early⟩ := List.forall_mem_append.mp pre
  have head := ordinaryFold (R := Keep) (fun _ => Keep.same rfl rfl rfl)
    Keep.trans p.calls direct
  obtain ⟨checked,first⟩ := (head _ start).drain p.first early
  exact List.forall_mem_append.mpr ⟨first,((model _ checked).drain p.second late).2⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Registry
