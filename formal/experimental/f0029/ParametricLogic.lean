import ParametricMap

namespace F0029.Induction.Parametric
open Machine TypedTLA Pipeline Pipeline.SymEval

/-- Successful Boolean evaluation, with the truth condition used in
the generated logical obligation. Errors have no interpretation. -/
def Reflect (r : EvalRes) (P : Prop) := ∃ b, r = .ok (.bool b) ∧ (b = true ↔ P)

namespace Reflect
variable {n : Nat} {m : Entries} {f : Fin n → Val}
  {r s : EvalRes} {P Q : Prop}

theorem eq (t : Table m f) (i : Fin n) (v : Val) :
    Reflect (eqR (ofOpt (mapLookup m (key i))) (.ok v)) (f i = v) := by
  rw [t.read]
  exact ⟨_,rfl,by simp⟩

theorem mem (t : Table m f) (i : Fin n) (vs : List Val) :
    Reflect (memR (ofOpt (mapLookup m (key i))) (.ok (.set vs))) (f i ∈ vs) := by
  rw [t.read]
  exact ⟨_,rfl,by simp⟩

theorem neg (a : Reflect r P) : Reflect (notR r) (¬P) := by
  obtain ⟨b,rfl,h⟩ := a
  exact ⟨!b,rfl,by simp [← h]⟩

theorem both (a : Reflect r P) (b : Reflect s Q) : Reflect (andR r s) (P ∧ Q) := by
  obtain ⟨u,rfl,h⟩ := a
  obtain ⟨v,rfl,k⟩ := b
  exact ⟨_,andOk u v,by simp [h,k]⟩

theorem either (a : Reflect r P) (b : Reflect s Q) : Reflect (orR r s) (P ∨ Q) := by
  obtain ⟨u,rfl,h⟩ := a
  obtain ⟨v,rfl,k⟩ := b
  exact ⟨_,orOk u v,by simp [h,k]⟩

theorem all {g : Val → EvalRes} {p : Fin n → Prop}
    (body : ∀ i, Reflect (g (key i)) (p i)) :
    Reflect (every g (sortVals (atoms n))) (∀ i, p i) := by
  have aux (xs : List Val) (sub : ∀ v ∈ xs, v ∈ atoms n) :
      ∃ b, every g xs = .ok (.bool b) := by
    induction xs with
    | nil => exact ⟨true,rfl⟩
    | cons v vs ih =>
      obtain ⟨i,rfl⟩ := atoms_mem.mp (sub v List.mem_cons_self)
      obtain ⟨b,h,_⟩ := body i
      rw [every,h]
      cases b
      · exact ⟨false,rfl⟩
      · exact ih fun x hx => sub x (List.mem_cons_of_mem _ hx)
  obtain ⟨b,h⟩ := aux _ fun _ hv => mem_sortVals.mp hv
  refine ⟨b,h,?_⟩
  rw [← test_true, ← h, every_iff]
  constructor
  · intro a i
    obtain ⟨_,he,hp⟩ := body i
    exact hp.mp (by simpa [he] using a (key i) (mem_sortVals.mpr (atoms_mem.mpr ⟨i,rfl⟩)))
  · intro a v hv
    obtain ⟨i,rfl⟩ := atoms_mem.mp (mem_sortVals.mp hv)
    obtain ⟨_,he,hp⟩ := body i
    rwa [hp.mpr (a i)] at he

theorem guard {pred : Val → Prop} {out : Outcomes} (h : Reflect r P)
    (ok : P → AllResults pred out) : AllResults pred (reqR r out) := by
  obtain ⟨_,rfl,hp⟩ := h
  exact AllResults.guard (fun ht => ok (hp.mp ht))

theorem reads {c : Checked g name} {v : Val}
    (e : c.source.observations v = [r]) (a : Reflect r P) :
    observed c v = true ↔ P := by
  obtain ⟨b,rfl,h⟩ := a
  cases b <;> simp_all [observed,Pipeline.isTrue]

end Reflect

theorem actors {n : Nat} {P : Val → Prop} {g : Val → Outcomes}
    (ok : ∀ i : Fin n, AllResults P (g (key i))) :
    AllResults P (collect g (sortVals (atoms n))) := by
  apply AllResults.over
  intro v hv
  obtain ⟨i,rfl⟩ := atoms_mem.mp (mem_sortVals.mp hv)
  exact ok i

variable {c : Checked g name} {n : Nat} {m : Entries} {f : Fin n → Val}
    {inv : (Fin n → Val) → Prop}

def Reads (c : Checked g name) (inv : (Fin n → Val) → Prop) :=
  ∀ m f, Table m f → (observed c (.map m) = true ↔ inv f)

theorem asserted (reads : Reads c inv) (t : Table m f) (h : inv f) :
    assertion c (represented n) (.map m) :=
  ⟨⟨m,f,rfl,t⟩,(reads m f t).mpr h⟩

theorem start (reads : Reads c inv) {a : Val}
    (ready : c.load = .ready) (free : c.source.assumptions = [])
    (init : c.source.initial = tabulate n a) (good : inv (fun _ => a)) :
    Initialization c (represented n) := by
  have h := asserted reads (initialTable n a) good
  rw [tabulate_eq] at init
  constructor
  · simp [startsOK,init,ready,free,h.2]
  · intro v hv
    simp only [Source.starts,init,List.mem_singleton] at hv
    exact hv.symm ▸ h.1

theorem advance (reads : Reads c inv) (terminal : c.source.frame.header.deadlock = false)
    (ok : ∀ m f, Table m f → inv f →
      AllResults (assertion c (represented n)) (c.source.successors (.map m))) :
    Preservation c (represented n) ∧ Safety c (represented n) := by
  constructor
  · rintro _ ⟨⟨m,f,rfl,t⟩,h⟩
    exact (ok m f t ((reads m f t).mp h)).2
  · rintro _ ⟨⟨m,f,rfl,t⟩,h⟩
    exact ⟨(ok m f t ((reads m f t).mp h)).1, observations c h,by simp [terminal]⟩

end F0029.Induction.Parametric
