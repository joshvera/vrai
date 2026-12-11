import Pipeline.ShallowExit
import Pipeline.ProofCert

/-!
# A refinement certificate from a shallow model (F0017 M2b, S4c)

`ConstrainedRefines M A f` and `SimOut M A f` from a `ShallowCert` of `M` and a shallow image
of the spec `A`: a state type `StA` with its encoding, the mapping `F` as a function of the
shallow state, which `f` evaluates to (`map_eq`), and the spec's successors of the image
(`next_eqA`). The conditions are those of `LiveCertC` (`Pipeline/ProofCert.lean`):

* `init_sim`: every initial state of `M` is a state of the constraint and the invariant whose
  image is an initial state of `A`;
* `sim`: the image of every successor, also one the constraint excludes, is a spec successor
  of the image or the image itself (the successor holds the invariant: `ShallowCert.step_inv`);
* for each fairness condition of `A`, weak, its successors at the image (`fair_eq`) and a
  ranked level (`ShallowExit`) on the states where it is enabled at the image;
* `sub`: each fairness action of `M` steps only as `next` does.

`ShallowRef.refinesC` and `ShallowRef.simOut` are proved once.
-/

namespace Pipeline

open TypedTLA

/-- A refinement of the spec `A` through the mapping `f`, over the shallow model `P`. -/
structure ShallowRef {M : Model} (P : ShallowCert M) (A : Model) (f : Expr) where
  StA : Type
  encA : StA → Val
  F : P.St → StA
  map_eq : ∀ x, P.Good x → M.ev (Model.env (P.enc x)) f = .ok (encA (F x))
  asuccs : P.St → List StA
  next_eqA : ∀ x, P.C x → P.I x →
    (A.evA (Model.env (encA (F x))) A.next).1 = (asuccs x).map encA
  init_sim : ∀ s ∈ (M.evA (fun _ => none) M.init).1,
    ∃ x, s = P.enc x ∧ P.C x ∧ P.I x ∧ A.Init (encA (F x))
  sim : ∀ x, P.C x → P.I x → ∀ y ∈ P.succs x, P.I y → F y ∈ asuccs x ∨ F y = F x
  /-- The spec's fairness conditions are weak. -/
  weak : ∀ b ∈ A.fairness, b.strong = false
  /-- The successors of the spec's `i`-th fairness action at the image. -/
  afair : Nat → P.St → List StA
  fair_eq : ∀ i b, A.fairness[i]? = some b → ∀ x, P.C x → P.I x →
    (A.evA (Model.env (encA (F x))) b.act).1 = (afair i x).map encA
  /-- A ranked level for each fairness condition of the spec: none for a spec without. -/
  exit : ∀ i b, A.fairness[i]? = some b → ShallowExit P fun x => ∃ a ∈ afair i x, a ≠ F x
  sub : ∀ a ∈ M.fairness, ∀ x, P.C x → P.I x →
    ∀ s ∈ (M.evA (Model.env (P.enc x)) a.act).1, s ∈ (P.succs x).map P.enc

namespace ShallowRef

variable {M A : Model} {P : ShallowCert M} {f : Expr}

/-- The mapping as a function of values: what `f` evaluates to. -/
def Fval (_R : ShallowRef P A f) (s : Val) : Val :=
  match M.ev (Model.env s) f with
  | .ok v => v
  | .err => s

theorem Fval_enc (R : ShallowRef P A f) {x : P.St} (h : P.Good x) :
    R.Fval (P.enc x) = R.encA (R.F x) := by
  simp only [Fval, R.map_eq x h]

/-- A spec step of the image, for a successor whose image is among `asuccs`. -/
theorem next_of (R : ShallowRef P A f) {x y : P.St} (hC : P.C x) (hI : P.I x)
    (h : R.F y ∈ R.asuccs x) : A.Next (R.encA (R.F x)) (R.encA (R.F y)) := by
  show R.encA (R.F y) ∈ (A.evA (Model.env (R.encA (R.F x))) A.next).1
  rw [R.next_eqA x hC hI]
  exact List.mem_map_of_mem h

/-- Every step `next` gives from a state of the invariant simulates. -/
theorem out (R : ShallowRef P A f) (s s' : Val) (hs : P.safeCertC.Inv s) (hN : M.Next s s') :
    A.Next (R.Fval s) (R.Fval s') ∨ R.Fval s' = R.Fval s := by
  obtain ⟨x, rfl, hC, hI⟩ := hs
  obtain ⟨y, hy, rfl⟩ := P.next_enc hC hI hN
  rw [R.Fval_enc (P.good_of x hC hI), R.Fval_enc (P.step_inv x hC hI y hy).2]
  rcases R.sim x hC hI y hy (P.step_inv x hC hI y hy).1 with h | h
  · exact Or.inl (R.next_of hC hI h)
  · exact Or.inr (congrArg R.encA h)

/-- The refinement certificate. -/
def refCert (R : ShallowRef P A f) : RefCertC M A f where
  toSafeCertC := P.safeCertC
  F := R.Fval
  mapOk := fun s hs => by
    obtain ⟨x, rfl, hC, hI⟩ := hs
    rw [R.Fval_enc (P.good_of x hC hI)]
    exact R.map_eq x (P.good_of x hC hI)
  absInit := fun s hs => by
    obtain ⟨x, rfl, hC, hI, hA⟩ := R.init_sim s hs.1
    rw [R.Fval_enc (P.good_of x hC hI)]
    exact hA
  sim := fun s s' hs hN => R.out s s' hs hN.1

/-- Where the spec's `i`-th fairness action is enabled at the image, it has a successor of the
image other than the image. -/
theorem enabled_afair (R : ShallowRef P A f) {i : Nat} {b : Fair} (hb : A.fairness[i]? = some b)
    {x : P.St} (hC : P.C x) (hI : P.I x)
    (h : Enabled (A.Act b.act) (R.Fval (P.enc x))) : ∃ a ∈ R.afair i x, a ≠ R.F x := by
  obtain ⟨s', hs', hne⟩ := h
  rw [R.Fval_enc (P.good_of x hC hI)] at hs' hne
  have hs' : s' ∈ (A.evA (Model.env (R.encA (R.F x))) b.act).1 := hs'
  rw [R.fair_eq i b hb x hC hI] at hs'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs'
  exact ⟨a, ha, fun h => hne (by rw [h])⟩

/-- **The liveness certificate.** -/
def liveCert (R : ShallowRef P A f) : LiveCertC M A f where
  toRefCertC := R.refCert
  exit := fun b hb => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    obtain ⟨i, hi, hai⟩ := List.getElem_of_mem ha
    have hi' : A.fairness[i]? = some a := by simp [hi, hai]
    refine ⟨(R.exit i a hi').exitRep fun x hC hI h => ?_⟩
    rcases h with h | h
    · have := R.weak a ha
      simp [Fair.on, this] at h
    · exact R.enabled_afair hi' hC hI h
  sub := subActionC_of_steps fun a ha s s' hs hact => by
    obtain ⟨x, rfl, hC, hI⟩ := hs
    have h := R.sub a ha x hC hI s' hact
    show s' ∈ (M.evA (Model.env (P.enc x)) M.next).1
    rw [P.next_eq x hC hI]
    exact h

/-- **`M` refines `A` under its constraint, its fairness and the spec's.** -/
theorem constrainedRefines (R : ShallowRef P A f) : ConstrainedRefines M A f :=
  R.liveCert.constrainedRefines

/-- **The steps into the states the constraint excludes simulate too.** -/
theorem simOut (R : ShallowRef P A f) : SimOut M A f :=
  R.refCert.simOut
    (fun s s' hs hN => by
      obtain ⟨x, rfl, hC, hI⟩ := hs
      obtain ⟨y, hy, rfl⟩ := P.next_enc hC hI hN
      have hG := (P.step_inv x hC hI y hy).2
      show M.ev (Model.env (P.enc y)) f = .ok (R.Fval (P.enc y))
      rw [R.Fval_enc hG]
      exact R.map_eq y hG)
    R.out

end ShallowRef

end Pipeline

#print axioms Pipeline.ShallowRef.constrainedRefines
#print axioms Pipeline.ShallowRef.simOut
