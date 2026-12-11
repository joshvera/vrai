import Pipeline.ShallowCert

/-!
# One ranked level of a liveness proof over a shallow model (F0017 M2b, S4)

A level of a ranking (F0017 §7) is a rank and a helper, an action of the model's fairness. On
the states of a predicate `U` of the shallow model the helper is enabled in the constrained
system (`en`), no step raises the rank (`edge_le`) and a helper step lowers it (`edge_lt`).
`ShallowExit.exitRep` turns this into the `ExitRep` (`Pipeline/Fair.lean`) of `ExitRep.single`
for any predicate of values that implies `U` at a state of the invariant. The leads-to
certificate (`ShallowLeads`) and the refinement certificate (`ShallowRef`, one exit for each
fairness condition of the spec) both use it.

Each condition but `en` is universal over a list of successors, so that one tactic discharges
them all; a helper step that lowers the rank is not a stutter, so `en` need not say so.
`dec` reads a state off its encoding; `dec_enc` is what the rank of a value needs.
-/

namespace Pipeline

open TypedTLA

/-- A ranked level on the states of `U`. -/
structure ShallowExit {M : Model} (P : ShallowCert M) (U : P.St → Prop) where
  dec : Val → P.St
  dec_enc : ∀ x, dec (P.enc x) = x
  rank : P.St → Int
  /-- The helper: the model's `k`-th fairness condition, and its successors. -/
  k : Nat
  a : Fair
  ha : M.fairness[k]? = some a
  hsuccs : P.St → List P.St
  helper_eq : ∀ x, P.C x → P.I x → (M.evA (Model.env (P.enc x)) a.act).1 = (hsuccs x).map P.enc
  rank_nn : ∀ x, P.C x → P.I x → U x → 0 ≤ rank x
  en : ∀ x, P.C x → P.I x → U x → ∃ y ∈ hsuccs x, P.C y
  edge_le : ∀ x, P.C x → P.I x → U x → ∀ y ∈ P.succs x, P.C y → rank y ≤ rank x
  edge_lt : ∀ x, P.C x → P.I x → U x → ∀ y ∈ hsuccs x, P.C y → rank y < rank x

namespace ShallowExit

variable {M : Model} {P : ShallowCert M} {U : P.St → Prop}

/-- The rank of a value: of the state it encodes. -/
def rankV (E : ShallowExit P U) (s : Val) : Nat := (E.rank (E.dec s)).toNat

theorem enc_inj (E : ShallowExit P U) {x y : P.St} (h : P.enc x = P.enc y) : x = y := by
  rw [← E.dec_enc x, ← E.dec_enc y, h]

theorem ha' (E : ShallowExit P U) : M.FairnessC[E.k]? = some (E.a.onC M) := by
  simp [Model.FairnessC, E.ha]

/-- **The exit**, for any predicate `Uv` of values that gives `U` at a state of the
invariant. -/
def exitRep (E : ShallowExit P U) {Uv Rec : Val → Prop} {Edge : Val → Val → Prop}
    (hU : ∀ x, P.C x → P.I x → Uv (P.enc x) → U x) :
    ExitRep M.NextC M.FairnessC Uv Rec Edge (fun s x => x = s) P.safeCertC.Inv :=
  ExitRep.single E.k (E.a.onC M) E.ha' E.rankV
    (fun s hs hUs => by
      obtain ⟨x, rfl, hC, hI⟩ := hs
      have hu := hU x hC hI hUs
      obtain ⟨y, hy, hCy⟩ := E.en x hC hI hu
      have hlt := E.edge_lt x hC hI hu y hy hCy
      refine ⟨P.enc y, ⟨?_, ?_⟩, fun h => by cases E.enc_inj h; omega⟩
      · show P.enc y ∈ (M.evA (Model.env (P.enc x)) E.a.act).1
        rw [E.helper_eq x hC hI]
        exact List.mem_map_of_mem hy
      · rw [P.inModel_enc]; simp [hCy])
    (fun s s' hs hUs hUs' hN _ _ => by
      have hs' := P.safeCertC.step s s' hs hN
      obtain ⟨x, rfl, hC, hI⟩ := hs
      have hu := hU x hC hI hUs
      obtain ⟨y, hy, rfl⟩ := P.next_enc hC hI hN.1
      have hM := hN.2
      rw [P.inModel_enc] at hM
      have hCy : P.C y := by simpa using hM
      have hle := E.edge_le x hC hI hu y hy hCy
      have hIy := (P.step_inv x hC hI y hy).1
      have h0 := E.rank_nn y hCy hIy (hU y hCy hIy hUs')
      refine ⟨hs', ?_, fun hact => ?_⟩
      · simp only [rankV, E.dec_enc]; omega
      · have hmem : P.enc y ∈ (M.evA (Model.env (P.enc x)) E.a.act).1 := hact.1
        rw [E.helper_eq x hC hI] at hmem
        obtain ⟨y', hy', he⟩ := List.mem_map.1 hmem
        cases E.enc_inj he
        have := E.edge_lt x hC hI hu y hy' hCy
        simp only [rankV, E.dec_enc]; omega)

/-- The same level on the states of a smaller predicate. -/
def mono (E : ShallowExit P U) {U' : P.St → Prop} (h : ∀ x, U' x → U x) : ShallowExit P U' where
  dec := E.dec
  dec_enc := E.dec_enc
  rank := E.rank
  k := E.k
  a := E.a
  ha := E.ha
  hsuccs := E.hsuccs
  helper_eq := E.helper_eq
  rank_nn := fun x hC hI hu => E.rank_nn x hC hI (h x hu)
  en := fun x hC hI hu => E.en x hC hI (h x hu)
  edge_le := fun x hC hI hu => E.edge_le x hC hI (h x hu)
  edge_lt := fun x hC hI hu => E.edge_lt x hC hI (h x hu)

end ShallowExit

end Pipeline
