import Pipeline.ShallowCert

/-!
# A leads-to certificate from a shallow model (F0017 M2b, S4)

`leads_to(p, q)` under the model's fairness and constraints (`LeadsToFC`), from a
`ShallowCert` and one level of a ranking (F0017 §7): a rank, and a helper, an action of the
model's fairness. The region is `p` itself: a state of `p` and not `q` steps only to states of
`p` (`stay`). In the region the helper is enabled in the constrained system (`en`), no step
raises the rank (`edge_le`), and a step of the helper lowers it (`edge_lt`). Each condition is
universal over a list of successors but `en`, so that one tactic discharges them all; a helper
step that lowers the rank is not a stutter, so `en` need not say so. `ShallowLeads.leadsToFC` is
`SafeCertC.leadsToFC` with `ExitRep.single`, proved once.

`dec` reads a state off its encoding; `dec_enc` is what the rank of a value needs.
-/

namespace Pipeline

open TypedTLA

/-- A leads-to `Pe ~> Qe` of `M` with one ranked level, over the shallow model `P`. -/
structure ShallowLeads {M : Model} (P : ShallowCert M) (Pe Qe : Expr) where
  Pp : P.St → Prop
  Qp : P.St → Prop
  p_eq : ∀ x, P.C x → P.I x → (M.ev (Model.env (P.enc x)) Pe = .ok (.bool true) ↔ Pp x)
  q_eq : ∀ x, P.C x → P.I x → (M.ev (Model.env (P.enc x)) Qe = .ok (.bool true) ↔ Qp x)
  dec : Val → P.St
  dec_enc : ∀ x, dec (P.enc x) = x
  rank : P.St → Int
  /-- The helper: the model's `k`-th fairness condition, and its successors. -/
  k : Nat
  a : Fair
  ha : M.fairness[k]? = some a
  hsuccs : P.St → List P.St
  helper_eq : ∀ x, P.C x → P.I x → (M.evA (Model.env (P.enc x)) a.act).1 = (hsuccs x).map P.enc
  stay : ∀ x, P.C x → P.I x → Pp x → ¬ Qp x → ∀ y ∈ P.succs x, P.C y → Pp y
  rank_nn : ∀ x, P.C x → P.I x → Pp x → 0 ≤ rank x
  en : ∀ x, P.C x → P.I x → Pp x → ¬ Qp x → ∃ y ∈ hsuccs x, P.C y
  edge_le : ∀ x, P.C x → P.I x → Pp x → ¬ Qp x → ∀ y ∈ P.succs x, P.C y → rank y ≤ rank x
  edge_lt : ∀ x, P.C x → P.I x → Pp x → ¬ Qp x → ∀ y ∈ hsuccs x, P.C y → rank y < rank x

namespace ShallowLeads

variable {M : Model} {P : ShallowCert M} {Pe Qe : Expr}

/-- The rank of a value: of the state it encodes. -/
def rankV (L : ShallowLeads P Pe Qe) (s : Val) : Nat := (L.rank (L.dec s)).toNat

theorem enc_inj (L : ShallowLeads P Pe Qe) {x y : P.St} (h : P.enc x = P.enc y) : x = y := by
  rw [← L.dec_enc x, ← L.dec_enc y, h]

/-- The region, as a predicate of values. -/
def Reg (L : ShallowLeads P Pe Qe) (s : Val) : Prop := ∃ x, s = P.enc x ∧ L.Pp x

theorem ha' (L : ShallowLeads P Pe Qe) : M.FairnessC[L.k]? = some (L.a.onC M) := by
  simp [Model.FairnessC, L.ha]

/-- **Leads-to, from the shallow model and the ranked level.** -/
theorem leadsToFC (L : ShallowLeads P Pe Qe) : LeadsToFC M Pe Qe :=
  SafeCertC.leadsToFC P.safeCertC L.Reg
    (fun s hs hP => by
      obtain ⟨x, rfl, hC, hI⟩ := hs
      exact ⟨x, rfl, (L.p_eq x hC hI).1 hP⟩)
    (fun s s' hs hR hQ hN => by
      obtain ⟨x, rfl, hC, hI⟩ := hs
      obtain ⟨x', hx', hp⟩ := hR
      cases L.enc_inj hx'
      obtain ⟨y, hy, rfl⟩ := P.next_enc hC hI hN.1
      have hM := hN.2
      rw [P.inModel_enc] at hM
      exact ⟨y, rfl, L.stay x hC hI hp (fun h => hQ ((L.q_eq x hC hI).2 h)) y hy
        (by simpa using hM)⟩)
    (ExitRep.single L.k (L.a.onC M) L.ha' L.rankV
      (fun s hs hU => by
        obtain ⟨x, rfl, hC, hI⟩ := hs
        obtain ⟨⟨x', hx', hp⟩, hQ⟩ := hU
        cases L.enc_inj hx'
        have hq : ¬ L.Qp x := fun h => hQ ((L.q_eq x hC hI).2 h)
        obtain ⟨y, hy, hCy⟩ := L.en x hC hI hp hq
        have hlt := L.edge_lt x hC hI hp hq y hy hCy
        refine ⟨P.enc y, ⟨?_, ?_⟩, fun h => by cases L.enc_inj h; omega⟩
        · show P.enc y ∈ (M.evA (Model.env (P.enc x)) L.a.act).1
          rw [L.helper_eq x hC hI]
          exact List.mem_map_of_mem hy
        · rw [P.inModel_enc]; simp [hCy])
      (fun s s' hs hU _ hN _ _ => by
        have hs' := P.safeCertC.step s s' hs hN
        obtain ⟨x, rfl, hC, hI⟩ := hs
        obtain ⟨⟨x', hx', hp⟩, hQ⟩ := hU
        cases L.enc_inj hx'
        have hq : ¬ L.Qp x := fun h => hQ ((L.q_eq x hC hI).2 h)
        obtain ⟨y, hy, rfl⟩ := P.next_enc hC hI hN.1
        have hM := hN.2
        rw [P.inModel_enc] at hM
        have hCy : P.C y := by simpa using hM
        have hle := L.edge_le x hC hI hp hq y hy hCy
        have hIy := (P.step_inv x hC hI y hy).1
        have h0 := L.rank_nn y hCy hIy (L.stay x hC hI hp hq y hy hCy)
        refine ⟨hs', ?_, fun hact => ?_⟩
        · simp only [rankV, L.dec_enc]; omega
        · have hmem : P.enc y ∈ (M.evA (Model.env (P.enc x)) L.a.act).1 := hact.1
          rw [L.helper_eq x hC hI] at hmem
          obtain ⟨y', hy', he⟩ := List.mem_map.1 hmem
          cases L.enc_inj he
          have := L.edge_lt x hC hI hp hq y hy' hCy
          simp only [rankV, L.dec_enc]; omega))

end ShallowLeads

end Pipeline

#print axioms Pipeline.ShallowLeads.leadsToFC
