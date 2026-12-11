import Pipeline.ShallowExit

/-!
# A leads-to certificate from a shallow model (F0017 M2b, S4)

`leads_to(p, q)` under the model's fairness and constraints (`LeadsToFC`), from a
`ShallowCert` and one level of a ranking (`ShallowExit`) on the states of `p ∧ ¬q`. The region
is `p` itself: a state of `p` and not `q` steps only to states of `p` (`stay`).
`ShallowLeads.leadsToFC` is `SafeCertC.leadsToFC` with the level's exit, proved once.
-/

namespace Pipeline

open TypedTLA

/-- A leads-to `Pe ~> Qe` of `M` with one ranked level, over the shallow model `P`. -/
structure ShallowLeads {M : Model} (P : ShallowCert M) (Pe Qe : Expr) where
  Pp : P.St → Prop
  Qp : P.St → Prop
  p_eq : ∀ x, P.C x → P.I x → (M.ev (Model.env (P.enc x)) Pe = .ok (.bool true) ↔ Pp x)
  q_eq : ∀ x, P.C x → P.I x → (M.ev (Model.env (P.enc x)) Qe = .ok (.bool true) ↔ Qp x)
  stay : ∀ x, P.C x → P.I x → Pp x → ¬ Qp x → ∀ y ∈ P.succs x, P.C y → Pp y
  exit : ShallowExit P fun x => Pp x ∧ ¬ Qp x

namespace ShallowLeads

variable {M : Model} {P : ShallowCert M} {Pe Qe : Expr}

/-- The region, as a predicate of values. -/
def Reg (L : ShallowLeads P Pe Qe) (s : Val) : Prop := ∃ x, s = P.enc x ∧ L.Pp x

/-- **Leads-to, from the shallow model and the ranked level.** -/
theorem leadsToFC (L : ShallowLeads P Pe Qe) : LeadsToFC M Pe Qe :=
  SafeCertC.leadsToFC P.safeCertC L.Reg
    (fun s hs hP => by
      obtain ⟨x, rfl, hC, hI⟩ := hs
      exact ⟨x, rfl, (L.p_eq x hC hI).1 hP⟩)
    (fun s s' hs hR hQ hN => by
      obtain ⟨x, rfl, hC, hI⟩ := hs
      obtain ⟨x', hx', hp⟩ := hR
      cases L.exit.enc_inj hx'
      obtain ⟨y, hy, rfl⟩ := P.next_enc hC hI hN.1
      have hM := hN.2
      rw [P.inModel_enc] at hM
      exact ⟨y, rfl, L.stay x hC hI hp (fun h => hQ ((L.q_eq x hC hI).2 h)) y hy
        (by simpa using hM)⟩)
    (L.exit.exitRep fun x hC hI h => by
      obtain ⟨⟨x', hx', hp⟩, hQ⟩ := h
      cases L.exit.enc_inj hx'
      exact ⟨hp, fun h => hQ ((L.q_eq x hC hI).2 h)⟩)

end ShallowLeads

end Pipeline

#print axioms Pipeline.ShallowLeads.leadsToFC
