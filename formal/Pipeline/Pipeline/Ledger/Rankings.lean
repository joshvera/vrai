import Pipeline.Ledger.Induction

/-! Experimental F0017. One unguarded rank and one fairness helper.
The obligations quantify over the whole induction region. Sampling edges
is useful for refutation only. -/

namespace Pipeline.Ledger.Obligations
open TypedTLA

structure Level where
  rank : Expr
  helper : Nat

/-- A negative, ill-typed or undefined rank has no value. -/
def Level.value (r : Level) (M : Model) (s : Val) : Option Nat :=
  match M.ev (Model.env s) r.rank with
  | .ok (.int (.ofNat n)) => some n
  | _ => none

theorem Level.value_iff (r : Level) (M : Model) (s : Val) (n : Nat) :
    r.value M s = some n ↔ M.ev (Model.env s) r.rank = .ok (.int (.ofNat n)) := by
  unfold value
  split <;> grind

/-- VC 4 also covers the separate fair action (Spock 0.18,
`spock_smt/src/encode.rs:704–733,4567–4591`). A successful candidate
does not discharge the arithmetic checks of the other branches. -/
def HelperOk (M : Model) (a : Fair) (s : Val) : Prop :=
  (M.evA (Model.env s) a.act).2 = false

/-- An edge already known to be in the constrained system. -/
def Level.edge (r : Level) (M : Model) (s t : Val) : Bool :=
  match M.fairness[r.helper]?, r.value M s, r.value M t with
  | some a, some before, some after =>
    let result := M.evA (Model.env s) a.act
    !result.2 && decide (after ≤ before) && (decide (t ∉ result.1) || decide (after < before))
  | _, _, _ => false

theorem Level.edge_iff (r : Level) (M : Model) (a : Fair)
    (h : M.fairness[r.helper]? = some a) (s t : Val) :
    r.edge M s t = true ↔ HelperOk M a s ∧
      ∃ i j, r.value M s = some i ∧ r.value M t = some j ∧
      j ≤ i ∧ (M.Act a.act s t → j < i) := by
  cases hv : r.value M s <;> cases hw : r.value M t <;>
    simp [edge, h, hv, hw, HelperOk, Model.Act]
  grind

/-- Required even when a target uses only one of several fairness conditions. -/
def Closure (M : Model) (I : Val → Prop) : Prop :=
  ∀ a ∈ M.fairness, ∀ s, I s → HelperOk M a s ∧
    ∀ t, M.Act a.act s t → t ≠ s → M.Next s t

theorem sub {M : Model} {I : Val → Prop} (h : Closure M I) :
    SubAction M.NextC M.FairnessC I := by
  intro s hs b hb hen
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  obtain ⟨t, ⟨act, hin⟩, ne⟩ := hen
  exact ⟨t, ⟨⟨act, hin⟩, ne⟩, (h a ha s hs).2 t act ne, hin⟩

/-- The exact node and edge obligations for a single level. In particular
a flat non-helper step is permitted, a flat helper step is not. -/
structure Rule (M : Model) (I U : Val → Prop) (E : Val → Val → Prop) (r : Level) : Prop where
  node : ∃ a, M.fairness[r.helper]? = some a ∧ ∀ s, I s → U s →
    (r.value M s).isSome ∧ HelperOk M a s ∧ Enabled (a.onC M).act s
  step : ∀ s t, I s → U s → U t → M.NextC s t → t ≠ s → E s t → r.edge M s t = true

theorem Rule.exitRep {M : Model} {I U : Val → Prop} {E : Val → Val → Prop} {r : Level}
    (h : Rule M I U E r) (closed : ∀ s t, I s → M.NextC s t → I t) (recurs : Val → Prop) :
    Nonempty (ExitRep M.NextC M.FairnessC U recurs E (fun s x => x = s) I) := by
  obtain ⟨a, ha, node⟩ := h.node
  refine ⟨ExitRep.single r.helper (a.onC M) (by simp [Model.FairnessC, ha])
    (fun s => (r.value M s).getD 0) (fun s i u => (node s i u).2.2) ?_⟩
  intro s t hs us ut hn ne e
  obtain ⟨_, i, j, vi, vj, le, lt⟩ :=
    (r.edge_iff M a ha s t).mp (h.step s t hs us ut hn ne e)
  exact ⟨closed s t hs hn, by simpa [vi, vj] using le,
    fun act => by simpa [vi, vj] using (Nat.ne_of_lt (lt act.1))⟩

def TrueAt (M : Model) (p : Expr) (s : Val) := M.ev (Model.env s) p = .ok (.bool true)

structure Leads (M : Model) (I : Val → Prop) (p q : Expr) (r : Level) : Prop where
  defined : ∀ s, I s → ∃ b c, M.ev (Model.env s) p = .ok (.bool b) ∧
    M.ev (Model.env s) q = .ok (.bool c)
  stay : ∀ s t, I s → TrueAt M p s → M.NextC s t → TrueAt M p t ∨ TrueAt M q t
  progress : Rule M I (fun s => TrueAt M p s ∧ ¬ TrueAt M q s) (fun _ _ => True) r
  closure : Closure M I

theorem Leads.sound {M : Model} (C : SafeCertC M) {p q : Expr} {r : Level}
    (h : Leads M C.Inv p q r) : MachineClosedC M ∧ LeadsToFC M p q := by
  refine ⟨machineClosedC_of_subActionC fun s hs => sub h.closure s (C.reach hs), ?_⟩
  let reg := fun s => TrueAt M p s ∨ TrueAt M q s
  have eq : (fun s => reg s ∧ ¬ TrueAt M q s) = (fun s => TrueAt M p s ∧ ¬ TrueAt M q s) := by
    funext s
    unfold reg
    apply propext
    grind
  apply C.leadsToFC reg (fun _ _ hp => .inl hp)
    (fun s t hs hp hq hn => h.stay s t hs (hp.resolve_right hq) hn)
  rw [show (fun s => reg s ∧ M.ev (Model.env s) q ≠ .ok (.bool true)) = _ from eq]
  exact Classical.choice (h.progress.exitRep C.step _)

/-- Every fairness condition of the target spec gets the requested
ranking. The simulation is a separate obligation, never inferred here. -/
structure Refines {M A : Model} {f : Expr} (C : RefCertC M A f) (r : Level) : Prop where
  progress : ∀ b ∈ A.Fairness, Rule M C.Inv (ObU b C.F) (ObEdge b C.F) r
  closure : Closure M C.Inv

theorem Refines.sound {M A : Model} {f : Expr} (C : RefCertC M A f) {r : Level}
    (h : Refines C r) : ConstrainedRefines M A f := by
  let cert : LiveCertC M A f :=
    { toRefCertC := C, sub := sub h.closure
      exit := fun b hb => (h.progress b hb).exitRep C.step (ObRec b C.F) }
  exact cert.constrainedRefines

end Pipeline.Ledger.Obligations
