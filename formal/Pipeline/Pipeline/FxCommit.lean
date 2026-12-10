import Pipeline.FxModel

/-!
# The commit rule, at the states a model reaches

`docs/F0014-effects-and-certificates.md` ("Commit"): after its first operation an action
cannot block, because the implementation has already performed the operation and a branch
with no successor would leave the handler moved with no step to describe it.

`Strands h A ρ w` states the violation in `formal/Composed`'s semantics, for any handler: a
run of `A` under `h` from the world `w` performs an operation, and from the world the
operation returns in, what is left of `A` has no run at all, neither a good end nor a
failure. `FAct.strands` decides it for the model's own handler on the substituted action
(`strands_iff`), per result of each operation, as spock's engine does at run time.

`FxModel.Committed`: no reachable state of the substituted model has such a run of `next`.
It is about the model's own handler. `Composed.Prog.Committed`, the syntactic rule that a
driver theorem (`Prog.driver_commit`) asks, is stronger and is not derived here: it refuses
every guard after an operation, in every state, and so the `match` on an operation's result.
-/

namespace Pipeline

open TypedTLA Composed

variable {cf : Cfg}

/-- A run of `A` under `h` from `w` performs an operation and then cannot finish. -/
inductive Strands (cf : Cfg) {τ : Type} (h : Handler FxOp τ Unit) : FAct → ValEnv → Val × τ → Prop where
  | letAct {ρ x e v a w} : evalM cf .empty ρ e = .ok v → Strands cf h a (ρ.extend x v) w →
      Strands cf h (.letAct x e a) ρ w
  | req {ρ c a w} : evalM cf .empty ρ c = .ok (.bool true) → Strands cf h a ρ w → Strands cf h (.req c a) ρ w
  | any {ρ bs a w} : a ∈ bs → Strands cf h a ρ w → Strands cf h (.any bs) ρ w
  | oneOf {ρ x d xs v a w} : evalM cf .empty ρ d = .ok (.set xs) → v ∈ xs → Strands cf h a (ρ.extend x v) w →
      Strands cf h (.oneOf x d a) ρ w
  /-- The operation returned `r` in the world `w'`, and the rest has no run from there. -/
  | opStuck {ρ n arg x k a r w w'} : evalM cf .empty ρ arg = .ok a →
      (Act.zoom (Lens.snd Val τ) (h _ (.call n a))).Run w (.ok r w') →
      (∀ o, ¬ (wrld h (k.den cf (ρ.extend x r))).Run w' o) → Strands cf h (.op n arg x k) ρ w
  | opLater {ρ n arg x k a r w w'} : evalM cf .empty ρ arg = .ok a →
      (Act.zoom (Lens.snd Val τ) (h _ (.call n a))).Run w (.ok r w') →
      Strands cf h k (ρ.extend x r) w' → Strands cf h (.op n arg x k) ρ w

mutual
/-- `Strands` under the handler `H`, on the substituted action's environment (the handler's
state in `hV`): some result of an operation after which the rest yields no state and no
error, here or later. -/
def FAct.strands (cf : Cfg) (H : Ops) : FAct → ValEnv → Bool
  | .ret _, _ => false
  | .letAct x e a, ρ => match evalM cf .empty ρ e with
    | .ok v => a.strands cf H (ρ.extend x v)
    | .err => false
  | .req c a, ρ => match evalM cf .empty ρ c with
    | .ok (.bool true) => a.strands cf H ρ
    | _ => false
  | .any bs, ρ => FAct.strandsL cf H bs ρ
  | .oneOf x d a, ρ => match evalM cf .empty ρ d with
    | .ok (.set xs) => (sortVals xs).any fun v => a.strands cf H (ρ.extend x v)
    | _ => false
  | .op n arg x k, ρ => match evalM cf .empty ρ arg with
    | .ok a => (evalActionM cf (ρ.extend aV a) (H.body n)).1.any fun v =>
      match v with
      | .pair c' r =>
        let ρ' := (ρ.extend hV c').extend x r
        let out := evalActionM cf ρ' (k.inline H)
        (out.1.isEmpty && !out.2) || k.strands cf H ρ'
      | _ => false
    | .err => false
def FAct.strandsL (cf : Cfg) (H : Ops) : List FAct → ValEnv → Bool
  | [], _ => false
  | a :: rest, ρ => a.strands cf H ρ || FAct.strandsL cf H rest ρ
end

theorem FAct.strandsL_iff (H : Ops) (ρ : ValEnv) : ∀ bs : List FAct,
    FAct.strandsL cf H bs ρ = true ↔ ∃ a ∈ bs, a.strands cf H ρ = true
  | [] => by simp [FAct.strandsL]
  | b :: rest => by simp [FAct.strandsL, FAct.strandsL_iff H ρ rest]

/-- An action that agrees with a result has no run exactly when the result is empty and did
not err. -/
theorem Sim.no_run {x : Act (Val × Val) Unit Unit} {w : Val × Val} {r : List Val × Bool}
    (h : Sim x w r) : (∀ o, ¬ x.Run w o) ↔ (r.1.isEmpty && !r.2) = true := by
  simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true']
  constructor
  · intro hn
    constructor
    · cases hr : r.1 with
      | nil => rfl
      | cons v vs =>
        obtain ⟨d', c', rfl⟩ := h.pairs v (hr ▸ List.mem_cons_self)
        exact absurd ((h.ok d' c').2 (hr ▸ List.mem_cons_self)) (hn _)
    · cases hr : r.2 with
      | false => rfl
      | true => obtain ⟨e, w', hrun⟩ := h.err.2 hr; exact absurd hrun (hn _)
  · rintro ⟨h1, h2⟩ o hrun
    cases o with
    | ok a w' =>
      obtain ⟨d', c'⟩ := w'
      have := (h.ok d' c').1 hrun
      rw [h1] at this; cases this
    | err e w' =>
      have := h.err.1 ⟨e, w', hrun⟩
      rw [h2] at this; cases this

/-- **The decided commit violation is the semantic one**, under the model's handler. -/
theorem strands_iff (H : Ops) (hH : H.okB = true) : ∀ (A : FAct), A.wf H.hidden = true →
    ∀ (ρi ρd : ValEnv) (d c : Val), (∀ y, y ∉ H.hidden → ρi y = ρd y) → ρi hV = some c →
      (A.strands cf H ρi = true ↔ Strands cf (hdOf cf H) A ρd (d, c)) := by
  have hhV : hV ∈ H.hidden := by simp [Ops.hidden]
  have haV : aV ∈ H.hidden := by simp [Ops.hidden]
  have hin : ∀ {x : Var}, (!H.hidden.contains x) = true → x ∉ H.hidden := by
    intro x h; simpa using h
  have hext : ∀ {ρi ρd : ValEnv} {x : Var} (v : Val), (∀ y, y ∉ H.hidden → ρi y = ρd y) →
      ∀ y, y ∉ H.hidden → ρi.extend x v y = ρd.extend x v y := by
    intro ρi ρd x v h y hy
    simp only [ValEnv.extend]
    split
    · rfl
    · exact h y hy
  have hkeep : ∀ {ρi : ValEnv} {x : Var} {c : Val} (v : Val), (!H.hidden.contains x) = true →
      ρi hV = some c → ρi.extend x v hV = some c := by
    intro ρi x c v hx hc
    have : hV ≠ x := fun h => hin hx (h ▸ hhV)
    simp [ValEnv.extend, this, hc]
  intro A
  induction A using FAct.ind with
  | ret e =>
    intro _ ρi ρd d c _ _
    simp only [FAct.strands, Bool.false_eq_true, false_iff]
    intro h; cases h
  | letAct x e a ih =>
    intro hw ρi ρd d c hag hc
    simp only [FAct.wf, Bool.and_eq_true] at hw
    simp only [FAct.strands, fresh_eval hw.1.1 hag]
    cases he : evalM cf .empty ρd e with
    | err =>
      simp only [Bool.false_eq_true, false_iff]
      intro h; cases h with | letAct h1 _ => rw [he] at h1; cases h1
    | ok v =>
      rw [ih hw.2 _ _ d c (hext v hag) (hkeep v hw.1.2 hc)]
      exact ⟨fun h => .letAct he h, fun h => by
        cases h with | letAct h1 h => rw [he] at h1; cases h1; exact h⟩
  | req c' a ih =>
    intro hw ρi ρd d c hag hc
    simp only [FAct.wf, Bool.and_eq_true] at hw
    simp only [FAct.strands, fresh_eval hw.1 hag]
    have hno : (∀ h : evalM cf .empty ρd c' = .ok (.bool true), False) →
        ¬ Strands cf (hdOf cf H) (.req c' a) ρd (d, c) := fun hf h => by
      cases h with | req h1 _ => exact hf h1
    cases he : evalM cf .empty ρd c' with
    | err => simp only [Bool.false_eq_true, false_iff]; exact hno fun h => by rw [he] at h; cases h
    | ok v =>
      cases v with
      | bool b =>
        cases b with
        | true =>
          rw [ih hw.2 _ _ d c hag hc]
          exact ⟨fun h => .req he h, fun h => by cases h with | req _ h => exact h⟩
        | false =>
          simp only [Bool.false_eq_true, false_iff]; exact hno fun h => by rw [he] at h; cases h
      | _ => simp only [Bool.false_eq_true, false_iff]; exact hno fun h => by rw [he] at h; cases h
  | any bs ih =>
    intro hw ρi ρd d c hag hc
    simp only [FAct.wf] at hw
    simp only [FAct.strands, FAct.strandsL_iff]
    constructor
    · rintro ⟨a, ha, h⟩
      exact .any ha ((ih a ha (FAct.wfs_mem hw a ha) _ _ d c hag hc).1 h)
    · intro h
      cases h with
      | any ha h => exact ⟨_, ha, (ih _ ha (FAct.wfs_mem hw _ ha) _ _ d c hag hc).2 h⟩
  | oneOf x dm a ih =>
    intro hw ρi ρd d c hag hc
    simp only [FAct.wf, Bool.and_eq_true] at hw
    simp only [FAct.strands, fresh_eval hw.1.1 hag]
    have hno : (∀ xs, evalM cf .empty ρd dm ≠ .ok (.set xs)) →
        ¬ Strands cf (hdOf cf H) (.oneOf x dm a) ρd (d, c) := fun hf h => by
      cases h with | oneOf h1 _ _ => exact hf _ h1
    cases he : evalM cf .empty ρd dm with
    | err => simp only [Bool.false_eq_true, false_iff]; exact hno fun xs h => by rw [he] at h; cases h
    | ok v =>
      cases v with
      | set xs =>
        simp only [List.any_eq_true, mem_sortVals]
        constructor
        · rintro ⟨v, hv, h⟩
          exact .oneOf he hv
            ((ih hw.2 _ _ d c (hext v hag) (hkeep v hw.1.2 hc)).1 h)
        · intro h
          cases h with
          | oneOf h1 hv h =>
            rw [he] at h1; cases h1
            exact ⟨_, hv, (ih hw.2 _ _ d c (hext _ hag) (hkeep _ hw.1.2 hc)).2 h⟩
      | _ =>
        simp only [Bool.false_eq_true, false_iff]
        exact hno fun xs h => by rw [he] at h; cases h
  | op n arg x k ih =>
    intro hw ρi ρd d c hag hc
    simp only [FAct.wf, Bool.and_eq_true] at hw
    obtain ⟨⟨hwa, hwx⟩, hwk⟩ := hw
    simp only [FAct.strands, fresh_eval hwa hag]
    cases he : evalM cf .empty ρd arg with
    | err =>
      simp only [Bool.false_eq_true, false_iff]
      intro h
      cases h with
      | opStuck h1 _ _ => rw [he] at h1; cases h1
      | opLater h1 _ _ => rw [he] at h1; cases h1
    | ok a =>
      have hR : evalActionM cf (ρi.extend aV a) (H.body n) = evalActionM cf (henv c a) (H.body n) := by
        refine evalAction_congr _ fun y hy => ?_
        rcases H.free_body hH n y hy with rfl | rfl
        · show (if hV = aV then some a else ρi hV) =
            (if hV = aV then some a else if hV = hV then some c else none)
          simp only [show hV ≠ aV by decide, ↓reduceIte]; exact hc
        · show (if aV = aV then some a else ρi aV) =
            (if aV = aV then some a else if aV = hV then some c else none)
          simp only [↓reduceIte]
      -- after a result `(c', r)`: the environments agree, the handler's state is `c'`
      have hag' : ∀ (c' r : Val) y, y ∉ H.hidden →
          ((ρi.extend hV c').extend x r) y = (ρd.extend x r) y := by
        intro c' r y hy
        simp only [ValEnv.extend]
        split
        · rfl
        · have h1 : y ≠ hV := fun h => hy (h ▸ hhV)
          simp only [h1, ite_false]; exact hag y hy
      have hc' : ∀ (c' r : Val), ((ρi.extend hV c').extend x r) hV = some c' := by
        intro c' r
        have : hV ≠ x := fun h => hin hwx (h ▸ hhV)
        simp [ValEnv.extend, this]
      dsimp only
      rw [hR]
      simp only [List.any_eq_true]
      constructor
      · rintro ⟨v, hv, h⟩
        cases v with
        | pair c' r =>
          have hrun : (Act.zoom (Lens.snd Val Val) (hdOf cf H _ (.call n a))).Run (d, c)
              (.ok r (d, c')) := (run_hd H n a d c _).2 (.inl ⟨c', r, hv, rfl⟩)
          simp only [Bool.or_eq_true] at h
          rcases h with h | h
          · exact .opStuck he hrun
              ((inline_sim H hH k hwk _ _ d c' (hag' c' r) (hc' c' r)).no_run.2 h)
          · exact .opLater he hrun ((ih hwk _ _ d c' (hag' c' r) (hc' c' r)).1 h)
        | _ => cases h
      · intro h
        have key : ∀ {r : Val} {w' : Val × Val},
            (Act.zoom (Lens.snd Val Val) (hdOf cf H _ (.call n a))).Run (d, c) (.ok r w') →
            ∃ c', Val.pair c' r ∈ (evalActionM cf (henv c a) (H.body n)).1 ∧ w' = (d, c') := by
          intro r w' hrun
          rcases (run_hd H n a d c _).1 hrun with ⟨c', r', hv, ho⟩ | ⟨-, ho⟩
          · cases ho; exact ⟨c', hv, rfl⟩
          · cases ho
        cases h with
        | opStuck h1 hrun hstuck =>
          rw [he] at h1; cases h1
          obtain ⟨c', hv, rfl⟩ := key hrun
          refine ⟨_, hv, ?_⟩
          simp only [Bool.or_eq_true]
          exact .inl ((inline_sim H hH k hwk _ _ d c' (hag' c' _) (hc' c' _)).no_run.1 hstuck)
        | opLater h1 hrun hlater =>
          rw [he] at h1; cases h1
          obtain ⟨c', hv, rfl⟩ := key hrun
          refine ⟨_, hv, ?_⟩
          simp only [Bool.or_eq_true]
          exact .inr ((ih hwk _ _ d c' (hag' c' _) (hc' c' _)).2 hlater)

namespace FxModel

/-- The commit check at one state of the substituted model. -/
def strandsAt (F : FxModel) : Val → Bool
  | .pair d c => F.next.strands F.cfg F.ops (((Model.env (.pair d c)).extend hV c).extend "self" d)
  | _ => false

/-- **The commit rule at the reachable states**: from no reachable world does a run of
`next` under the model's handler perform an operation and then have no way to finish. -/
def Committed (F : FxModel) : Prop :=
  ∀ d c, Reachable F.subst.Init F.subst.Next (.pair d c) →
    ¬ Strands F.cfg (hdOf F.cfg F.ops) F.next (Model.env d) (d, c)

theorem strandsAt_iff (F : FxModel) (hw : F.wfB = true) (d c : Val) :
    F.strandsAt (.pair d c) = true ↔ Strands F.cfg (hdOf F.cfg F.ops) F.next (Model.env d) (d, c) := by
  simp only [wfB, Bool.and_eq_true] at hw
  refine strands_iff F.ops hw.1.1 F.next hw.2 _ _ d c (fun y hy => ?_) ?_
  · have h1 : y ≠ hV := fun h => hy (h ▸ by simp [Ops.hidden])
    simp only [ValEnv.extend, Model.env, h1, ite_false]
    by_cases hs : y = "self" <;> simp [hs]
  · simp [ValEnv.extend, hV]

theorem committed_of_check (F : FxModel) (hw : F.wfB = true)
    (h : ∀ s, Reachable F.subst.Init F.subst.Next s → F.strandsAt s = false) : F.Committed :=
  fun d c hr hs => by
    have := (F.strandsAt_iff hw d c).2 hs
    rw [h _ hr] at this
    cases this

end FxModel

end Pipeline
