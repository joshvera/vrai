import Composed.EffectSourceRuns
import Composed.Examples.NetEffect

/-!
# Example: the source calculus on the network, and why its two rules are needed

Terms of `EffectSource.lean` over the network signature `Net` of `NetEffect.lean`, with data
`Nat`. The network handle is variable `0`.

* `drainS` corresponds to `NetEffect.drain`, written with the network as a value: a loop that
  asks `pending`, receives, and threads the handle. It is well typed (`drainS_wt`), so a
  counting FIFO driver's good runs of it are the bag model's (`drainS_driver`, by
  `representation_independence`).
* **Opacity is needed.** `peek` passes the handle to a data primitive. It is ill typed
  (`peek_ill_typed`), and `peek_breaks`: with the counting FIFO observed through its private
  count, no observation function on the model's messages in flight makes the conclusion of
  `representation_independence` hold of it.
* **The ban on construction is needed.** `forgeEmpty` sends and then returns a network it made
  from no data. It is ill typed in every context (`forge_ill_typed`), and `forge_breaks`: it has
  a run that logs the send and returns an empty network from an empty one, which no workload in
  the world has, and which the frame excludes.
* **Linearity is needed.** `restore` aliases the handle, sends on it, drops the handle the send
  returned and returns the old one. It is ill typed (`restore_ill_typed`) and it has a run under
  `bag` that logs the send and returns the network unchanged (`restore_run`). No workload in the
  world has such a run, under any network that refines the contract (`restore_no_world_run`):
  after a logged successful send the network holds one message more (`send_replay`). So no
  driver follows it, adequacy fails for it (`restore_not_adequate`), and so does the frame
  (`restore_not_framed`).
-/

namespace Composed.Examples.NetSource

open Composed.Prog Composed.Source Composed.Examples.NetEffect

/-- The result of a send as a datum: `1` sent, `0` dropped. -/
def encSend : Except NetErr Unit → Nat
  | .ok _ => 1
  | .error _ => 0

/-! ## A well-typed loop -/

/-- One round of `drainS`: ask whether a message is in flight; if so receive it, give its
destination the token and go round again (`0`), else finish (`1`). -/
def drainBody : Tm Net St Unit Nat :=
  .op 0 2 (fun _ => Net.pending) Bool.toNat 0 []
    (.ite (fun b => b == 1) 2
      (.op 0 3 (fun _ => Net.recv) id 0 []
        (.act 4 (fun ds => Act.bind (Act.set ⟨some (ds.headD 0)⟩) fun _ => Act.pure 0) [3]
          (.ret 4 0)))
      (.act 4 (fun _ => Act.pure 1) [] (.ret 4 0)))

/-- The counterpart of `NetEffect.drain` with the network as a value: variable `0` is the
network, `1` the loop's datum. No theorem relates the two programs; `deliverS_deliver` in
`NetTerms.lean` does for `deliver`. -/
def drainS : Tm Net St Unit Nat :=
  .iter (fun d => if d = 0 then .inl 0 else .inr 0) 1 0 drainBody

theorem drainS_wt : WT [1] 0 drainS :=
  .iter (by simp) (by decide)
    (.op (by simp) (by simp) (by decide)
      (.ite (by simp)
        (.op (by simp) (by simp) (by decide)
          (.act (by simp) (by decide) (.ret (by simp))))
        (.act (by simp) (by decide) (.ret (by simp)))))

/-- A counting FIFO driver's good runs of `drainS` are the bag model's, with the same log: the
driver's queue stays the model's messages in flight. -/
theorem drainS_driver (ob₁ : Nat × List Nat → Nat) (ob₂ : List Nat → Nat) {δ : Var → Nat}
    {env₁ : Env Nat (Nat × List Nat)} {env₂ : Env Nat (List Nat)} {t₁ t₁' : Nat × List Nat}
    {s s' : St} {tr : List (Event Net)} {d : Nat} (h₁ : Rel [1] 0 env₁ δ t₁)
    (h₂ : Rel [1] 0 env₂ δ t₁.2)
    (hs : SEval countFifo ob₁ drainS env₁ s tr (.ok (d, t₁') s')) :
    SEval bag ob₂ drainS env₂ s tr (.ok (d, t₁'.2) s') := by
  obtain ⟨t₂', hs₂, rfl⟩ :=
    representation_independence countFifo_hsim ob₁ ob₂ drainS_wt h₁ h₂ rfl hs
  exact hs₂

/-! ## Opacity is needed -/

/-- Pass the network to a data primitive and return what it saw. -/
def peek : Tm Net Unit Unit Nat := .prim 1 (fun ds => ds.headD 0) [0] (.ret 1 0)

theorem peek_ill_typed (Γ : List Var) (h0 : 0 ∉ Γ) : ¬ WT Γ 0 peek := by
  intro h
  unfold peek Tm.prim at h
  cases h with
  | act hys _ _ => exact h0 (hys 0 (by simp))

/-- `peek` returns the observation of the handle it was given. -/
theorem peek_run {τ : Type} (hd : Handler Net τ Unit) (ob : τ → Nat) {env : Env Nat τ} {t : τ}
    (h : env 0 = .hnd t) : SEval hd ob peek env () [] (.ok (ob t, t) ()) := by
  have hr := SEval.ret (hd := hd) (ob := ob) (x := 1) (s := ()) (env := upd env 1 (.data (ob t)))
    (t := t) (h := 0) (by rw [upd_other _ _ (by decide)]; exact h)
  rw [upd_same] at hr
  refine SEval.actOk (d := ob t) (s' := ()) (Act.run_pure.2 ?_) hr
  simp [obsArgs, h, Val.obs]

/-- And nothing else. -/
theorem peek_inv {τ : Type} {hd : Handler Net τ Unit} {ob : τ → Nat} {env : Env Nat τ} {t t' : τ}
    {d : Nat} {tr : List (Event Net)} (h : env 0 = .hnd t)
    (hs : SEval hd ob peek env () tr (.ok (d, t') ())) : d = ob t := by
  unfold peek Tm.prim at hs
  cases hs with
  | actOk ha hk =>
    rw [Act.run_pure] at ha
    cases ha
    cases hk with
    | ret hh =>
      rw [upd_same]
      simp [obsArgs, h, Val.obs]

/-- **Without opacity, representation independence fails.** The counting FIFO simulates the bag
(`countFifo_hsim`), and a primitive that reads its private count tells apart two of its states
that the same model state simulates. So whatever a primitive sees of the model's network
(`ob₂`), the conclusion of `representation_independence` fails for `peek`. -/
theorem peek_breaks (ob₂ : List Nat → Nat) :
    ¬ ∀ (δ : Var → Nat) (env₁ : Env Nat (Nat × List Nat)) (env₂ : Env Nat (List Nat))
        (t₁ t₁' : Nat × List Nat) (t₂ : List Nat) (d : Nat),
        Rel [] 0 env₁ δ t₁ → Rel [] 0 env₂ δ t₂ → t₁.2 = t₂ →
        SEval countFifo Prod.fst peek env₁ () [] (.ok (d, t₁') ()) →
        ∃ t₂', SEval bag ob₂ peek env₂ () [] (.ok (d, t₂') ()) ∧ t₁'.2 = t₂' := by
  intro H
  have key : ∀ k : Nat, k = ob₂ [] := by
    intro k
    have h₁ : Rel [] 0 (initEnv (fun _ => 0) 0 ((k, []) : Nat × List Nat)) (fun _ => 0) (k, []) :=
      rel_initEnv _ _ (by simp)
    have h₂ : Rel [] 0 (initEnv (fun _ => 0) 0 ([] : List Nat)) (fun _ => 0) [] :=
      rel_initEnv _ _ (by simp)
    obtain ⟨t₂', hs, _⟩ := H _ _ _ _ _ _ _ h₁ h₂ rfl (peek_run countFifo Prod.fst h₁.1)
    exact peek_inv h₂.1 hs
  have h0 := key 0
  have h1 := key 1
  omega

/-! ## Linearity is needed -/

/-- Alias the network (`1`), send on it, drop the network the send returned (`2`) and return the
old one. -/
def restore (d : Nat) : Tm Net Unit Unit Nat :=
  .cp 1 0 (.op 2 3 (fun _ => Net.send d) encSend 0 [] (.ret 3 1))

theorem restore_ill_typed (d : Nat) (Γ : List Var) (h0 : 0 ∉ Γ) : ¬ WT Γ 0 (restore d) := by
  intro h
  unfold restore at h
  cases h with
  | cpData hx _ _ => exact h0 hx
  | cpHnd _ hk => cases hk

/-- The log of one successful send. -/
abbrev sent (d : Nat) : List (Event Net) := [⟨Net.send d, .ok ()⟩]

/-- **`restore` sends and puts the old network back**: the send is logged, and the returned
handle is the one the term was given. -/
theorem restore_run (d : Nat) (ob : List Nat → Nat) {env : Env Nat (List Nat)} {t : List Nat}
    (h : env 0 = .hnd t) : SEval bag ob (restore d) env () (sent d) (.ok (1, t) ()) := by
  have hr := SEval.ret (hd := bag) (ob := ob) (x := 3) (s := ()) (h := 1) (t := t)
    (env := upd (upd (upd env 1 (env 0)) 2 (.hnd (t ++ [d]))) 3 (.data (encSend (.ok ()))))
    (by rw [upd_other _ _ (by decide), upd_other _ _ (by decide), upd_same]; exact h)
  rw [upd_same] at hr
  refine SEval.cp (SEval.opOk (t := t) (t' := t ++ [d]) (r := Except.ok ()) ?_ ?_ hr)
  · rw [upd_other _ _ (by decide)]; exact h
  · simp [bag, Act.run_bind, Act.modify, Act.run_det, Act.run_pure]

/-- Under a network that refines the contract, a logged successful send adds its message. -/
theorem send_replay {hd : Handler Net (List Nat) Unit} (href : Refines hd contract) {d : Nat}
    {t t' : List Nat} (h : Replay hd (sent d) t t') : t' = t ++ [d] := by
  cases h with
  | cons hc hr =>
    cases hr
    have := href _ (Net.send d) (fun r n => r = Except.ok () → n = t ++ [d]) (fun _ _ => True) t
      ⟨fun _ => rfl, fun e he => nomatch he⟩ _ hc
    exact this rfl

/-- **No workload in the world does what `restore` does**: under a network that refines the
contract, no program placed in the world logs a successful send and leaves the network as it
was. A driver runs such programs, so no driver follows `restore`. -/
theorem restore_no_world_run {hd : Handler Net (List Nat) Unit} (href : Refines hd contract)
    (d : Nat) {ρ α : Type} (x : Prog Net ρ Unit α) (s s' : ρ) (t : List Nat) (a : α) :
    ¬ RunL (Handler.at (Lens.snd ρ (List Nat)) hd) (inWorld (List Nat) x) (s, t) (sent d)
      (.ok a (s', t)) := by
  intro hr
  have ht : t = t ++ [d] := send_replay href (frame_runL hr (framed_inWorld x) trivial)
  have hl := congrArg List.length ht
  simp at hl

/-- Adequacy fails for `restore`: it has a source run that its translation has not. -/
theorem restore_not_adequate (d : Nat) (ob : List Nat → Nat) (δ : Var → Nat) (t : List Nat) :
    SEval bag ob (restore d) (initEnv δ 0 t) () (sent d) (.ok (1, t) ()) ∧
    ¬ RunL (Handler.at (Lens.snd Unit (List Nat)) bag) (inWorld (List Nat) (trans (restore d) δ))
      ((), t) (sent d) (.ok 1 ((), t)) :=
  ⟨restore_run d ob (upd_same _ _ _), restore_no_world_run bag_refines d _ _ _ _ _⟩

/-- The frame fails for `restore`: the handle it returns is not the one it was given after the
logged operations. -/
theorem restore_not_framed (d : Nat) (ob : List Nat → Nat) (δ : Var → Nat) (t : List Nat) :
    ∃ t', SEval bag ob (restore d) (initEnv δ 0 t) () (sent d) (.ok (1, t') ()) ∧
      ¬ Replay bag (sent d) t t' := by
  refine ⟨t, restore_run d ob (upd_same _ _ _), fun hr => ?_⟩
  have hl := congrArg List.length (send_replay bag_refines hr)
  simp at hl

/-! ## Opacity is needed: construction -/

/-- Send on the network, then construct an empty network out of no data and return that one. No
handle is read and none is used twice; the term makes one. -/
def forgeEmpty (d : Nat) : Tm Net Unit Unit Nat :=
  .op 1 2 (fun _ => Net.send d) encSend 0 [] (.forge (List Nat) 3 (fun _ => []) [] (.ret 2 3))

theorem forge_ill_typed (d : Nat) (Γ : List Var) (ℓ : Var) : ¬ WT Γ ℓ (forgeEmpty d) := by
  intro h
  unfold forgeEmpty at h
  cases h with
  | op _ _ _ hk => cases hk

/-- From an empty network, `forgeEmpty` logs its send and returns an empty network. -/
theorem forge_run (d : Nat) (ob : List Nat → Nat) {env : Env Nat (List Nat)}
    (h : env 0 = .hnd []) : SEval bag ob (forgeEmpty d) env () (sent d) (.ok (1, []) ()) := by
  have hr := SEval.ret (hd := bag) (ob := ob) (x := 2) (s := ()) (h := 3) (t := [])
    (env := upd (upd (upd env 1 (.hnd ([] ++ [d]))) 2 (.data (encSend (.ok ())))) 3 (.hnd []))
    (upd_same _ _ _)
  rw [upd_other _ _ (by decide), upd_same] at hr
  refine SEval.opOk (t := []) (t' := [] ++ [d]) (r := Except.ok ()) h ?_ (SEval.forge hr)
  simp [bag, Act.run_bind, Act.modify, Act.run_det, Act.run_pure]

/-- **Without the ban on construction, adequacy and the frame fail.** `forgeEmpty` has a run
that logs a successful send and returns the network it started from. No workload in the world
has such a run under any network that refines the contract (`restore_no_world_run`), its own
translation included, and the returned handle is not the initial one after the logged send. -/
theorem forge_breaks (d : Nat) (ob : List Nat → Nat) (δ : Var → Nat) :
    SEval bag ob (forgeEmpty d) (initEnv δ 0 []) () (sent d) (.ok (1, []) ()) ∧
    ¬ RunL (Handler.at (Lens.snd Unit (List Nat)) bag)
      (inWorld (List Nat) (trans (forgeEmpty d) δ)) ((), []) (sent d) (.ok 1 ((), [])) ∧
    ¬ Replay bag (sent d) [] [] := by
  refine ⟨forge_run d ob (upd_same _ _ _), restore_no_world_run bag_refines d _ _ _ _ _,
    fun hr => ?_⟩
  have hl := congrArg List.length (send_replay bag_refines hr)
  simp at hl

/-! ## A run found by the kernel -/

/-- What `Source.runs` lists for `restore 5` on the bag holding `7`: one run, returning the
datum `1` and the old network. -/
theorem restore_listed :
    (runs bag (fun _ => 0) (restore 5) (initEnv (fun _ => 0) 0 [7]) ()).map
      (fun r => (r.2.1, r.2.2.1)) = [(1, [7])] := by decide +kernel

/-- **`seval_of_runs` on `restore`**: the listed run is a run, with no stepping by hand
(compare `restore_run`). -/
theorem restore_run_listed :
    ∃ tr, SEval bag (fun _ => 0) (restore 5) (initEnv (fun _ => 0) 0 [7]) () tr
      (.ok (1, [7]) ()) := by
  have h := restore_listed
  cases hr : runs bag (fun _ => 0) (restore 5) (initEnv (fun _ => 0) 0 [7]) () with
  | nil => rw [hr] at h; cases h
  | cons r l =>
    rw [hr] at h
    have hm : r ∈ runs bag (fun _ => 0) (restore 5) (initEnv (fun _ => 0) 0 [7]) () := by
      rw [hr]; exact List.mem_cons_self ..
    have hs := seval_of_runs hm
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    rw [h.1.1, h.1.2] at hs
    exact ⟨_, hs⟩

end Composed.Examples.NetSource
