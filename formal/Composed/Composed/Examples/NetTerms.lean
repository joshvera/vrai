import Composed.EffectSourceCommit
import Composed.Examples.NetCommit
import Composed.Examples.NetSource

/-!
# Example: the token-passing actions as source terms, the cost of commit, two interfaces

Terms of the source calculus (`EffectSource.lean`) over the network of `NetEffect.lean`, with
data `Nat` and the network handle in variable `0`, and what the discipline theorems of
`EffectSourceCommit.lean` say of them.

* **The two actions of the workload as terms.** `passS i` and `deliverS` correspond to
  `NetEffect.pass i` and `NetEffect.deliver`, written with the network as a value. Both are well
  typed, committed and perform one operation per run. For `deliverS` the correspondence is a
  theorem: the good logged runs of its translation are those of `deliver`
  (`deliverS_deliver`). For `passS` it is by reading only.
* `deliverS_extends`: under the bag model, the source run of `deliverS` that stands at a prefix
  goes on to a good end (`source_commit_oneOp`): the model checker is asked for nothing.
  `deliverS_discipline`: the headline `discipline` for the total FIFO driver against the bag.
* **The cost of commit.** `deliverGuardS` receives a message and then requires it to be for a
  node (`< 2`). The guard is on an operation's result, so the term is well typed but not
  committed, neither is its translation, and under the bag a run that received another message
  has no continuation (`deliverGuardS_stranded`). `deliverTotalS` handles every message, by
  dropping the ones the guard refused: it is committed, and it has every good run of the
  guarded term (`deliverTotalS_covers`). The rule forces the model to say what happens to a
  message the action does not want.
* **Two interfaces are one handle over the sum.** `Disk` is a second signature, with a model
  (`cell`) and a driver with its own state (`journal`). `deliverLogS` receives on the network
  and writes the message to the disk: one live handle over `ESum Net Disk`, whose state is the
  pair. It is well typed and committed, and `deliverLogS_driver` is
  `representation_independence` for the pair of drivers against the pair of models
  (`Handler.hsim_pair`). Two fields, each linear on its own, and per-key instances are not
  covered.
-/

namespace Composed.Examples.NetSource

open Composed.Prog Composed.Source Composed.Examples.NetEffect

/-! ## `pass` and `deliver` as terms -/

/-- `NetEffect.pass i`: node `i` gives up the token (a guard, before the operation) and sends it
to the other node; if the send is dropped, node `i` takes the token back. -/
def passS (i : Nat) : Tm Net St Unit Nat :=
  .act 1 (fun _ => Act.bind Act.get fun s => Act.bind (Act.assume (s.tok = some i)) fun _ =>
      Act.bind (Act.set ⟨none⟩) fun _ => Act.pure 0) []
    (.op 0 2 (fun _ => Net.send (1 - i)) encSend 0 []
      (.ite (fun b => b == 1) 2
        (.ret 2 0)
        (.act 3 (fun _ => Act.bind (Act.set ⟨some i⟩) fun _ => Act.pure 0) [] (.ret 3 0))))

/-- `NetEffect.deliver`: receive a message and give its destination the token. -/
def deliverS : Tm Net St Unit Nat :=
  .op 0 1 (fun _ => Net.recv) id 0 []
    (.act 2 (fun ds => Act.bind (Act.set ⟨some (ds.headD 0)⟩) fun _ => Act.pure 0) [1]
      (.ret 2 0))

theorem passS_wt (i : Nat) : WT [] 0 (passS i) :=
  .act (by simp) (by decide)
    (.op (by simp) (by simp) (by decide)
      (.ite (by simp) (.ret (by simp)) (.act (by simp) (by decide) (.ret (by simp)))))

theorem deliverS_wt : WT [] 0 deliverS :=
  .op (by simp) (by simp) (by decide) (.act (by simp) (by decide) (.ret (by simp)))

/-- The guard of `passS` comes before its operation; what follows the send has none. -/
theorem passS_committed (i : Nat) : SCommitted (passS i) :=
  ⟨trivial, fun _ => ⟨Act.noGuard_det, fun _ => Act.noGuard_det⟩, trivial⟩

theorem deliverS_committed : SCommitted deliverS :=
  ⟨fun _ => ⟨Act.noGuard_det, fun _ => Act.noGuard_det⟩, trivial⟩

theorem passS_oneOp (i : Nat) : SOneOp (passS i) := ⟨trivial, trivial⟩

theorem deliverS_oneOp : SOneOp deliverS := trivial

/-- **`deliverS` is `deliver`**: the good logged runs of its translation, in any world and under
any network, are those of `NetEffect.deliver`, with the same log and end. -/
theorem deliverS_deliver {τ : Type} (hd : Handler Net τ Unit) (δ : Var → Nat) (w w' : St × τ)
    (tr : List (Event Net)) :
    (∃ d, RunL (worldH St hd) (inWorld τ (trans deliverS δ)) w tr (.ok d w')) ↔
      RunL (worldH St hd) (inWorld τ deliver) w tr (.ok () w') := by
  constructor
  · rintro ⟨d, hr⟩
    rcases runL_bind_iff.1 hr with ⟨r, ⟨s₁, t₁⟩, tr₁, tr₂, h₁, h₂, rfl⟩ | ⟨_, _, _, he⟩
    · rcases runL_bind_iff.1 h₂ with ⟨d', ⟨s₂, t₂⟩, tra, trb, ha, hb, rfl⟩ | ⟨_, _, _, he⟩
      · obtain ⟨rfl, o, ho, he⟩ := runL_wact_inv ha
        obtain ⟨rfl, o', ho', he'⟩ := runL_wact_inv hb
        rw [Act.run_pure] at ho'
        subst ho'
        cases he'
        have ho₂ : o = .ok 0 ⟨some r⟩ := by
          simpa [Act.run_bind, Act.run_set, Act.run_pure, upd] using ho
        subst ho₂
        cases he
        have h : RunL (worldH St hd) (inWorld τ deliver) w (tr₁ ++ [])
            (.ok () (⟨some r⟩, t₁)) :=
          RunL.bindOk h₁ (runL_wact (hd := hd) (t := t₁)
            (Act.run_set.2 rfl : (Act.set ⟨some r⟩ : Act St Unit Unit).Run s₁ _))
        simp only [List.append_nil] at h ⊢
        exact h
      · cases he
    · cases he
  · intro hr
    rcases runL_bind_iff.1 hr with ⟨r, ⟨s₁, t₁⟩, tr₁, tr₂, h₁, h₂, rfl⟩ | ⟨_, _, _, he⟩
    · obtain ⟨rfl, o, ho, he⟩ := runL_wact_inv h₂
      rw [Act.run_set] at ho
      subst ho
      cases he
      have ha : (Act.bind (Act.set (⟨some r⟩ : St)) fun _ => (Act.pure 0 : Act St Unit Nat)).Run
          s₁ (.ok 0 ⟨some r⟩) := by
        simp [Act.run_bind, Act.run_set, Act.run_pure]
      have h : RunL (worldH St hd) (inWorld τ (trans deliverS δ)) w (tr₁ ++ ([] ++ []))
          (.ok (upd (upd δ 1 r) 2 0 2) (⟨some r⟩, t₁)) :=
        RunL.bindOk h₁ (RunL.bindOk (runL_wact (hd := hd) (t := t₁) ha)
          (runL_wact (hd := hd) (t := t₁) (Act.run_pure.2 rfl)))
      simp only [List.append_nil] at h ⊢
      exact ⟨_, h⟩
    · cases he

/-! ## The commit theorems on `deliverS` -/

theorem deliverS_noLoop : SNoLoop deliverS := ⟨fun _ => ⟨trivial, fun _ => trivial⟩, trivial⟩

/-- `deliverS` has no failing run under the bag network: neither `recv` nor its step fails. -/
theorem deliverS_no_fail (ob : List Nat → Nat) {env : Env Nat (List Nat)} {s : St}
    (tr : List (Event Net)) (err : Unit) (s' : St) :
    ¬ SEval bag ob deliverS env s tr (.err err s') := by
  intro hs
  unfold deliverS at hs
  cases hs with
  | opOk hh hc hk =>
    cases hk with
    | actOk ha hk => cases hk
    | actErr ha => simp [Act.run_bind, Act.run_set, Act.run_pure] at ha
  | opErr hh hc =>
    simp [bag, Act.run_bind, Act.run_get, Act.run_pick, Act.run_set, Act.run_pure] at hc

/-- **Every prefix of `deliverS` under the bag network extends**, and it is the run that stands
at the prefix that goes on. The term is well typed, committed and performs one operation, so
nothing is asked of the model checker and no invariant is used. -/
theorem deliverS_extends (ob : List Nat → Nat) {δ : Var → Nat} {env : Env Nat (List Nat)}
    {t : List Nat} {s : St} (hrel : Rel [] 0 env δ t) {tr : List (Event Net)} {w : World}
    (hp : SPrefix bag ob deliverS env s tr w) :
    ∃ tr' d t' s', SVia bag ob deliverS env s tr w tr' (.ok (d, t') s') :=
  source_commit_oneOp ob deliverS_wt hrel deliverS_committed deliverS_oneOp
    (shalts_of_noLoop ob bag_noLoop deliverS_wt deliverS_noLoop s hrel)
    (deliverS_no_fail ob) hp

/-- **The discipline, for `deliverS` under the total FIFO driver against the bag model.** The
driver's run that stands at a prefix goes on; if it ends well, the bag model has the run. -/
theorem deliverS_discipline (ob₁ ob₂ : List Nat → Nat) {δ : Var → Nat}
    {env₁ env₂ : Env Nat (List Nat)} {t : List Nat} {s : St} (h₁ : Rel [] 0 env₁ δ t)
    (h₂ : Rel [] 0 env₂ δ t) {tr : List (Event Net)} {w : World}
    (hp : SPrefix totalFifo ob₁ deliverS env₁ s tr w) :
    ∃ tr' o, SVia totalFifo ob₁ deliverS env₁ s tr w tr' o ∧
      ∀ d t₁' s', o = .ok (d, t₁') s' →
        Replay totalFifo (tr ++ tr') t t₁' ∧
        ∃ t₂', SEval bag ob₂ deliverS env₂ s (tr ++ tr') (.ok (d, t₂') s') ∧ t₁' = t₂' :=
  discipline totalFifo_hsim totalFifo_total ob₁ ob₂ deliverS_wt deliverS_committed h₁ h₂ rfl
    (shalts_of_noLoop ob₁ totalFifo_noLoop deliverS_wt deliverS_noLoop s h₁) hp

/-! ## The cost of commit: a guard on a received message -/

/-- Receive a message and require it to be for a node; then give that node the token. The usual
way to write a selective receive in a specification. -/
def deliverGuardS : Tm Net St Unit Nat :=
  .op 0 1 (fun _ => Net.recv) id 0 []
    (.act 2 (fun ds => Act.bind (Act.assume (ds.headD 0 < 2)) fun _ =>
        Act.bind (Act.set ⟨some (ds.headD 0)⟩) fun _ => Act.pure 0) [1]
      (.ret 2 0))

/-- Receive a message; give its destination the token if it is for a node, and drop it if not. -/
def deliverTotalS : Tm Net St Unit Nat :=
  .op 0 1 (fun _ => Net.recv) id 0 []
    (.ite (fun d => decide (d < 2)) 1
      (.act 2 (fun ds => Act.bind (Act.set ⟨some (ds.headD 0)⟩) fun _ => Act.pure 0) [1]
        (.ret 2 0))
      (.act 2 (fun _ => Act.pure 0) [] (.ret 2 0)))

/-- The guarded term respects opacity and linearity... -/
theorem deliverGuardS_wt : WT [] 0 deliverGuardS :=
  .op (by simp) (by simp) (by decide) (.act (by simp) (by decide) (.ret (by simp)))

/-- ...and breaks commit: its guard is on the result of the operation. -/
theorem deliverGuardS_not_committed : ¬ SCommitted deliverGuardS := by
  intro h
  have h' : (∀ ds : List Nat, (Act.bind (Act.assume (σ := St) (ε := Unit) (ds.headD 0 < 2))
      fun _ => Act.bind (Act.set ⟨some (ds.headD 0)⟩) fun _ => Act.pure 0).NoGuard) ∧ True := h
  obtain ⟨o, ho⟩ := (h'.1 [2]).1 ⟨none⟩
  simp [Dom.Mem] at ho

/-- Neither is its translation committed, whatever the data environment. -/
theorem deliverGuard_not_committed (δ : Var → Nat) : ¬ (trans deliverGuardS δ).Committed := by
  rintro (⟨h, -⟩ | ⟨-, h⟩)
  · exact h
  · obtain ⟨o, ho⟩ := (h 2).1.1 ⟨none⟩
    simp [upd, Dom.Mem] at ho

theorem recv_two : (bag _ Net.recv).Run [2] (.ok 2 []) := by
  simp only [bag, Act.run_get_bind]
  refine Act.run_pick_bind.2 ⟨2, by simp [Dom.Mem], ?_⟩
  simp [Act.run_bind, Act.run_set, Act.run_pure]

theorem recv_two_inv {r : Nat} {t' : List Nat} (h : (bag _ Net.recv).Run [2] (.ok r t')) :
    r = 2 := by
  simp only [bag, Act.run_get_bind] at h
  obtain ⟨d, hd, h⟩ := Act.run_pick_bind.1 h
  have hd' : d = 2 := by simpa [Dom.Mem] using hd
  subst hd'
  have := h
  simp [Act.run_bind, Act.run_set, Act.run_pure] at this
  exact this.1

/-- With only a message for no node in flight, the guarded term has no run that ends. -/
theorem deliverGuardS_no_run (ob : List Nat → Nat) {env : Env Nat (List Nat)} {s : St}
    (h : env 0 = .hnd [2]) (tr : List (Event Net)) (o : Out St Unit (Nat × List Nat)) :
    ¬ SEval bag ob deliverGuardS env s tr o := by
  intro hs
  unfold deliverGuardS at hs
  cases hs with
  | opOk hh hc hk =>
    rw [h] at hh
    cases hh
    have hr := recv_two_inv hc
    subst hr
    cases hk with
    | actOk ha _ => simp [obsArgs, upd, Val.obs, Act.run_bind, Act.run_assume] at ha
    | actErr ha => simp [obsArgs, upd, Val.obs, Act.run_bind, Act.run_assume] at ha
  | opErr hh hc =>
    simp [bag, Act.run_bind, Act.run_get, Act.run_pick, Act.run_set, Act.run_pure] at hc

/-- **The guarded term strands a received message.** Under the bag model, from a network that
holds a message for no node, a run of `deliverGuardS` performs the receive, and that run has no
continuation. The message is gone from the network and no line says so. -/
theorem deliverGuardS_stranded (ob : List Nat → Nat) (s : St) {env : Env Nat (List Nat)}
    (h : env 0 = .hnd [2]) :
    SPrefix bag ob deliverGuardS env s [⟨Net.recv, 2⟩] (s, []) ∧
    ∀ tr' o, ¬ SVia bag ob deliverGuardS env s [⟨Net.recv, 2⟩] (s, []) tr' o :=
  ⟨.op h recv_two, fun _ o hv => deliverGuardS_no_run ob h _ o hv.seval⟩

/-- The total version respects all three rules. -/
theorem deliverTotalS_wt : WT [] 0 deliverTotalS :=
  .op (by simp) (by simp) (by decide)
    (.ite (by simp) (.act (by simp) (by decide) (.ret (by simp)))
      (.act (by simp) (by decide) (.ret (by simp))))

theorem deliverTotalS_committed : SCommitted deliverTotalS :=
  ⟨⟨fun _ => ⟨Act.noGuard_det, fun _ => Act.noGuard_det⟩, trivial⟩,
    ⟨fun _ => Act.noGuard_det, trivial⟩⟩

theorem deliverTotalS_oneOp : SOneOp deliverTotalS := ⟨trivial, trivial⟩

/-- **The total version has every good run of the guarded one**, under any network: it adds
only the runs that drop a message for no node. -/
theorem deliverTotalS_covers {τ : Type} (hd : Handler Net τ Unit) (ob : τ → Nat)
    {env : Env Nat τ} {s s' : St} {tr : List (Event Net)} {r : Nat × τ}
    (hs : SEval hd ob deliverGuardS env s tr (.ok r s')) :
    SEval hd ob deliverTotalS env s tr (.ok r s') := by
  unfold deliverGuardS at hs
  cases hs with
  | opOk hh hc hk =>
    refine .opOk hh hc ?_
    cases hk with
    | actOk ha hk =>
      rcases Act.run_bind.1 ha with ⟨_, s₁, hg, ha'⟩ | ⟨_, _, _, he⟩
      · obtain ⟨hlt, hg⟩ := Act.run_assume.1 hg
        cases hg
        refine .iteT ?_ (.actOk ha' hk)
        simpa [obsArgs, upd, Val.obs] using hlt
      · cases he

/-! ## Two interfaces: one handle over the sum -/

/-- A second interface: a disk with one cell. -/
inductive Disk : Type → Type where
  | put (n : Nat) : Disk Unit
  | get : Disk Nat

/-- The model of the disk: the cell. -/
def cell : Handler Disk Nat Unit
  | _, .put n => Act.set n
  | _, .get => Act.get

/-- A driver of the disk with its own state: it keeps every write and reads the last. -/
def journal : Handler Disk (List Nat) Unit
  | _, .put n => Act.modify fun l => n :: l
  | _, .get => Act.bind Act.get fun l => Act.pure (l.headD 0)

/-- The journal simulates the cell: the last write is the cell's value. -/
theorem journal_hsim : HSim (fun (l : List Nat) (n : Nat) => l.headD 0 = n) journal cell := by
  intro β c l n b l' hR ho
  cases c with
  | put m =>
    have : (Out.ok b l' : Out (List Nat) Unit Unit) = .ok () (m :: l) := by
      simpa [journal, Act.modify, Act.run_det] using ho
    cases this
    exact ⟨m, Act.run_set.2 rfl, rfl⟩
  | get =>
    have : (Out.ok b l' : Out (List Nat) Unit Nat) = .ok (l.headD 0) l := by
      simpa [journal, Act.run_get_bind, Act.run_pure] using ho
    cases this
    exact ⟨n, Act.run_get.2 (by rw [hR]), hR⟩

/-- The network and the disk as one signature. -/
abbrev NetDisk := ESum Net Disk

/-- Two handlers over their own states, as one handler over the pair. -/
abbrev both {τ σ : Type} (hn : Handler Net τ Unit) (hk : Handler Disk σ Unit) :
    Handler NetDisk (τ × σ) Unit :=
  Handler.sum (Handler.at (Lens.fst τ σ) hn) (Handler.at (Lens.snd τ σ) hk)

/-- Receive a message on the network, write it to the disk, give its destination the token. The
one live handle (variable `0`) stands for both interfaces. -/
def deliverLogS : Tm NetDisk St Unit Nat :=
  .op 0 1 (fun _ => (Sum.inl Net.recv : NetDisk Nat)) id 0 []
    (.op 0 2 (fun ds => (Sum.inr (Disk.put (ds.headD 0)) : NetDisk Unit)) (fun _ => 0) 0 [1]
      (.act 3 (fun ds => Act.bind (Act.set ⟨some (ds.headD 0)⟩) fun _ => Act.pure 0) [1]
        (.ret 3 0)))

theorem deliverLogS_wt : WT [] 0 deliverLogS :=
  .op (by simp) (by simp) (by decide)
    (.op (by simp) (by simp) (by decide) (.act (by simp) (by decide) (.ret (by simp))))

theorem deliverLogS_committed : SCommitted deliverLogS :=
  ⟨fun _ => ⟨Act.noGuard_det, fun _ => Act.noGuard_det⟩, trivial⟩

/-- **Representation independence for two interfaces.** The counting FIFO network and the
journal disk, each simulating its model through its own relation, run `deliverLogS` as the bag
network and the cell do: same log over both interfaces, same datum and token, related ends. -/
theorem deliverLogS_driver (ob₁ : (Nat × List Nat) × List Nat → Nat) (ob₂ : List Nat × Nat → Nat)
    {δ : Var → Nat} {env₁ : Env Nat ((Nat × List Nat) × List Nat)}
    {env₂ : Env Nat (List Nat × Nat)} {t₁ t₁' : (Nat × List Nat) × List Nat}
    {t₂ : List Nat × Nat} {s s' : St} {tr : List (Event NetDisk)} {d : Nat}
    (h₁ : Rel [] 0 env₁ δ t₁) (h₂ : Rel [] 0 env₂ δ t₂)
    (hR : t₁.1.2 = t₂.1 ∧ t₁.2.headD 0 = t₂.2)
    (hs : SEval (both countFifo journal) ob₁ deliverLogS env₁ s tr (.ok (d, t₁') s')) :
    ∃ t₂', SEval (both bag cell) ob₂ deliverLogS env₂ s tr (.ok (d, t₂') s') ∧
      t₁'.1.2 = t₂'.1 ∧ t₁'.2.headD 0 = t₂'.2 :=
  representation_independence (Handler.hsim_pair countFifo_hsim journal_hsim) ob₁ ob₂
    deliverLogS_wt h₁ h₂ hR hs

/-! A total driver pair over both interfaces: `discipline` at two operations. -/

theorem journal_total : Total journal := by
  intro β c s
  cases c with
  | put n => exact ⟨.ok () (n :: s), by simp [journal, Act.modify, Act.run_det]⟩
  | get => exact ⟨.ok (s.headD 0) s, by simp [journal, Act.run_get_bind, Act.run_pure]⟩

theorem both_total : Total (both totalFifo journal) :=
  total_sum (total_at _ totalFifo_total) (total_at _ journal_total)

theorem journal_noLoop : ∀ β (c : Disk β), (journal β c).NoLoop := by
  intro β c
  cases c <;> simp [journal, Act.NoLoop, Act.modify, Act.get, Act.pure, Act.det]

theorem both_noLoop : ∀ β (c : NetDisk β), (both totalFifo journal β c).NoLoop := by
  intro β c
  cases c with
  | inl c => exact Act.noLoop_zoom _ _ (totalFifo_noLoop _ c)
  | inr c => exact Act.noLoop_zoom _ _ (journal_noLoop _ c)

/-- `discipline` at a two-operation term over two interfaces, with a total driver pair. -/
theorem deliverLogS_discipline (ob₁ : List Nat × List Nat → Nat) (ob₂ : List Nat × Nat → Nat)
    {δ : Var → Nat} {env₁ : Env Nat (List Nat × List Nat)} {env₂ : Env Nat (List Nat × Nat)}
    {t₁ : List Nat × List Nat} {t₂ : List Nat × Nat} {s : St}
    (h₁ : Rel [] 0 env₁ δ t₁) (h₂ : Rel [] 0 env₂ δ t₂)
    (hR : t₁.1 = t₂.1 ∧ t₁.2.headD 0 = t₂.2) {tr : List (Event NetDisk)}
    {w : St × (List Nat × List Nat)}
    (hp : SPrefix (both totalFifo journal) ob₁ deliverLogS env₁ s tr w) :
    ∃ tr' o, SVia (both totalFifo journal) ob₁ deliverLogS env₁ s tr w tr' o ∧
      ∀ d t₁' s', o = .ok (d, t₁') s' →
        Replay (both totalFifo journal) (tr ++ tr') t₁ t₁' ∧
        ∃ t₂', SEval (both bag cell) ob₂ deliverLogS env₂ s (tr ++ tr') (.ok (d, t₂') s') ∧
          (t₁'.1 = t₂'.1 ∧ t₁'.2.headD 0 = t₂'.2) :=
  discipline (Handler.hsim_pair totalFifo_hsim journal_hsim) both_total ob₁ ob₂ deliverLogS_wt
    deliverLogS_committed h₁ h₂ hR
    (shalts_of_noLoop ob₁ both_noLoop deliverLogS_wt
      ⟨fun _ => ⟨trivial, fun _ => trivial⟩, trivial⟩ s h₁) hp
end Composed.Examples.NetSource
