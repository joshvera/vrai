import Composed.EffectCommit
import Composed.Examples.NetEffect

/-!
# Example: the commit rule on the token-passing workload

`EffectCommit.lean` proves that the run that performed a logged prefix of an action goes on to
a line under four hypotheses. Here they are discharged for the workload of `NetEffect.lean`
under the bag network, and each is shown to be needed.

* `wacts_extend`: every logged prefix of `pass` and `deliver` extends to a wire line. Both are
  committed (`wacts_committed`), perform one operation per run, so the checker's half holds from
  every state (`wacts_opsLive`, by `opsLive_of_oneOp`), have no loop (`wacts_halts`), and cannot
  fail from the invariant, by the safety proof that was already there (`pass_safe`,
  `deliver_safe`). The invariant `Inv` is used for nothing else.
* `drain_extends`: the same for `drain`, a loop with operations in every round. Its `recv` is
  reached only after `pending` returned `true`, and that is why it has an outcome there
  (`drain_opsLive`, by `pending_loop`); `recv` is not enabled in every state. The messages in
  flight are the variant (`drain_halts`).
* Each hypothesis is needed. Each of the four actions below has a logged prefix with no
  extension to a good run, and satisfies the other three hypotheses.

| action | fails | holds |
| --- | --- | --- |
| `recv2` | `recv2_not_opsLive` | `recv2_committed`, `recv2_halts`, `recv2_safe` |
| `sendGuard` | `sendGuard_not_committed` | `sendGuard_opsLive`, `_halts`, `_safe` |
| `sendSpin` | `sendSpin_not_halts` | `sendSpin_committed`, `sendSpin_opsLive`, `sendSpin_safe` |
| `sendFail` | `sendFail_not_safe` | `sendFail_committed`, `sendFail_opsLive`, `sendFail_halts` |

`sendFail` is a failure of the model. A failure of a driver's harness (`stranded`) is not in the
model, and none of this excludes it.

The driver form: `wacts_driver_commit` is `driver_commit_line` for any network driver whose
operations always return and that simulates the bag, on `pass` and `deliver`; the bag model is
asked for nothing. `totalFifo` is such a driver (`totalFifo_total`, `totalFifo_hsim`). The
front end's half is needed there too: `sendGuard_driver` is a prefix of `sendGuard` under
`totalFifo` with no continuation, while every other hypothesis of `driver_commit` holds.
-/

namespace Composed.Examples.NetEffect

open Composed.Prog

/-- The bag network in the world. -/
abbrev wbag : Handler Net World Unit := Handler.at net bag

/-! ## The workload is committed -/

theorem pass_committed (i : Nat) : (pass i).Committed :=
  Or.inl ⟨trivial, fun _ => Or.inl ⟨trivial, fun _ => Or.inl ⟨trivial, fun _ =>
    Or.inr ⟨trivial, fun r => by rcases r with _ | ⟨⟨⟩⟩ <;> exact Act.noGuard_det⟩⟩⟩⟩

theorem deliver_committed : deliver.Committed :=
  Or.inr ⟨trivial, fun _ => Act.noGuard_det⟩

theorem drain_committed : drain.Committed := by
  refine Or.inr fun _ => ⟨trivial, fun b => ?_⟩
  cases b
  · exact Act.noGuard_det
  · exact ⟨⟨trivial, fun _ => Act.noGuard_det⟩, fun _ => Act.noGuard_det⟩

theorem pass_oneOp (i : Nat) : (pass i).OneOp :=
  Or.inl ⟨trivial, fun _ => Or.inl ⟨trivial, fun _ => Or.inl ⟨trivial, fun _ =>
    Or.inr ⟨trivial, fun r => by rcases r with _ | ⟨⟨⟩⟩ <;> exact trivial⟩⟩⟩⟩

theorem deliver_oneOp : deliver.OneOp := Or.inr ⟨trivial, fun _ => trivial⟩

theorem bag_noLoop : ∀ β (c : Net β), (bag β c).NoLoop := by
  intro β c
  cases c <;> simp [bag, Act.NoLoop, Act.modify, Act.pure, Act.get, Act.set, Act.pick, Act.det]

theorem wacts_halts (l : Lab) (w : World) : (handle wbag (wacts l)).Halts w := by
  refine Act.NoLoop.halts ?_ w
  cases l with
  | pass i =>
    show (handle wbag (inWorld _ (pass i))).NoLoop
    simp only [pass, Prog.lift, handle, Act.NoLoop, Handler.at]
    exact ⟨Act.noLoop_zoom _ _ trivial, fun _ => ⟨Act.noLoop_zoom _ _ trivial, fun _ =>
      ⟨Act.noLoop_zoom _ _ trivial, fun _ => ⟨Act.noLoop_zoom _ _ (bag_noLoop _ _), fun r => by
        rcases r with _ | ⟨⟨⟩⟩ <;> exact Act.noLoop_zoom _ _ trivial⟩⟩⟩⟩
  | deliver =>
    exact ⟨Act.noLoop_zoom _ _ (bag_noLoop _ _), fun _ => Act.noLoop_zoom _ _ trivial⟩

theorem wacts_committed (l : Lab) : (wacts l).Committed := by
  refine committed_lift _ _ ?_
  cases l
  · exact pass_committed _
  · exact deliver_committed

theorem wacts_opsLive (l : Lab) (w : World) : OpsLive wbag (wacts l) w [] := by
  refine opsLive_of_oneOp _ (oneOp_lift _ _ ?_) w
  cases l
  · exact pass_oneOp _
  · exact deliver_oneOp

theorem wacts_safe (l : Lab) {w : World} (hw : Inv w) :
    (handle wbag (wacts l)).wlp (fun _ _ => True) (fun _ _ => False) w := by
  cases l with
  | pass i =>
    exact Act.wlp_mono (fun _ _ _ => trivial) (fun _ _ h => h) (pass_safe bag_refines i w hw)
  | deliver =>
    exact Act.wlp_mono (fun _ _ _ => trivial) (fun _ _ h => h) (deliver_safe bag_refines w hw)

/-- The workload is committed in any world. -/
theorem wacts_committed_at (τ : Type) (l : Lab) : (dacts τ l).Committed := by
  refine committed_lift _ _ ?_
  cases l
  · exact pass_committed _
  · exact deliver_committed

/-- **Every logged prefix of `pass` and `deliver` under the bag network extends to a line**: the
rest `y` of the action runs on from the state `t` the prefix stands in, and the line carries the
workload state it ends in. -/
theorem wacts_extend {l : Lab} {w t : World} {y : Prog Net World Unit Unit}
    {tr : List (Event Net)} (hw : Inv w) (hp : PrefixL wbag (wacts l) w tr t y) :
    ∃ tr' a w', RunL wbag y t tr' (.ok a w') ∧
      WStep wbag wireM wacts view w ⟨l, tr.map wireM.enc ++ tr'.map wireM.enc, some w'.1⟩ w' :=
  committed_wline wireM view (wacts_committed l) (wacts_opsLive l w) (wacts_halts l w)
    (wacts_safe l hw) hp

/-! ## `drain` -/

theorem pending_live (w : World) : ∃ o, (wbag _ Net.pending).Run w o :=
  ⟨.ok (!w.2.isEmpty) w, (Act.run_zoom _ _ _ _).2 ⟨.ok (!w.2.isEmpty) w.2,
    by show (bag _ Net.pending).Run w.2 _; simp [bag, Act.run_get_bind, Act.run_pure], rfl⟩⟩

theorem recv_live {w : World} (hw : w.2 ≠ []) : ∃ o, (wbag _ Net.recv).Run w o := by
  obtain ⟨st, n⟩ := w
  cases n with
  | nil => exact absurd rfl hw
  | cons d rest =>
    refine ⟨.ok d (st, (d :: rest).erase d),
      (Act.run_zoom _ _ _ _).2 ⟨.ok d ((d :: rest).erase d), ?_, rfl⟩⟩
    simp only [bag, Act.run_get_bind]
    refine Act.run_pick_bind.2 ⟨d, List.mem_cons_self .., ?_⟩
    simp [Act.run_bind, Act.run_set, Act.run_pure, Lens.snd]

theorem drain_opsLive (w : World) (tr₀ : List (Event Net)) :
    OpsLive wbag (inWorld (List Nat) drain) w tr₀ := by
  intro tr γ c t hp _
  refine pending_loop (P := fun γ c t => ∃ o, (wbag γ c).Run t o) hp _ () ?_ (Or.inl rfl)
  intro a s tr γ c t hp
  cases hp with
  | bindL hx => cases hx; exact pending_live s
  | bindR hx hf =>
    rename_i s' tr₁ tr₂ b
    have hb : b = !s.2.isEmpty ∧ s' = s := by
      obtain ⟨o', ho', he⟩ := (Act.run_zoom _ _ _ _).1 (run_of_runL hx)
      have ho'' : o' = .ok (!s.2.isEmpty) s.2 := by
        have ho' : (bag _ Net.pending).Run s.2 o' := ho'
        simpa [bag, Act.run_get_bind, Act.run_pure] using ho'
      subst ho''
      simpa [Out.mapState, Lens.snd] using he
    obtain ⟨hb, rfl⟩ := hb
    cases b with
    | false => cases hf
    | true =>
      have hne : s'.2 ≠ [] := by
        intro h
        rw [h] at hb
        cases hb
      cases hf with
      | bindL hd =>
        cases hd with
        | bindL ho => cases ho; exact recv_live hne
        | bindR _ ha => cases ha
      | bindR _ ha => cases ha

theorem drain_halts (w : World) : (handle wbag (inWorld (List Nat) drain)).Halts w := by
  simp only [drain, Prog.lift, handle]
  refine (Act.wp_iff.1 (Act.wpD_loop_var (I := fun _ _ => True)
    (m := fun _ (w : World) => w.2.length) (Q := fun _ _ => True) (E := fun _ _ => True)
    ?_ trivial)).1
  intro _ s _
  refine ⟨Or.inr (Act.NoLoop.halts ?_ s), ?_⟩
  · refine And.intro (Act.noLoop_zoom _ _ (bag_noLoop _ _)) fun b => ?_
    cases b
    · exact Act.noLoop_zoom _ _ trivial
    · exact ⟨⟨Act.noLoop_zoom _ _ (bag_noLoop _ _), fun _ => Act.noLoop_zoom _ _ trivial⟩,
        fun _ => Act.noLoop_zoom _ _ trivial⟩
  · obtain ⟨st, n⟩ := s
    simp only [Act.wlp_bind, Handler.at, Act.wlp_zoom, bag, Act.wlp_get, Act.wlp_pure, Lens.snd]
    cases n with
    | nil => simp [Prog.lift, handle, Act.wlp_zoom, Act.sumPost]
    | cons d rest =>
      simp [deliver, Prog.lift, handle, Handler.at, bag, Act.wlp_zoom, Act.sumPost, Lens.snd,
        Lens.fst, Dom.Mem]
      intro a ha
      rw [List.length_erase_of_mem (List.mem_cons_of_mem d ha)]
      simp

/-- **Every logged prefix of `drain` under the bag network extends to a good run.** The loop
performs operations in every round; `pending_loop` discharges the checker's half round by
round, and the number of messages in flight is the variant. -/
theorem drain_extends {w t : World} {y : Prog Net World Unit Unit} {tr : List (Event Net)}
    (hw : Inv w) (hp : PrefixL wbag (inWorld (List Nat) drain) w tr t y) :
    ∃ tr' a w', RunL wbag y t tr' (.ok a w') ∧
      RunL wbag (inWorld (List Nat) drain) w (tr ++ tr') (.ok a w') :=
  committed_extends (committed_lift _ _ drain_committed) (drain_opsLive w []) (drain_halts w)
    (Act.wlp_mono (fun _ _ _ => trivial) (fun _ _ h => h) (drain_safe bag_refines w hw)) hp

/-! ## Each hypothesis is needed -/

/-- `recv2` passes the front end: it has no code of its own between or after its receives that
could block. -/
theorem recv2_committed : (inWorld (List Nat) recv2).Committed :=
  committed_lift _ _ (Or.inr ⟨trivial, fun _ => ⟨trivial, fun _ => Act.noGuard_det⟩⟩)

/-- After the first receive, with one message in flight... -/
theorem recv2_prefix (tok : St) :
    ∃ y, PrefixL wbag (inWorld (List Nat) recv2) (tok, [1]) [⟨Net.recv, 1⟩] (tok, []) y :=
  ⟨_, .bindL (.op ((Act.run_zoom _ _ _ _).2 ⟨.ok 1 [], first_op_runs, rfl⟩))⟩

/-- ...the second receive is reached and has no outcome: **the checker's half fails**... -/
theorem recv2_not_opsLive (tok : St) : ¬ OpsLive wbag (inWorld (List Nat) recv2) (tok, [1]) [] := by
  intro hl
  have h1 : RunL wbag (.op Net.recv) (tok, [1]) [⟨Net.recv, 1⟩] (.ok 1 (tok, [])) :=
    RunL.op (o := .ok 1 (tok, [])) ((Act.run_zoom _ _ _ _).2 ⟨.ok 1 [], first_op_runs, rfl⟩)
  obtain ⟨o, ho⟩ := hl _ _ Net.recv (tok, []) (.bindR h1 (.bindL .op)) (by simp)
  obtain ⟨o', ho', -⟩ := (Act.run_zoom _ _ _ _).1 ho
  have ho' : (bag _ Net.recv).Run [] o' := ho'
  simp only [bag, Act.run_get_bind] at ho'
  obtain ⟨d, hd, -⟩ := Act.run_pick_bind.1 ho'
  cases hd

/-- ...and the prefix extends to no good run (`no_line`). -/
theorem recv2_no_extension (tok : St) : ¬ ∃ tr' a w',
    RunL wbag (inWorld (List Nat) recv2) (tok, [1]) ([⟨Net.recv, 1⟩] ++ tr') (.ok a w') :=
  fun ⟨_, a, w', hr⟩ => no_line tok ⟨(), _, none⟩ w'
    (wStep_of_lStep wbag wireM (fun _ : Unit => inWorld (List Nat) recv2) view (l := ()) ⟨a, hr⟩)

/-- A send, then a guard of the action's own. -/
def sendGuard : Prog Net St Unit Unit :=
  .bind (.op (.send 1)) fun _ => .act (Act.assume False)

theorem send_runs (tok : St) (n : List Nat) :
    (wbag _ (Net.send 1)).Run (tok, n) (.ok (Except.ok ()) (tok, n ++ [1])) := by
  refine (Act.run_zoom _ _ _ _).2 ⟨.ok (Except.ok ()) (n ++ [1]), ?_, rfl⟩
  simp [bag, Act.run_bind, Act.modify, Act.run_det, Act.run_pure, Lens.snd]

/-- **The front end's half fails**: the guard comes after an operation. -/
theorem sendGuard_not_committed : ¬ (inWorld (List Nat) sendGuard).Committed := by
  rintro (⟨h, -⟩ | ⟨-, h⟩)
  · exact h
  · obtain ⟨o, ho⟩ := h (.ok ()) ((⟨none⟩, []) : World)
    simp [Dom.map, Dom.Mem] at ho

/-- The checker's half holds: there is one operation. -/
theorem sendGuard_opsLive (w : World) : OpsLive wbag (inWorld (List Nat) sendGuard) w [] :=
  opsLive_of_oneOp _
    (oneOp_lift _ _ (show sendGuard.OneOp from Or.inr ⟨trivial, fun _ => trivial⟩)) w

/-- The send is performed... -/
theorem sendGuard_prefix (tok : St) (n : List Nat) :
    ∃ y, PrefixL wbag (inWorld (List Nat) sendGuard) (tok, n) [⟨Net.send 1, Except.ok ()⟩]
      (tok, n ++ [1]) y :=
  ⟨_, .bindL (.op (send_runs tok n))⟩

/-- ...and no run of `sendGuard` ends, well or not: the prefix has no extension, and the run
that reached it has no continuation (`PrefixL.resume`). -/
theorem sendGuard_no_run (w : World) (tr : List (Event Net)) (o : Out World Unit Unit) :
    ¬ RunL wbag (inWorld (List Nat) sendGuard) w tr o := by
  intro hr
  have h := run_of_runL hr
  simp [sendGuard, Prog.lift, handle, Handler.at, Act.run_bind, Act.run_zoom, bag,
    Act.run_assume, Act.modify, Act.run_det, Act.run_pure, Out.mapState] at h

/-- The other two hypotheses hold as well: it halts, and it cannot fail. -/
theorem sendGuard_halts (w : World) : (handle wbag (inWorld (List Nat) sendGuard)).Halts w :=
  Act.NoLoop.halts (x := handle wbag (inWorld (List Nat) sendGuard))
    ⟨Act.noLoop_zoom _ _ (bag_noLoop _ _), fun _ => Act.noLoop_zoom _ _ trivial⟩ w

theorem sendGuard_safe (w : World) :
    (handle wbag (inWorld (List Nat) sendGuard)).wlp (fun _ _ => True) (fun _ _ => False) w :=
  fun o ho => let ⟨tr, hr⟩ := (run_handle _ _ _ _).1 ho; absurd hr (sendGuard_no_run w tr o)

/-- A send, then a loop that never ends. -/
def sendSpin : Prog Net World Unit Unit :=
  .bind (.op (.send 1)) fun _ => .act Act.diverge

/-- It passes the front end (the loop is no guard) and the checker's half (one operation)... -/
theorem sendSpin_committed : sendSpin.Committed :=
  Or.inr ⟨trivial, fun _ _ => Act.noGuard_det⟩

theorem sendSpin_opsLive (w : World) : OpsLive wbag sendSpin w [] :=
  opsLive_of_oneOp _ (show sendSpin.OneOp from Or.inr ⟨trivial, fun _ => trivial⟩) w

theorem sendSpin_prefix (tok : St) (n : List Nat) :
    ∃ y, PrefixL wbag sendSpin (tok, n) [⟨Net.send 1, Except.ok ()⟩] (tok, n ++ [1]) y :=
  ⟨_, .bindL (.op (send_runs tok n))⟩

/-- ...and has no run at all, so its prefix has no extension... -/
theorem sendSpin_no_run (w : World) (tr : List (Event Net)) (o : Out World Unit Unit) :
    ¬ RunL wbag sendSpin w tr o := by
  intro hr
  have h := run_of_runL hr
  simp [sendSpin, handle, Handler.at, Act.run_bind, Act.run_zoom, bag, Act.not_run_diverge,
    Act.modify, Act.run_det, Act.run_pure, Out.mapState] at h

/-- ...because **it does not halt**: the third hypothesis is needed. -/
theorem sendSpin_not_halts (tok : St) (n : List Nat) : ¬ (handle wbag sendSpin).Halts (tok, n) :=
  fun hh =>
    let ⟨_, hp⟩ := sendSpin_prefix tok n
    let ⟨_, o, hr⟩ := committed_completes hp sendSpin_committed (sendSpin_opsLive _) hh
    sendSpin_no_run _ _ o (hp.resume hr)

theorem sendSpin_safe (w : World) :
    (handle wbag sendSpin).wlp (fun _ _ => True) (fun _ _ => False) w :=
  fun o ho => let ⟨tr, hr⟩ := (run_handle _ _ _ _).1 ho; absurd hr (sendSpin_no_run w tr o)

/-- A send, then a failure of the model. -/
def sendFail : Prog Net World Unit Unit :=
  .bind (.op (.send 1)) fun _ => .act (Act.fail ())

/-- It passes the front end (a failure is an outcome, not a guard), the checker's half, and it
halts, so its prefix extends to a finished run (`committed_completes`)... -/
theorem sendFail_committed : sendFail.Committed :=
  Or.inr ⟨trivial, fun _ => Act.noGuard_det⟩

theorem sendFail_opsLive (w : World) : OpsLive wbag sendFail w [] :=
  opsLive_of_oneOp _ (show sendFail.OneOp from Or.inr ⟨trivial, fun _ => trivial⟩) w

theorem sendFail_halts (w : World) : (handle wbag sendFail).Halts w :=
  Act.NoLoop.halts (x := handle wbag sendFail)
    ⟨Act.noLoop_zoom _ _ (bag_noLoop _ _), fun _ => trivial⟩ w

theorem sendFail_prefix (tok : St) (n : List Nat) :
    ∃ y, PrefixL wbag sendFail (tok, n) [⟨Net.send 1, Except.ok ()⟩] (tok, n ++ [1]) y :=
  ⟨_, .bindL (.op (send_runs tok n))⟩

/-- ...but to no good one... -/
theorem sendFail_no_line (w : World) (tr : List (Event Net)) (a : Unit) (w' : World) :
    ¬ RunL wbag sendFail w tr (.ok a w') := by
  intro hr
  have h := run_of_runL hr
  simp [sendFail, handle, Handler.at, Act.run_bind, Act.run_zoom, bag, Act.run_fail,
    Act.modify, Act.run_det, Act.run_pure, Out.mapState] at h

/-- ...because **it can fail**: the fourth hypothesis is needed. -/
theorem sendFail_not_safe (tok : St) (n : List Nat) :
    ¬ (handle wbag sendFail).wlp (fun _ _ => True) (fun _ _ => False) (tok, n) :=
  fun hs =>
    let ⟨_, hp⟩ := sendFail_prefix tok n
    let ⟨_, a, w', _, hr⟩ := committed_extends sendFail_committed (sendFail_opsLive _)
      (sendFail_halts _) hs hp
    sendFail_no_line _ _ a w' hr

/-- `recv2` halts and cannot fail, so the checker's half is all it lacks. -/
theorem recv2_halts (w : World) : (handle wbag (inWorld (List Nat) recv2)).Halts w :=
  Act.NoLoop.halts (x := handle wbag (inWorld (List Nat) recv2))
    ⟨Act.noLoop_zoom _ _ (bag_noLoop _ _), fun _ =>
    ⟨Act.noLoop_zoom _ _ (bag_noLoop _ _), fun _ => Act.noLoop_zoom _ _ trivial⟩⟩ w

theorem recv2_safe (w : World) :
    (handle wbag (inWorld (List Nat) recv2)).wlp (fun _ _ => True) (fun _ _ => False) w := by
  simp [recv2, Prog.lift, handle, Handler.at, bag, Act.wlp_zoom]

/-! ## The driver form, and why it needs the front end's half -/

/-- A FIFO driver whose `recv` fails when nothing is in flight (the harness times out): every
operation returns. -/
def totalFifo : Handler Net (List Nat) Unit
  | _, .send d => fifo _ (.send d)
  | _, .recv => Act.bind Act.get fun n =>
      match n with
      | [] => Act.fail ()
      | d :: rest => Act.bind (Act.set rest) fun _ => Act.pure d
  | _, .pending => fifo _ .pending

theorem totalFifo_total : Total totalFifo := by
  intro β c n
  cases c with
  | send d =>
    exact ⟨.ok (.ok ()) (n ++ [d]),
      by simp [totalFifo, fifo, Act.run_bind, Act.modify, Act.run_det, Act.run_pure]⟩
  | recv =>
    cases n with
    | nil => exact ⟨.err () [], by simp [totalFifo, Act.run_get_bind, Act.run_fail]⟩
    | cons d rest =>
      refine ⟨.ok d rest, ?_⟩
      simp only [totalFifo, Act.run_get_bind]
      simp [Act.run_bind, Act.run_set, Act.run_pure]
  | pending =>
    exact ⟨.ok (!n.isEmpty) n, by simp [totalFifo, fifo, Act.run_get_bind, Act.run_pure]⟩

/-- Its good outcomes are the FIFO network's, so it simulates the bag. -/
theorem totalFifo_hsim : HSim Eq totalFifo bag := by
  intro β c n _ b n' hR ho
  subst hR
  refine ⟨n', ?_, rfl⟩
  cases c with
  | send d => exact fifo_within_bag _ _ _ _ ho
  | pending => exact fifo_within_bag _ _ _ _ ho
  | recv =>
    refine fifo_within_bag _ Net.recv _ _ ?_
    simp only [totalFifo, Act.run_get_bind] at ho
    simp only [fifo, Act.run_get_bind]
    cases n with
    | nil => simp [Act.run_fail] at ho
    | cons d rest => exact ho

/-- **Commit for a network driver.** A driver whose operations always return and that simulates
the bag network, running `pass` or `deliver`: the run that performed a prefix goes on to a
finished run, and if that run is good, the prefix as written, completed by the rest, is a line
of the bag model with the driver's token. The bag model is asked for nothing: no `OpsLive`, no
invariant. -/
theorem wacts_driver_commit {τ : Type} {R : τ → List Nat → Prop} {h : Handler Net τ Unit}
    (hh : HSim R h bag) (ht : Total h) {l : Lab} {w t : St × τ} {v : World}
    (hR : Prog.World R w v)
    (hhalt : (handle (Handler.at (Lens.snd St τ) h) (dacts τ l)).Halts w)
    {y : Prog Net (St × τ) Unit Unit} {tr : List (Event Net)}
    (hp : PrefixL (Handler.at (Lens.snd St τ) h) (dacts τ l) w tr t y) :
    ∃ tr' o, RunL (Handler.at (Lens.snd St τ) h) y t tr' o ∧ (o.IsOk → ∃ v',
      WStep wbag wireM wacts view v
        ⟨l, tr.map wireM.enc ++ tr'.map wireM.enc, some o.state.1⟩ v' ∧
      Prog.World R o.state v') :=
  driver_commit_line (hsim_world hh) (total_at _ ht) wireM (fun l => psim_world R (acts l))
    (fun _ _ hR => hR.1) (wacts_committed_at τ l) hR hhalt hp

/-- The total FIFO driver in the world. -/
abbrev wtotal : Handler Net World Unit := Handler.at net totalFifo

theorem send_runs_total (tok : St) (n : List Nat) :
    (wtotal _ (Net.send 1)).Run (tok, n) (.ok (Except.ok ()) (tok, n ++ [1])) :=
  send_runs tok n

theorem totalFifo_noLoop : ∀ β (c : Net β), (totalFifo β c).NoLoop := by
  intro β c
  cases c with
  | send d => exact bag_noLoop _ (.send d)
  | pending => exact bag_noLoop _ .pending
  | recv =>
    refine ⟨trivial, fun n => ?_⟩
    cases n <;> simp [Act.NoLoop, Act.fail, Act.set, Act.pure, Act.det]

/-- `sendGuard` under the total driver: every hypothesis of `driver_commit` but `Committed`
holds. The driver is total (`totalFifo_total`) and simulates the bag (`totalFifo_hsim`), the
action is the model's own (`psim_world`), and it halts. -/
theorem sendGuard_driver_halts (w : World) :
    (handle wtotal (inWorld (List Nat) sendGuard)).Halts w :=
  Act.NoLoop.halts (x := handle wtotal (inWorld (List Nat) sendGuard))
    ⟨Act.noLoop_zoom _ _ (totalFifo_noLoop _ _), fun _ => Act.noLoop_zoom _ _ trivial⟩ w

theorem sendGuard_driver_no_run (w : World) (tr : List (Event Net)) (o : Out World Unit Unit) :
    ¬ RunL wtotal (inWorld (List Nat) sendGuard) w tr o := by
  intro hr
  have h := run_of_runL hr
  simp [sendGuard, Prog.lift, handle, Handler.at, Act.run_bind, Act.run_zoom, totalFifo, fifo,
    Act.run_assume, Act.modify, Act.run_det, Act.run_pure, Out.mapState] at h

/-- **Without the front end's half the driver form fails**: the total driver performs the send
of `sendGuard`, and the run that performed it has no continuation, good or failing. The
operation is left with no line and no failure to report: a silent block. -/
theorem sendGuard_driver (tok : St) (n : List Nat) :
    ∃ y, PrefixL wtotal (inWorld (List Nat) sendGuard) (tok, n) [⟨Net.send 1, Except.ok ()⟩]
        (tok, n ++ [1]) y ∧
      ∀ tr' o, ¬ RunL wtotal y (tok, n ++ [1]) tr' o := by
  have hp : PrefixL wtotal (inWorld (List Nat) sendGuard) (tok, n) [⟨Net.send 1, Except.ok ()⟩]
      (tok, n ++ [1]) _ := .bindL (.op (send_runs_total tok n))
  exact ⟨_, hp, fun tr' o hr => sendGuard_driver_no_run _ _ o (hp.resume hr)⟩

end Composed.Examples.NetEffect
