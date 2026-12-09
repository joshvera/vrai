import Composed.Examples.NetAttemptOps
import Composed.EffectAttemptMarked

/-!
# Example: what the closure before every entry accepts, and the marked log

`flaky_retry_ops_swap` (`NetAttemptOps.lean`) says the validator with `churnH.closerK q (3 * k)`
does not reject a log of the flaky driver with at most `k` failed attempts in a row. The
closure runs before every entry, because a failed attempt leaves nothing in the log. So the
model that validator checks against is the bag with up to `3 * k` messages appearing or taken
at every gap, and it accepts logs with no failed attempt that the bag rejects:

* `phantom_accepted_churn`: a `deliver` of the message 1 from an empty network, for `k = 1`;
  the bag with no hidden step rejects it (`phantom_rejected_plain`);
* `dup_accepted_churn`: one message delivered twice.

"Does not reject the driver's logs" is bought with "rejects fewer wrong logs", at every entry.

With the marked log (`EffectAttemptMarked.lean`) the closure runs at the marks only:

* `flaky_marked_any`, `flaky_marked_swap`: the validator of the marked log with
  `churnH.closerK q L`, the bound for one failed attempt, answers on the marked log of every
  execution of the flaky driver under the harness that goes on after every failure, and does
  not reject it. No bound on the failed attempts in a row.
* `phantom_rejected_marked`, `dup_rejected_marked`: the two logs above, which have no mark,
  are rejected.
* `swap_log_accepted_marked`: the marked log of `swap_execution`, a failed `swap` and then a
  `deliver` of the message it sent, is accepted.
* `phantom_accepted_marked`: a mark and then the phantom delivery is accepted. The mark says
  where an attempt failed, not what it did: at a mark the bag is still checked with every three
  steps of `churnH`, and no failed `swap` from an empty network sends a message.
-/

namespace Composed.Examples.NetEffect

open Composed.Prog

/-! ## The closure before every entry accepts wrong logs with no failure -/

/-- A `deliver` of the message 1 from an empty network: the bag rejects it. -/
theorem phantom_rejected_plain :
    acheck Closer.id 0 (Handler.at net bag) wireM netN (fun l => inWorld (List Nat) (swActs l))
      view [(⟨none⟩, [])] [.line ⟨false, [.got 1], none⟩] = some (.states []) := by
  decide +kernel

/-- **The validator of `flaky_retry_ops_swap` for `k = 1` accepts it**, in a log with no failed
attempt: the closure lets the message appear. -/
theorem phantom_accepted_churn :
    (acheck (churnH.closerK 0 3) 0 (Handler.at net bag) wireM netN
      (fun l => inWorld (List Nat) (swActs l)) view [(⟨none⟩, [])]
      [.line ⟨false, [.got 1], none⟩]).map AEnd.isRejected = some false := by
  decide +kernel

/-- **And one message delivered twice**, already with one step of `churnH` before each entry
(with the three steps of `k = 1` the kernel check needs about 10 GB, so the cheaper closure is
shown; `closerK` with more steps only adds states). -/
theorem dup_accepted_churn :
    (acheck (churnH.closerK 0 1) 0 (Handler.at net bag) wireM netN
      (fun l => inWorld (List Nat) (swActs l)) view [(⟨none⟩, [1])]
      [.line ⟨false, [.got 1], none⟩, .line ⟨false, [.got 1], none⟩]).map AEnd.isRejected =
        some false := by
  decide +kernel

/-- The bag rejects it. -/
theorem dup_rejected_plain :
    acheck Closer.id 0 (Handler.at net bag) wireM netN (fun l => inWorld (List Nat) (swActs l))
      view [(⟨none⟩, [1])] [.line ⟨false, [.got 1], none⟩, .line ⟨false, [.got 1], none⟩] =
        some (.states []) := by
  decide +kernel

/-! ## The marked log -/

/-- **The validator of the marked log answers on the marked log of every execution of the flaky
driver under a harness that goes on after every failure, and does not reject it, for any
actions** that send to node 0 or 1 only and perform at most `L` operations, over a searchable
model: a closure of at most `L` steps of `churnH` at each mark. The hypotheses are those of
`flaky_retry_ops_any` without the bound on the failed attempts in a row. -/
theorem flaky_marked_any {Lab' : Type} {acts' : Lab' → Prog Net St Unit Unit} {L : Nat}
    (hP : ∀ l, OpsSat (sendsIn (· < 2)) (acts' l)) (hL : ∀ l, OpsLe (acts' l) L)
    (hS : Searchable (Handler.at net bag) fun l => inWorld (List Nat) (acts' l))
    {w : World} {atts : List (Attempt Lab' Wire St NetOp)} {o₁ : AState World}
    (hs : Steps (AttStep (retryOps _) (Handler.at net flakyFifo) wireM netN
      (fun l => inWorld (List Nat) (acts' l)) view) (.live w) atts o₁) (n q : Nat) :
    ∃ res, mcheck (churnH.closerK q L) (Search.fuel n (Handler.at net bag) wireM netN
        (fun l => inWorld (List Nat) (acts' l)) view) [w] (mlogOf atts) = some res ∧
      ∃ o₂, res.Has o₂ ∧ aGap (Prog.World Eq) o₁ o₂ :=
  mcheck_world_ops_answered (a := 1) (b := 0) (m := L) flakyFifo_hsim wireM netN id hP hL
    flaky_ok_churn flaky_err_churn (by omega) (by omega) hS (Hd := churnH)
    (fun _ _ h => h) (fun _ _ => rfl) ⟨rfl, rfl⟩ hs n q

/-- **The instance for `swap`**: three hidden steps at each mark, for every execution. -/
theorem flaky_marked_swap {w : World} {atts : List (Attempt Bool Wire St NetOp)}
    {o₁ : AState World} (hs : Steps swAttempt (.live w) atts o₁) (n q : Nat) :
    ∃ res, mcheck (churnH.closerK q 3) (Search.fuel n (Handler.at net bag) wireM netN
        (fun l => inWorld (List Nat) (swActs l)) view) [w] (mlogOf atts) = some res ∧
      ∃ o₂, res.Has o₂ ∧ aGap (Prog.World Eq) o₁ o₂ :=
  flaky_marked_any (fun l => (swActs_ops l).1) (fun l => (swActs_ops l).2) sw_searchable hs n q

/-- The validator of the marked log for `swap` and `deliver`, with fuel 0. -/
abbrev swMcheck : List World → List (MLine Bool Wire St NetOp) → Option (AEnd World) :=
  mcheck (churnH.closerK 0 3) (Search.fuel 0 (Handler.at net bag) wireM netN
    (fun l => inWorld (List Nat) (swActs l)) view)

/-- **The phantom delivery, with no mark, is rejected.** -/
theorem phantom_rejected_marked :
    swMcheck [(⟨none⟩, [])] [.entry (.line ⟨false, [.got 1], none⟩)] = some (.states []) := by
  decide +kernel

/-- **So is the message delivered twice.** -/
theorem dup_rejected_marked :
    swMcheck [(⟨none⟩, [1])]
      [.entry (.line ⟨false, [.got 1], none⟩), .entry (.line ⟨false, [.got 1], none⟩)] =
        some (.states []) := by
  decide +kernel

/-- **The marked log of the honest retrying driver is accepted**: `swap_execution`, a failed
`swap` and then a `deliver` of the message it sent. The instance of `flaky_marked_swap`,
computed. -/
theorem swap_log_accepted_marked :
    (swMcheck [(⟨none⟩, [0])]
      (mlogOf [.failed true, .line ⟨false, [.got 1], none⟩])).map AEnd.isRejected =
        some false := by
  decide +kernel

/-- Without its mark that log is rejected: the mark is what lets the message appear. -/
theorem swap_log_rejected_unmarked :
    swMcheck [(⟨none⟩, [0])] [.entry (.line ⟨false, [.got 1], none⟩)] = some (.states []) := by
  decide +kernel

/-- **What the mark does not do.** A mark and then the phantom delivery is accepted, though no
failed `swap` or `deliver` from an empty network leaves a message in flight: at a mark the bag
is checked with every three steps of `churnH`, not with what a failed attempt can do. -/
theorem phantom_accepted_marked :
    (swMcheck [(⟨none⟩, [])]
      [.failed, .entry (.line ⟨false, [.got 1], none⟩)]).map AEnd.isRejected = some false := by
  decide +kernel

end Composed.Examples.NetEffect
