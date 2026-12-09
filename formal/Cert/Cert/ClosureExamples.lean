/-
Examples for the machine-closure test, checked by `decide`. Each verdict of the test is a
statement about fair paths by `LGraph.mcB_iff`.
-/
import Cert.Closure

namespace LeslieSim

/-- The fair examples of NodeCert.lean are not vacuous. -/
theorem tp3Live_nonvacuous : tp3Live.nonvacuous tp3LCert [false, true] = true := by decide
theorem sfLive_nonvacuous : sfLive.nonvacuous sfLCert [false, true] = true := by decide

/-- A graph with no pair and no helper label: the examples below set `en`, `hb`, `hs`. -/
def mcBase (κ : Type) (size : Nat) (deg : Nat → Nat) (tgt : Nat → Nat → Nat) :
    LGraph κ where
  size := size
  deg := deg
  tgt := tgt
  q := fun _ => false
  flag := fun _ _ => false
  en := fun _ _ => false
  hb := fun _ _ _ => false
  hs := fun _ _ => false

/-- One node, no edge, and a helper that is enabled there and never taken: an action outside
    `next`, or one whose subscript never changes. -/
def mcPhantom : LGraph Unit :=
  { mcBase Unit 1 (fun _ => 0) (fun _ _ => 0) with en := fun _ _ => true }

theorem mcPhantom_rejected : mcPhantom.mcB (fun _ => false) [()] = false := by decide

/-- No path of `mcPhantom` is fair. -/
theorem mcPhantom_not_closed : ¬ mcPhantom.MachineClosed (fun _ => false) := fun h => by
  have := (LGraph.mcB_iff (G := mcPhantom) (fun _ _ _ hj => absurd hj (Nat.not_lt_zero _))
    (ks := [()]) (fun _ => by simp)).mpr h
  rw [mcPhantom_rejected] at this; cases this

/-- Two nodes joined both ways. -/
def mcPair (κ : Type) : LGraph κ := mcBase κ 2 (fun _ => 1) (fun n _ => 1 - n)

theorem mcPair_closed {κ : Type} {G : LGraph κ} (hs : G.size = 2)
    (ht : G.tgt = fun n _ => 1 - n) : G.Closed := fun n _ j _ => by
  rw [hs, ht]; show 1 - n < 2; omega

/-- Two strongly fair helpers that exclude each other: `false` is enabled at node `0`, `true`
    at node `1`, and no step is a step of either. Each helper alone has a fair path (stay at
    the other node, as in `mcGap`); together they have none. -/
def mcConflict : LGraph Bool :=
  { mcPair Bool with en := fun k n => if k then n == 1 else n == 0 }

theorem mcConflict_rejected : mcConflict.mcB (fun _ => true) [false, true] = false := by decide

theorem mcConflict_not_closed : ¬ mcConflict.MachineClosed (fun _ => true) := fun h => by
  have := (LGraph.mcB_iff (G := mcConflict) (mcPair_closed rfl rfl) (ks := [false, true])
    (fun k => by cases k <;> simp)).mpr h
  rw [mcConflict_rejected] at this; cases this

/-- **A strongly fair helper that a fair path avoids.** The helper is strongly fair, enabled
    at node `0` only, and never taken. Stuttering at node `1` forever is fair, although node
    `0` stays reachable from node `1`: the fair core is `{1}`, found in the second round. A
    test that asks each node to reach a step of the helper or a region closed under steps
    where it is never enabled rejects this graph. -/
def mcGap : LGraph Unit := { mcPair Unit with en := fun _ n => n == 0 }

theorem mcGap_accepted : mcGap.mcB (fun _ => true) [()] = true := by decide

theorem mcGap_closed : mcGap.MachineClosed (fun _ => true) :=
  LGraph.mcB_sound (mcPair_closed rfl rfl) (fun _ => by simp) mcGap_accepted

/-- The same graph with the helper weakly fair is machine closed too, and with the helper
    enabled at both nodes it is not. -/
theorem mcGap_weak : mcGap.mcB (fun _ => false) [()] = true := by decide
theorem mcGap_always :
    ({ mcGap with en := fun _ _ => true } : LGraph Unit).mcB (fun _ => true) [()] = false := by
  decide

/-- A step of a helper need not start where the helper is enabled: enabled at node `0`,
    taken by the edge from node `1`. -/
def mcLate : LGraph Unit :=
  { mcPair Unit with en := fun _ n => n == 0, hb := fun _ n _ => n == 1 }

theorem mcLate_accepted : mcLate.mcB (fun _ => true) [()] = true := by decide

/-! ### The reachability test (`LGraph.reachB`, Marks.lean) -/

/-- A cycle through three nodes in the order of their numbers: one pass reaches them all. -/
theorem reachB_cycle :
    (mcBase Unit 3 (fun _ => 1) (fun n _ => (n + 1) % 3)).reachB [0] = true := by decide

/-- Node 1 has no edge to it: the test fails. -/
theorem reachB_unreachable :
    (mcBase Unit 2 (fun _ => 1) (fun _ _ => 0)).reachB [0] = false := by decide

/-- With the edges `0 → 2 → 1 → 3` the first pass does not mark node 3 (node 1 is marked
    after its turn), and the second does. -/
theorem reachB_two_passes :
    (mcBase Unit 4 (fun _ => 1) (fun n _ => [2, 3, 1, 3].getD n 0)).reachB [0] = true := by
  decide

/-- The edges `0 → 4 → 3 → 2 → 1`: after the first pass, each pass in ascending order
    marks one new node, so the test needs three passes that mark and a fourth that marks none. -/
def mcDescend : LGraph Unit :=
  mcBase Unit 5 (fun _ => 1) (fun n _ => [4, 0, 1, 2, 3].getD n 0)

theorem mcDescend_closed : mcDescend.Closed := by
  intro n hn j _
  have : n < 5 := hn
  show [4, 0, 1, 2, 3].getD n 0 < 5
  match n, this with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide

theorem reachB_descend : mcDescend.reachB [0] = true := by decide

/-- Fewer passes than nodes do not suffice in general: after two passes of `mcDescend`,
    node 1 is unmarked. The test runs `size + 1` passes, which always suffice
    (`LGraph.reachB_complete`). -/
theorem fwdN_descend_short :
    ((mcDescend.fwdN 2 (mcDescend.marks fun n => [0].contains n)).getD 1 false) = false := by
  decide

/-- The verdicts above, as statements about reachability (`LGraph.reachB_iff`): every node of
    `mcDescend` is reachable from node 0, and a node of the graph of `reachB_unreachable` is
    not. The second uses completeness of the test. -/
theorem mcDescend_reach : ∀ n, n < mcDescend.size → mcDescend.Reach (fun m => m ∈ [0]) n :=
  (LGraph.reachB_iff mcDescend_closed).mp reachB_descend

theorem unreachable_not_reach :
    ¬ ∀ n, n < 2 → (mcBase Unit 2 (fun _ => 1) (fun _ _ => 0)).Reach (fun m => m ∈ [0]) n :=
  fun h => by
    have := (LGraph.reachB_iff (G := mcBase Unit 2 (fun _ => 1) (fun _ _ => 0))
      (fun _ _ _ _ => show 0 < 2 by omega)).mpr h
    rw [reachB_unreachable] at this; cases this

/-- The test is not complete on a graph that is not closed: node 1 is reachable from node 0
    only through node 7, which is outside the graph and is not marked. -/
def mcOpen : LGraph Unit := mcBase Unit 2 (fun _ => 1) (fun n _ => if n == 0 then 7 else 1)

theorem mcOpen_rejected : mcOpen.reachB [0] = false := by decide

theorem mcOpen_reach : ∀ n, n < mcOpen.size → mcOpen.Reach (fun m => m ∈ [0]) n := by
  intro n hn
  have h0 : mcOpen.Reach (fun m => m ∈ [0]) 0 := .init (by simp) (by decide)
  have h7 : mcOpen.Reach (fun m => m ∈ [0]) 7 := .step (j := 0) h0 (by decide)
  have h1 : mcOpen.Reach (fun m => m ∈ [0]) 1 := .step (j := 0) h7 (by decide)
  have : n < 2 := hn
  match n, this with
  | 0, _ => exact h0
  | 1, _ => exact h1

end LeslieSim
