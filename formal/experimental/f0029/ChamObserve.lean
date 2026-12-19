import ChamState

namespace F0029.Cohort.Cham
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

def B (b : Bool) := EvalRes.ok (.bool b)
def I (n : Int) := EvalRes.ok (.int n)

def inRange (z : Int) := B (decide (Val.int z ∈ [.int 0,.int 1,.int 2,.int 3,.int 4]))
def bounds (r : Rows) :=
  every (fun i => inRange (r (if i = .int 1 then .a else if i = .int 2 then .b else
    if i = .int 3 then .c else .d)).met) [.int 1,.int 2,.int 3,.int 4]

def plus (x : Int) (y : EvalRes) := intR (fun a b => Raw.literal (a+b)) (I x) y
def counted (r : Rows) :=
  plus (r .a).met (plus (r .b).met (plus (r .c).met (plus (r .d).met (I 0))))
def checkSum (w : World) :=
  impR (B (decide (Val.int w.total = .int 4))) (eqR (counted w.rows) (I 8))

theorem checks (r : Rows) (p : Option Who) (n : Int) :
    game.source.observations (enc ⟨r,p,n⟩) = [andR (bounds r) (B true), checkSum ⟨r,p,n⟩] := by
  cases p with
  | none => kernel_rfl
  | some j => cases j <;> kernel_rfl

theorem in_range {n : Int} (h : 0 ≤ n ∧ n ≤ 4) : inRange n = B true := by
  have ok : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases ok with rfl|rfl|rfl|rfl|rfl <;> decide

theorem checked {z : Int} (lo : 0 ≤ z) (hi : z ≤ 16) : Raw.literal z = I z :=
  ite_eq_left (by constructor <;> omega)

theorem plus_eq {x y : Int} (lo : 0 ≤ x+y) (hi : x+y ≤ 16) : plus x (I y) = I (x+y) :=
  checked lo hi

theorem counted_eq {w : World} (h : Inv w) : counted w.rows = I (sum w.rows) := by
  have a := h.bound .a
  have b := h.bound .b
  have c := h.bound .c
  have d := h.bound .d
  have top := h.quota
  unfold counted sum
  repeat rw [plus_eq (by omega) (by omega)]

theorem observed {w : World} (h : Inv w) :
    game.source.observations (enc w) = [B true,B true] := by
  have ok (i : Who) : inRange (w.rows i).met = B true :=
    in_range ⟨(h.bound i).1,Int.le_trans (h.bound i).2 h.quota.2⟩
  have ranges : bounds w.rows = B true := by
    simp only [bounds, every, ok, B]
  have pred : checkSum w = B true := by
    rw [checkSum,counted_eq h,h.balance]
    by_cases eq : w.total = 4
    · rw [eq]; rfl
    · simp [eq,B,impR]
  exact (checks w.rows w.waiting w.total).trans (by rw [ranges,show checkSum _ = _ from pred];rfl)

#print axioms checks
#print axioms observed
end F0029.Cohort.Cham
