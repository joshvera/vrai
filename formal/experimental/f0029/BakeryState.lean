import CohortWitness
import AllResults
import SourceBool

/- A local view is oriented toward one of the two processes. In
particular, E2 can still have *itself* unchecked, and W2 can have
nothing unchecked. Neither possibility is excluded at initialization. -/
namespace F0029.Cohort.Bakery
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

inductive Pc where
  | ncs | e1 | e2 | e3 | e4 | w1 | w2 | cs | exit
  deriving DecidableEq, Repr

def tag : Pc → Val
  | .ncs => .inl (.bool false)
  | .e1 => .inr (.inl (.bool false))
  | .e2 => .inr (.inr (.inl (.bool false)))
  | .e3 => .inr (.inr (.inr (.inl (.bool false))))
  | .e4 => .inr (.inr (.inr (.inr (.inl (.bool false)))))
  | .w1 => .inr (.inr (.inr (.inr (.inr (.inl (.bool false))))))
  | .w2 => .inr (.inr (.inr (.inr (.inr (.inr (.inl (.bool false)))))))
  | .cs => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.bool false))))))))
  | .exit => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.bool false))))))))

structure Cell where
  num : Int
  flag : Bool
  own : Bool
  pending : Bool
  high : Int
  other : Bool
  pc : Pc
  deriving Repr

def proc (i : Bool) : Val := if i then .int 2 else .int 1
def todo (i : Bool) (a : Cell) : Val :=
  .set (match a.own, a.pending with
    | false,false => []
    | true,false => [proc i]
    | false,true => [proc (!i)]
    | true,true => [.int 1,.int 2])
def target (i : Bool) (a : Cell) : Val := if a.other then proc (!i) else proc i

def raw (n f u h q pc : Val) :=
  Val.pair n (.pair f (.pair u (.pair h (.pair q pc))))

def state (a b : Cell) :=
  let m := Draws.pairMap
  raw (m (.int a.num) (.int b.num)) (m (.bool a.flag) (.bool b.flag))
    (m (todo false a) (todo true b)) (m (.int a.high) (.int b.high))
    (m (target false a) (target true b)) (m (tag a.pc) (tag b.pc))

def enc (i : Bool) (a b : Cell) := if i then state b a else state a b
theorem swap (i : Bool) (a b : Cell) : enc (!i) b a = enc i a b := by cases i <;> rfl

def B (x : Bool) := EvalRes.ok (.bool x)
def atPc (a : Cell) (p : Pc) := B (decide (tag a.pc = tag p))
def numZero (a : Cell) := B (decide (Val.int a.num = Val.int 0))
def ahead (i : Bool) (a b : Cell) := decide (a.num < b.num) || (decide (a.num = b.num) && !i)
def aheadR (i : Bool) (a b : Cell) :=
  orR (B (decide (a.num < b.num))) (andR (B (decide (Val.int a.num = .int b.num))) (B (!i)))

theorem andB (p q) : andR (B p) (B q) = B (p && q) := by cases p <;> rfl
theorem orB (p q) : orR (B p) (B q) = B (p || q) := by cases p <;> rfl
theorem impB (p q) : impR (B p) (B q) = B (!p || q) := by cases p <;> rfl
theorem negB (p) : notR (B p) = B (!p) := by rfl
theorem int_eq (x y) : decide (Val.int x = .int y) = decide (x = y) := by simp
theorem ahead_eq (i : Bool) (a b : Cell) : aheadR i a b = B (ahead i a b) := by
  rw [aheadR,int_eq,andB,orB]; rfl

def bounds (a : Cell) := 0 ≤ a.num ∧ a.num ≤ 2 ∧ 0 ≤ a.high ∧ a.high ≤ 2

-- A turn only changes the active cell. These two tests capture the
-- dependencies of the stationary process on the active one.
def waitsFor (i : Bool) (a b : Cell) : Bool := match b.pc with
  | .ncs | .e1 | .exit => true
  | .e2 => b.pending || !decide (b.high < a.num)
  | .e3 => !decide (b.high < a.num)
  | .e4 => ahead i a b
  | .w1 | .w2 => ahead i a b && b.pending
  | .cs => false

def before (i : Bool) (a b : Cell) := decide (0 < a.num) && waitsFor i a b
def scanned (a b : Cell) :=
  !((decide (b.pc = Pc.e2) && !b.pending) || decide (b.pc = Pc.e3)) ||
    !decide (b.high < a.num)

def localInv (i : Bool) (a b : Cell) : Bool := match a.pc with
  | .ncs | .e1 | .exit => true
  | .e2 | .e3 => a.flag
  | .e4 => !decide (a.num = 0)
  | .w1 => !decide (a.num = 0) && !a.own && (a.pending || before i a b)
  | .w2 => !decide (a.num = 0) && a.other && !a.own &&
      (a.pending || before i a b) && scanned a b
  | .cs => !decide (a.num = 0) && before i a b

structure Inv (i : Bool) (a b : Cell) : Prop where
  active : bounds a
  stationary : bounds b
  here : localInv i a b = true
  there : localInv (!i) b a = true

theorem Inv.swap {i a b} (h : Inv i a b) : Inv (!i) b a := by
  exact ⟨h.stationary,h.active,h.there,by simpa using h.here⟩

def Valid (v : Val) := ∃ a b, Inv false a b ∧ v = state a b
theorem valid {i a b} (h : Inv i a b) : Valid (enc i a b) := by
  cases i
  · exact ⟨a,b,h,rfl⟩
  · exact ⟨b,a,h.swap,rfl⟩

end F0029.Cohort.Bakery
