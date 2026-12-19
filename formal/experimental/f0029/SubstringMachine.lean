import SubstringInit

namespace F0029.Cohort.Substring.Booth
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

inductive Label where
  | l3 | l5 | l6 | l7 | l8 | l9 | l10 | l11 | l12 | l13 | l14 | lvr | done
  deriving DecidableEq, Repr

def pc : Label → Val
  | .l3 => Nat.repeat Val.inr 0 (.inl (.bool false))
  | .l5 => Nat.repeat Val.inr 1 (.inl (.bool false))
  | .l6 => Nat.repeat Val.inr 2 (.inl (.bool false))
  | .l7 => Nat.repeat Val.inr 3 (.inl (.bool false))
  | .l8 => Nat.repeat Val.inr 4 (.inl (.bool false))
  | .l9 => Nat.repeat Val.inr 5 (.inl (.bool false))
  | .l10 => Nat.repeat Val.inr 6 (.inl (.bool false))
  | .l11 => Nat.repeat Val.inr 7 (.inl (.bool false))
  | .l12 => Nat.repeat Val.inr 8 (.inl (.bool false))
  | .l13 => Nat.repeat Val.inr 9 (.inl (.bool false))
  | .l14 => Nat.repeat Val.inr 10 (.inl (.bool false))
  | .lvr => Nat.repeat Val.inr 11 (.inl (.bool false))
  | .done => Nat.repeat Val.inr 12 (.bool false)

/-- Store i and f[x] offset by one, so zero denotes NIL. -/
structure Reg where
  label : Label
  i : Nat
  j : Nat
  k : Nat
  f : Nat → Nat

def beginAt : Reg := ⟨.l3,0,1,0,fun _ => 0⟩
def dec (x : Nat) : Int := (x : Int) - 1
abbrev Rows := List (Val × Val)
def state (w : List Val) (n : Nat) (m : Rows) (s : Reg) : Val :=
  .pair (.seq w) (.pair (.int n) (.pair (.map m)
    (.pair (.int (dec s.i)) (.pair (.int s.j) (.pair (.int s.k) (pc s.label))))))

def write (f : Nat → Nat) (x v : Nat) := fun y => if y = x then v else f y

def digit (w : List Val) (x : Nat) : Int :=
  match w[x]? with
  | some (.int z) => z
  | _ => -1

def step (w : List Val) (n : Nat) (s : Reg) : Reg :=
  let a := digit w (s.j % n)
  let b := digit w ((s.k + s.i) % n)
  match s.label with
  | .l3 => { s with label := if s.j < 2*n then .l5 else .done }
  | .l5 => { s with i := s.f (s.j - s.k - 1), label := .l6 }
  | .l6 => { s with label := if a ≠ b ∧ s.i ≠ 0 then .l7 else .l10 }
  | .l7 => { s with label := if a < b then .l8 else .l9 }
  | .l8 => { s with k := s.j - s.i, label := .l9 }
  | .l9 => { s with i := s.f (s.i - 1), label := .l6 }
  | .l10 => { s with label := if a ≠ b ∧ s.i = 0 then .l11 else .l14 }
  | .l11 => { s with label := if a < b then .l12 else .l13 }
  | .l12 => { s with k := s.j, label := .l13 }
  | .l13 => { s with f := write s.f (s.j - s.k) 0, label := .lvr }
  | .l14 => { s with f := write s.f (s.j - s.k) (s.i+1), label := .lvr }
  | .lvr => { s with j := s.j+1, label := .l3 }
  | .done => s

def allowed (n : Nat) (s : Reg) : Prop :=
  s.i ≤ 2*n+1 ∧ (s.j ≤ 2*n ∨ s.j = 1) ∧ (s.k < n ∨ s.k = 0) ∧
  match s.label with
  | .l5 => s.k < s.j ∧ s.j - s.k - 1 ≤ 2*n
  | .l6 | .l7 | .l10 | .l11 => 0 < n
  | .l8 => s.i ≤ s.j
  | .l9 => 0 < s.i
  | .l13 => s.k ≤ s.j ∧ s.j - s.k ≤ 2*n
  | .l14 => s.k ≤ s.j ∧ s.j - s.k ≤ 2*n ∧ s.i ≤ 2*n
  | _ => True

instance (n : Nat) (s : Reg) : Decidable (allowed n s) := by
  unfold allowed
  cases s.label <;> infer_instance

/-- Only the Done predicate depends on the result of the word-specific
computation. Re-evaluate that source request itself at the proposed k. -/
def finalCheck (w : List Val) (n k : Nat) : Bool :=
  let v := state w n [] {beginAt with label := .done, k := k}
  decide ((medium.source.observations v)[2]? = some (EvalRes.ok (.bool true)))

def path (w : List Val) (n : Nat) : Nat → Reg → Bool
  | 0, _ => false
  | d+1, s => decide (allowed n s) &&
    if s.label = .done then finalCheck w n s.k else path w n d (step w n s)

def charCheck (w : List Val) : Bool :=
  decide ((medium.source.observations (state w w.length [] beginAt))[0]? =
    some (EvalRes.ok (.bool true)))

def checkWord (w : List Val) := charCheck w && path w w.length 132 beginAt

/-- Subdivide the exact ternary tree at any depth. Each leaf checks all
extensions of its prefix. The decomposition is definitional. -/
def batch : Nat → List Val → Bool
  | 0, w => checkWord w
  | d+1, w => (stepWords w).all (batch d)

theorem splitBatch {d : Nat} {w : List Val}
    (a : batch d (w ++ [.int 0]) = true)
    (b : batch d (w ++ [.int 1]) = true)
    (c : batch d (w ++ [.int 2]) = true) : batch (d+1) w = true := by
  change (batch d (w ++ [.int 0]) && (batch d (w ++ [.int 1]) &&
    (batch d (w ++ [.int 2]) && true))) = true
  rw [a,b,c]
  rfl

theorem cover_words (n d : Nat) :
    (words n).all (batch d) = batch (d+n) [] := by
  induction n generalizing d with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.all_flatMap,show d + (n+1) = d+1+n by omega,← ih]
    rfl

end F0029.Cohort.Substring.Booth
