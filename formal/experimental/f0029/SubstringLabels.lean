import SubstringBounds

namespace F0029.Cohort.Substring.Booth
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

def sub := intR (fun i j => Raw.literal (i-j))
def add := intR (fun i j => Raw.literal (i+j))
def rem := intR (fun i j => if j = 0 then EvalRes.err else Raw.literal (Int.tmod i j))

def access (w : List Val) : EvalRes → EvalRes
  | .ok (.int i) => if i < 0 then .err else ofOpt w[i.toNat]?
  | _ => .err

def lhs (w : List Val) (n j : Nat) := access w (rem (I j) (I n))
def rhs (w : List Val) (n k i : Nat) := access w (rem (add (Raw.literal (k + dec i)) (I 1)) (I n))

def labels (w : List Val) (n : Nat) (m : Rows) (s : Reg) :=
  let a := lhs w n s.j
  let b := rhs w n s.k s.i
  let i := I (dec s.i)
  let j := I s.j
  let k := I s.k
  let f := EvalRes.ok (.map m)
  let p := fun l => EvalRes.ok (pc l)
  let out := fun t x y z l => pairR t (pairR x (pairR y (pairR z l)))
  let branch := fun test l r => out f i j k (iteR test (p l) (p r))
  match s.label with
  | .l3 => branch (lt j (Raw.literal (2*(n : Int)))) .l5 .done
  | .l5 => out f (idxR f (sub (sub j k) (I 1))) j k (p .l6)
  | .l6 => branch (andR (notR (eqR a b)) (notR (eqR i (I (-1))))) .l7 .l10
  | .l7 => branch (lt a b) .l8 .l9
  | .l8 => out f i j (sub (sub j i) (I 1)) (p .l9)
  | .l9 => out f (idxR f i) j k (p .l6)
  | .l10 => branch (andR (notR (eqR a b)) (eqR i (I (-1)))) .l11 .l14
  | .l11 => branch (lt a b) .l12 .l13
  | .l12 => out f i j j (p .l13)
  | .l13 => out (updR f (sub j k) (I (-1))) i j k (p .lvr)
  | .l14 => out (updR f (sub j k) (add i (I 1))) i j k (p .lvr)
  | .lvr => out f i (add j (I 1)) k (p .l3)
  | .done => out f i j k (p .done)

-- Leave j as an integer until the checked increment has been isolated.
-- Reducing its Nat cast under the 64-bit comparison exceeds kernel depth.
def intState (w : List Val) (n : Nat) (m : Rows) (i : Nat) (j : Int) (k : Nat) : Val :=
  .pair (.seq w) (.pair (.int n) (.pair (.map m)
    (.pair (.int (dec i)) (.pair (.int j) (.pair (.int k) (pc .lvr))))))

theorem increment (w : List Val) (n : Nat) (m : Rows) (i : Nat) (j : Int) (k : Nat) :
    medium.source.successors (intState w n m i j k) =
      together (retR (pairR (.ok (.seq w)) (pairR (I n) (pairR (.ok (.map m))
        (pairR (I (dec i)) (pairR (add (I j) (I 1))
          (pairR (I k) (.ok (pc .l3))))))))) ([],false) := by kernel_rfl

theorem successors (w : List Val) (n : Nat) (m : Rows) (s : Reg) :
    medium.source.successors (state w n m s) =
      together (retR (pairR (.ok (.seq w)) (pairR (I n) (labels w n m s)))) ([],false) := by
  obtain ⟨l,i,j,k,f⟩ := s
  cases l with
  | lvr => exact increment w n m i j k
  | _ => kernel_rfl

#print axioms successors
end F0029.Cohort.Substring.Booth
