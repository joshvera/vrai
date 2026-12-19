import SubstringTable
import SourceBool

namespace F0029.Cohort.Substring.Booth
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

def B (b : Bool) := EvalRes.ok (.bool b)
def I (z : Int) := EvalRes.ok (.int z)
def lt (a b : EvalRes) := intR (fun i j => B (decide (i < j))) a b
def within (x top nil : EvalRes) :=
  orR (andR (notR (lt x (I 0))) (notR (lt top x))) (eqR x nil)
def cell (m : Rows) (z : Int) (x : Val) :=
  within (ofOpt (mapLookup m x)) (I z) (I (-1))
def boxed (z : Int) : EvalRes :=
  match buildSet (fun _ => B true) EvalRes.ok (makeRangeSet 0 z) with
  | some xs => .ok (.set (canonSet xs))
  | none => .err

def typed (w : List Val) (n : Nat) (m : Rows) (s : Reg) (z : Int) :=
  andR (andR (andR (andR (andR
    (eqR (I n) (I w.length))
    (eqR (.ok (.set (canonSet (mapDomain m)))) (boxed z)))
    (every (cell m z) (sortVals (makeRangeSet 0 z))))
    (within (I (dec s.i)) (I z) (I (-1))))
    (within (I s.j) (I z) (I 1)))
    (orR (andR (notR (lt (I s.k) (I 0))) (lt (I s.k) (I n))) (eqR (I s.k) (I 0)))

def observed (x : Nat) (v : Val) := (medium.source.observations v)[x]?.getD EvalRes.err

theorem first (w : List Val) (n : Nat) (m : Rows) (s : Reg) :
    observed 0 (state w n m s) = observed 0 (state w w.length [] beginAt) := by kernel_rfl

def typeBody : Machine.Term :=
  match medium.source.checks[1]? with
  | some (Machine.Term.bind _ _ t) => t
  | _ => .flag false

def atTop (v x : Val) := typeBody.eval 0 ((Source.bind v).extend "top" x)

theorem bind_top (w : List Val) (n : Nat) (m : Rows) (s : Reg) :
    observed 1 (state w n m s) = bindR (Raw.literal (2 * (n : Int)))
      (atTop (state w n m s)) := by kernel_rfl

theorem type_body (w : List Val) (n : Nat) (m : Rows) (s : Reg) (z : Int) :
    atTop (state w n m s) (.int z) = typed w n m s z := by kernel_rfl

theorem last (w : List Val) (n : Nat) (m : Rows) (s : Reg) (h : s.label = .done) :
    observed 2 (state w n m s) =
      observed 2 (state w n [] {beginAt with label := .done, k := s.k}) := by
  obtain ⟨l,_,_,_,_⟩ := s
  change l = .done at h
  subst l
  kernel_rfl

theorem earlier (w : List Val) (n : Nat) (m : Rows) (s : Reg) (h : s.label ≠ .done) :
    observed 2 (state w n m s) = B true := by
  obtain ⟨l,_,_,_,_⟩ := s
  change l ≠ .done at h
  cases l <;> first | contradiction | kernel_rfl

theorem three (v : Val) :
    medium.source.observations v = [observed 0 v,observed 1 v,observed 2 v] := by kernel_rfl

#print axioms type_body
#print axioms last
end F0029.Cohort.Substring.Booth
