import BakeryState

namespace F0029.Cohort.Bakery
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def test (v : Val) : EvalRes :=
  match tickets.source.checks with
  | [_,_,e] => e.eval tickets.source.size (Source.bind v)
  | _ => .err

def parts : Machine.Term → List Machine.Term
  | .conj a b => parts a ++ [b]
  | a => [a]

-- Split the seven conjuncts of iinv under its two let bindings.
def part (i : Bool) (a b : Cell) (j : Nat) : EvalRes :=
  match tickets.source.checks with
  | [_,_,.all p _ (.bind x pc (.bind y q body))] =>
    match (parts body)[j]? with
    | some e => (Machine.Term.bind x pc (.bind y q e)).eval tickets.source.size
        ((Source.bind (enc i a b)).extend p (proc i))
    | none => .err
  | _ => .err

def side (i : Bool) (a b : Cell) :=
  let f := part i a b
  andR (andR (andR (andR (andR (andR (f 0) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)) (f 6)

def two (x y : EvalRes) := every (fun v => if v = .int 1 then x else y) [.int 1,.int 2]
theorem test_eq (a b : Cell) :
    test (state a b) = two (side false a b) (side true b a) := by kernel_rfl

def has (i : Bool) (a : Cell) := memR (.ok (proc (!i))) (.ok (todo i a))
def selfHas (i : Bool) (a : Cell) := memR (.ok (proc i)) (.ok (todo i a))
def large (a b : Cell) := notR (B (decide (b.high < a.num)))
def beforeR (i : Bool) (a b : Cell) :=
  let c := atPc b
  let w := andR (aheadR i a b) (has (!i) b)
  andR (B (decide (0 < a.num))) <|
    iteR (c .ncs) (B true) <| iteR (c .e1) (B true) <| iteR (c .exit) (B true) <|
    iteR (c .e2) (orR (has (!i) b) (large a b)) <| iteR (c .e3) (large a b) <|
    iteR (c .e4) (aheadR i a b) <| iteR (c .w1) w <| iteR (c .w2) w (B false)

theorem has_eq (i : Bool) (a : Cell) : has i a = B a.pending ∧ selfHas i a = B a.own := by
  obtain ⟨n,f,x,y,h,q,c⟩ := a
  cases i <;> cases x <;> cases y <;> exact ⟨rfl,rfl⟩

theorem before_eq (i : Bool) (a b : Cell) : beforeR i a b = B (before i a b) := by
  obtain ⟨n,f,x,y,h,q,c⟩ := b
  unfold beforeR large
  simp only [(has_eq _ _).1,ahead_eq,negB,andB,orB]
  unfold before
  rw [← andB (decide (0 < a.num)) (waitsFor _ _ _)]
  cases c <;> kernel_rfl

def single (x : EvalRes) := every (fun _ => x) [.int 1]
def waiting (p : Pc) : Bool := decide (p = .w1) || decide (p = .w2)
def needed (p : Pc) := decide (p = .e4) || waiting p || decide (p = .cs)
def choosing (p : Pc) := decide (p = .e2) || decide (p = .e3)

theorem basic (i : Bool) (a b : Cell) :
    part i a b 0 = impR (B (needed a.pc)) (notR (numZero a)) ∧
    part i a b 1 = impR (B (choosing a.pc)) (B a.flag) ∧
    part i a b 2 = impR (B (decide (a.pc = .w2))) (B a.other) ∧
    part i a b 3 = impR (B (waiting a.pc)) (notR (selfHas i a)) := by
  obtain ⟨n,f,x,y,h,q,c⟩ := a
  cases i <;> cases c <;> refine ⟨?_,?_,by cases q <;> kernel_rfl,?_⟩ <;> kernel_rfl

theorem waiting_eq (i : Bool) (a b : Cell) : part i a b 4 =
    impR (B (waiting a.pc))
      (if a.pending then B true else single (beforeR i a b)) := by
  obtain ⟨n,f,x,y,h,q,c⟩ := a
  cases i <;> cases x <;> cases y <;> cases c <;> kernel_rfl

def scanR (a b : Cell) (m : EvalRes) :=
  impR (andR (atPc a .w2) (orR (andR (atPc b .e2) (notR m)) (atPc b .e3))) (large a b)

theorem scan_eq (i : Bool) (a b : Cell) : part i a b 5 =
    if a.other then scanR a b (has (!i) b) else scanR a a (selfHas i a) := by
  obtain ⟨n,f,x,y,h,q,c⟩ := a
  cases i <;> cases q <;> kernel_rfl

theorem cs_eq (i : Bool) (a b : Cell) :
    part i a b 6 = impR (atPc a .cs) (single (orR (B false) (beforeR i a b))) := by
  cases i <;> kernel_rfl

end F0029.Cohort.Bakery
