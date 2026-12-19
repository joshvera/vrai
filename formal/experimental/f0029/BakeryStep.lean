import BakeryInit

namespace F0029.Cohort.Bakery
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def turn (i : Bool) (a b : Cell) :=
  match tickets.source.plan.next with
  | .over x _ body => body.run tickets.source.size ((Source.bind (enc i a b)).extend x (proc i))
  | _ => ([],true)

def stop : Outcomes := ([],false)
def yieldCell (i : Bool) (a b : Cell) : Outcomes := ([enc i a b],false)

theorem next_eq (a b : Cell) : tickets.source.successors (state a b) =
    together (turn false a b) (together (turn true b a) stop) := by kernel_rfl

def beginScan (a : Cell) :=
  {a with pc := .e2, flag := true, own := false, pending := true, high := 0}
def beginWait (a : Cell) :=
  {a with pc := .w1, flag := false, own := false, pending := true}
def inspected (a : Cell) (other : Bool) :=
  if other then {a with pending := false} else {a with own := false}

-- The E2 conditional occurs inside a map update. Retain its exact
-- evaluation point until the comparison with the running maximum splits.
def scanResult (i : Bool) (a b : Cell) (z : EvalRes) :=
  match enc i a b with
  | .pair n (.pair f (.pair u (.pair h rest))) =>
    retR (pairR (.ok n) (pairR (.ok f) (pairR (.ok u)
      (pairR (updR (.ok h) (.ok (proc i)) z) (.ok rest)))))
  | _ => ([],true)

def readTicket (i : Bool) (a b : Cell) (other : Bool) :=
  let k := if other then b.num else a.num
  scanResult i (inspected a other) b
    (iteR (B (decide (a.high < k))) (.ok (.int k)) (.ok (.int a.high)))

def scan (i : Bool) (a b : Cell) :=
  let r := readTicket i a b
  match a.own,a.pending with
  | false,false => yieldCell i {a with pc := .e3} b
  | true,false => together (r false) stop
  | false,true => together (r true) stop
  | true,true => together (r i) (together (r (!i)) stop)

def nextTicket (i : Bool) (a b : Cell) (k : Int) :=
  together (yieldCell i {a with num := k} b)
    (reqR (B (decide (a.high < k))) (yieldCell i {a with num := k, pc := .e4} b))

def allTickets (f : Int → Outcomes) :=
  together (f 0) (together (f 1) (together (f 2) stop))

def startWait (i : Bool) (a b : Cell) :=
  if a.pending then
    together (reqR (notR (B b.flag)) (yieldCell i {a with pc := .w2, other := true} b)) stop
  else yieldCell i {a with pc := .cs} b

def finishWait (i : Bool) (a b : Cell) :=
  reqR (orR (numZero b) (aheadR i a b)) (yieldCell i {a with pc := .w1, pending := false} b)

def action (i : Bool) (a b : Cell) := match a.pc with
  | .ncs => yieldCell i {a with pc := .e1} b
  | .e1 => together (yieldCell i {a with flag := !a.flag} b) (yieldCell i (beginScan a) b)
  | .e2 => scan i a b
  | .e3 => allTickets (nextTicket i a b)
  | .e4 => together (yieldCell i {a with flag := !a.flag} b) (yieldCell i (beginWait a) b)
  | .w1 => startWait i a b
  | .w2 => finishWait i a b
  | .cs => yieldCell i {a with pc := .exit} b
  | .exit => together (allTickets fun k => yieldCell i {a with num := k} b)
      (yieldCell i {a with pc := .ncs, num := 0} b)

-- All arms after the selected one are disabled. For Exit there are no
-- following arms. The extra empty suffix preserves definitional equality.
def dispatch (i : Bool) (a b : Cell) :=
  if a.pc = .exit then action i a b else together (action i a b) stop

theorem turn_eq {i a b} (h : Inv i a b) : turn i a b = dispatch i a b := by
  have localOk := h.here
  obtain ⟨n,f,x,y,m,q,c⟩ := a
  cases c with
  | e2 => cases i <;> cases x <;> cases y <;> (change turn _ _ _ = dispatch _ _ _; kernel_rfl)
  | w1 =>
    cases x
    · cases i <;> cases y <;> (change turn _ _ _ = dispatch _ _ _; kernel_rfl)
    · simp [localInv] at localOk
  | w2 =>
    cases q
    · simp [localInv] at localOk
    cases x
    · cases i <;> cases y <;> (change turn _ _ _ = dispatch _ _ _; kernel_rfl)
    · simp [localInv] at localOk
  | _ => cases i <;> (change turn _ _ _ = dispatch _ _ _; kernel_rfl)

def raised (a : Cell) (other : Bool) (k : Int) :=
  {inspected a other with high := if a.high < k then k else a.high}

theorem read_eq (i : Bool) (a b : Cell) (other : Bool) : readTicket i a b other =
    yieldCell i (raised a other (if other then b.num else a.num)) b := by
  unfold readTicket raised
  by_cases e : a.high < (if other then b.num else a.num)
  · simp only [decide_eq_true e,ite_eq_left e]
    cases i <;> kernel_rfl
  · simp only [decide_eq_false e,ite_eq_right e]
    cases i <;> kernel_rfl

#print axioms turn_eq
end F0029.Cohort.Bakery
