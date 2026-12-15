import Pipeline.Model

/-! # Experimental F0019 / #249, one guarded choice in the typed evaluator

Open one require with an any body. Observe each child and later sibling
before combining results. No parser, translation or acceptance hypothesis.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive.GuardedChoiceEvents
open TypedTLA

abbrev Event := List Val × Bool

/-- Each position records candidates and the error bit of that arm alone. -/
def inspect (c : Cfg) (ρ : ValEnv) (test : Expr) (children rest : List Action) : List Event :=
  (match evalM c .empty ρ test with
   | .ok (.bool true) => children.map (evalActionM c ρ)
   | .ok (.bool false) => []
   | _ => [([],true)]) ++ rest.map (evalActionM c ρ)

def collect (es : List Event) : Event := (es.flatMap Prod.fst,es.any Prod.snd)

theorem collect_arms (c : Cfg) (ρ : ValEnv) (as : List Action) :
    collect (as.map (evalActionM c ρ)) = evalActionsM c ρ as := by
  induction as with
  | nil => simp [collect,evalActionsM]
  | cons a as ih =>
    rw [evalActionsM,← ih]
    simp [collect]

/-- This projection agrees with the real action even for a failing
test followed by successful siblings. -/
theorem collect_inspect (c : Cfg) (ρ : ValEnv) (test : Expr) (children rest : List Action) :
    collect (inspect c ρ test children rest) =
      evalActionM c ρ (.any (.req test (.any children) :: rest)) := by
  have append (xs ys : List Event) :
      collect (xs ++ ys) = ((collect xs).1 ++ (collect ys).1,(collect xs).2 || (collect ys).2) := by
    simp [collect]
  unfold inspect
  rw [append,collect_arms,evalActionM,evalActionsM,evalActionM,evalActionM]
  cases res : evalM c .empty ρ test with
  | err => rfl
  | ok v =>
    cases v with
    | bool b =>
      cases b
      · rfl
      · rw [collect_arms]
    | _ => rfl

inductive Leaf where
  | literal (i : Int)
  | shift (q : Int)

def Leaf.fits : Leaf → Prop
  | .literal i | .shift i => inI64b i = true

def Leaf.arm : Leaf → Action
  | .literal i => .ret (.intLit i)
  | .shift q => .ret (.add (.var "self") (.intLit q))

def label (n : Int) : Leaf → Int
  | .literal i => i
  | .shift q => n + q

def mark (i : Int) : Event := if inI64b i then ([.int i],false) else ([],true)

def testExpr (q b : Int) : Expr := .lt (.add (.var "self") (.intLit q)) (.intLit b)

/-- Only the comparison uses the shifted receiver. -/
def gate (n q b : Int) (xs : List Int) : List Int :=
  if inI64b (n+q) then (if n+q < b then xs else []) else [n+q]

theorem leaf_events {c : Cfg} (mode : c.ints = .checked64) (n : Int)
    (xs : List Leaf) (fits : ∀ a ∈ xs, a.fits) :
    (xs.map Leaf.arm).map (evalActionM c (Model.env (.int n))) = (xs.map (label n)).map mark := by
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro a ha
  have ok := fits a ha
  cases a with
  | literal i =>
    change inI64b i = true at ok
    simp [Function.comp,Leaf.arm,label,evalActionM,evalM,mode,IntMode.chk,ok,mark]
  | shift q =>
    change inI64b q = true at ok
    cases eq : inI64b (n+q) <;>
      simp [Function.comp,Leaf.arm,label,evalActionM,evalM,Model.env,ValEnv.extend,
        mode,IntMode.chk,ok,mark,eq]

theorem collect_marks (xs : List Int) :
    collect (xs.map mark) = ((xs.filter inI64b).map Val.int,xs.any fun i => !inI64b i) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have left := congrArg Prod.fst ih
    have right := congrArg Prod.snd ih
    unfold collect at left right
    cases ok : inI64b x <;> simp [collect,mark,ok] at left right ⊢ <;>
      simp [left,right]

/-- Exact ordered events for every receiver. A failed test emits one
error, a disabled test emits nothing, and neither removes later siblings. -/
theorem guarded_choice {c : Cfg} (mode : c.ints = .checked64) (n q b : Int)
    (offset : inI64b q = true) (bound : inI64b b = true) (cs es : List Leaf)
    (inside : ∀ a ∈ cs, a.fits) (rest : ∀ a ∈ es, a.fits) :
    let ρ := Model.env (.int n)
    let xs := gate n q b (cs.map (label n)) ++ es.map (label n)
    let children := cs.map Leaf.arm
    let tail := es.map Leaf.arm
    let test := testExpr q b
    inspect c ρ test children tail = xs.map mark ∧
    evalActionM c ρ (.any (.req test (.any children) :: tail)) =
      ((xs.filter inI64b).map Val.int,xs.any fun i => !inI64b i) := by
  intro ρ xs children tail test
  have events : inspect c ρ test children tail = xs.map mark := by
    unfold inspect ρ children tail xs test
    rw [leaf_events mode n cs inside,leaf_events mode n es rest,List.map_append]
    cases ok : inI64b (n+q) <;> by_cases lt : n+q < b <;>
      simp [testExpr,gate,evalM,Model.env,ValEnv.extend,mode,IntMode.chk,offset,bound,ok,lt,mark]
  rw [← collect_inspect,events,collect_marks]
  exact ⟨rfl,rfl⟩

/-- Compare actual event lists and actual candidate/error pairs together. -/
def sample (n : Int) (children rest : List Leaf) : List Event × Event :=
  let c : Cfg := { ints := .checked64 }
  let ρ := Model.env (.int n)
  let cs := children.map Leaf.arm
  let es := rest.map Leaf.arm
  (inspect c ρ (testExpr 1 1) cs es,
    evalActionM c ρ (.any (.req (testExpr 1 1) (.any cs) :: es)))

/-- Moving the middle failure or deleting one of three failures is
invisible after folding. Deleting the second success also loses a row. -/
theorem occurrence_control :
    let m : Int := -9223372036854775808
    let x := Leaf.shift (-1)
    let y := Leaf.shift (-2)
    let a := sample (m+1) [x,y,x] []
    let moved := sample (m+1) [y,x,x] []
    let dropped := sample (m+1) [x,y] []
    let three := sample m [x,y,x] []
    let two := sample m [x,y] []
    let hit : Event := ([.int m],false)
    let err : Event := ([],true)
    a = ([hit,err,hit],([.int m,.int m],true)) ∧
    moved.2 = a.2 ∧ moved.1 ≠ a.1 ∧
    dropped.2 = ([.int m],true) ∧ dropped.2 ≠ a.2 ∧ dropped.1 ≠ a.1 ∧
    three = ([err,err,err],err) ∧ two.2 = three.2 ∧ two.1 ≠ three.1 := by
  decide +kernel

/-- At equality the guard contributes no event. At overflow it
contributes exactly one error. The following sibling survives both. -/
theorem guard_control :
    let see := fun n => sample n [.literal 2] [.literal 7]
    let x : Event := ([.int 2],false)
    let y : Event := ([.int 7],false)
    see (-1) = ([x,y],([.int 2,.int 7],false)) ∧
    see 0 = ([y],y) ∧
    see 9223372036854775807 = ([([],true),y],([.int 7],true)) := by
  decide +kernel

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive.GuardedChoiceEvents
