import Pipeline.Surface.Tr.Preservation.GuardedChoiceDepth

/-! # Experimental F0019 / #249, nested guarded choices

Count guarded choices on the deepest path. Siblings share the same depth.
Keep each return and each failed guard in order until the evaluator fold.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive.GuardedChoiceEvents
open TypedTLA

def select (cfg : Cfg) (ρ : ValEnv) (test : Expr) (children : List Event) : List Event :=
  match evalM cfg .empty ρ test with
  | .ok (.bool true) => children
  | .ok (.bool false) => []
  | _ => [([],true)]

/-- Structural description of the actions and their ordered observations.
The height and event function are determined before choosing the receiver. -/
inductive Shape : Nat → List Action → (Cfg → ValEnv → List Event) → Prop where
  | returns {xs} (onlyRet : Returns xs) :
      Shape 0 xs (fun cfg ρ => xs.map (evalActionM cfg ρ))
  | guard {h cs f} (test : Expr) (child : Shape h cs f) :
      Shape (h+1) [.req test (.any cs)] (fun cfg ρ => select cfg ρ test (f cfg ρ))
  | siblings {h k xs ys f g} (left : Shape h xs f) (right : Shape k ys g) :
      Shape (max h k) (xs ++ ys) (fun cfg ρ => f cfg ρ ++ g cfg ρ)

/-- Iterate the reviewed observation layer, leaving the continuation arbitrary. -/
def layers (cfg : Cfg) (ρ : ValEnv) (below : Nat → List Action → List Event) :
    Nat → Nat → List Action → List Event
  | 0 => below
  | k+1 => layer cfg ρ (layers cfg ρ below k)

variable {h k d : Nat} {xs : List Action} {f : Cfg → ValEnv → List Event}
    (cfg : Cfg) (ρ : ValEnv) (below : Nat → List Action → List Event)

/-- One layer per guard plus one for returns. Each guard spends two depth
units on its children. No behavior is required of the continuation. -/
theorem Shape.ordered (s : Shape h xs f) (enough : h ≤ k) (depth : 2*h ≤ d) :
    layers cfg ρ below (k+1) d xs = f cfg ρ := by
  induction s generalizing k d with
  | returns onlyRet =>
    rw [layers,layer_returns cfg ρ _ _ onlyRet]
  | @guard h cs f test _ ih =>
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    obtain ⟨r,rfl⟩ : ∃ r, d = r+2 := ⟨d-2,by omega⟩
    have child := ih (k := j) (d := r) (by omega) (by omega)
    rw [layers]
    simp only [layer,List.flatMap_cons,List.flatMap_nil,List.append_nil,child]
    rfl
  | siblings _ _ left right =>
    have a := left (k := k) (d := d) (by omega) (by omega)
    have b := right (k := k) (d := d) (by omega) (by omega)
    rw [layers] at a b
    rw [layers,layer_append,a,b]

theorem collect_append (a b : List Event) :
    collect (a ++ b) = ((collect a).1 ++ (collect b).1,(collect a).2 || (collect b).2) := by
  simp [collect]

/-- The event specification folds to the actual action evaluator
independently of the observation budget. -/
theorem Shape.fold (s : Shape h xs f) :
    collect (f cfg ρ) = evalActionsM cfg ρ xs := by
  induction s with
  | returns _ => exact collect_arms cfg ρ _
  | @guard h cs f test _ ih =>
    have one : collect (select cfg ρ test (f cfg ρ)) =
        evalActionM cfg ρ (.req test (.any cs)) := by
      unfold select
      rw [evalActionM,evalActionM]
      cases res : evalM cfg .empty ρ test with
      | err => rfl
      | ok v =>
        cases v with
        | bool b => cases b <;> first | rfl | exact ih
        | _ => rfl
    rw [one,← collect_arms]
    simp [collect]
  | siblings _ _ left right =>
    rw [collect_append,left,right,← collect_arms cfg ρ (_ ++ _),List.map_append,
      collect_append,collect_arms,collect_arms]

theorem Shape.preserves (s : Shape h xs f) (enough : h ≤ k) (depth : 2*h ≤ d) :
    let events := layers cfg ρ below (k+1) d xs
    events = f cfg ρ ∧ collect events = evalActionM cfg ρ (.any xs) := by
  intro events
  have eq := s.ordered cfg ρ below enough depth
  exact ⟨eq,(congrArg collect eq).trans (s.fold cfg ρ)⟩

/-- A disabled or failing inner guard leaves the middle siblings intact.
Only the outer guard can suppress them. The tail always survives. -/
theorem nested_choice (outer inner : Expr) {cs mid tail : List Action}
    (inside : Returns cs) (middle : Returns mid) (rest : Returns tail) (depth : 4 ≤ d) :
    let children := Action.req inner (.any cs) :: mid
    let as := Action.req outer (.any children) :: tail
    let events := layer cfg ρ (layer cfg ρ (layer cfg ρ below)) d as
    events = select cfg ρ outer (inspect cfg ρ inner cs mid) ++ tail.map (evalActionM cfg ρ) ∧
    collect events = evalActionM cfg ρ (.any as) := by
  have child := (Shape.guard inner (.returns inside)).siblings (.returns middle)
  have s := (Shape.guard outer child).siblings (.returns rest)
  exact s.preserves cfg ρ below (k := 2) (d := d) (by decide) depth

/-- For checked literals and shifts, both guards test the original receiver.
Ordered mathematical labels account for each individual failure. -/
theorem nested_labels {c : Cfg} (mode : c.ints = .checked64) (n p a q b : Int)
    (offset₁ : inI64b p = true) (bound₁ : inI64b a = true)
    (offset₂ : inI64b q = true) (bound₂ : inI64b b = true)
    (cs mid tail : List Leaf) (inside : ∀ x ∈ cs, x.fits)
    (middle : ∀ x ∈ mid, x.fits) (rest : ∀ x ∈ tail, x.fits) (depth : 4 ≤ d) :
    let env := Model.env (.int n)
    let children := Action.req (testExpr q b) (.any (cs.map Leaf.arm)) :: mid.map Leaf.arm
    let as := Action.req (testExpr p a) (.any children) :: tail.map Leaf.arm
    let xs := gate n q b (cs.map (label n)) ++ mid.map (label n)
    let ys := gate n p a xs ++ tail.map (label n)
    layers c env below 3 d as = ys.map mark ∧
    evalActionM c env (.any as) = ((ys.filter inI64b).map Val.int,ys.any fun i => !inI64b i) := by
  intro env children as xs ys
  have pair := nested_choice c env below (testExpr p a) (testExpr q b)
    (leaf_returns cs) (leaf_returns mid) (leaf_returns tail) depth
  have child : inspect c env (testExpr q b) (cs.map Leaf.arm) (mid.map Leaf.arm) =
      xs.map mark := (guarded_choice mode n q b offset₂ bound₂ cs mid inside middle).1
  have eq : layers c env below 3 d as = ys.map mark := by
    refine pair.1.trans ?_
    unfold ys
    rw [child,leaf_events mode n tail rest,List.map_append]
    unfold select env
    cases ok : inI64b (n+p) <;> by_cases lt : n+p < a <;>
      simp [xs,testExpr,gate,evalM,Model.env,ValEnv.extend,mode,IntMode.chk,offset₁,bound₁,ok,lt,mark]
  exact ⟨eq,pair.2.symm.trans ((congrArg collect eq).trans (collect_marks ys))⟩

/-- Keep a literal after each guard to make both sibling positions observable. -/
def nestedSample (depth : Nat) (n : Int) (outer inner : Expr) (cs : List Leaf) :
    List Event × Event :=
  let c : Cfg := { ints := .checked64 }
  let env := Model.env (.int n)
  let children := [Action.req inner (.any (cs.map Leaf.arm)),.ret (.intLit 5)]
  let as := [Action.req outer (.any children),.ret (.intLit 7)]
  (layers c env (fun _ _ => []) 3 depth as,evalActionM c env (.any as))

/-- One level short, the two errors collapse into the inner result. Dropping
or moving the second error also escapes detection by the evaluator fold. -/
theorem nested_depth_control :
    let m : Int := -9223372036854775808
    let x := Leaf.shift (-1)
    let y := Leaf.literal 2
    let see := fun d => nestedSample d m (testExpr 0 1) (testExpr 1 1)
    let full := see 4 [x,y,x]
    let shallow := see 3 [x,y,x]
    let dropped := see 4 [x,y]
    let moved := see 4 [x,x,y]
    let err : Event := ([],true)
    let siblings : List Event := [([.int 5],false),([.int 7],false)]
    full = (err :: ([.int 2],false) :: err :: siblings,([.int 2,.int 5,.int 7],true)) ∧
    see 15 [x,y,x] = full ∧
    shallow = (([.int 2],true) :: siblings,full.2) ∧ shallow.1 ≠ full.1 ∧
    dropped.2 = full.2 ∧ dropped.1 ≠ full.1 ∧ moved.2 = full.2 ∧ moved.1 ≠ full.1 := by
  refine ⟨rfl,rfl,rfl,?_,rfl,?_,rfl,?_⟩
  · intro eq
    have impossible : (3 : Nat) = 5 := congrArg List.length eq
    cases impossible
  · intro eq
    have impossible : (4 : Nat) = 5 := congrArg List.length eq
    cases impossible
  · intro eq
    have impossible : some true = some false :=
      congrArg (fun es : List Event => (es.map Prod.snd)[1]?) eq
    cases impossible

/-- At equality the overflowing child is disabled. Failure of the test
itself emits one error. The outer guard alone controls the middle sibling. -/
theorem nested_guard_control :
    let m : Int := 9223372036854775807
    let yes := testExpr (-1) m
    let no := testExpr 0 m
    let bad := testExpr 1 m
    let see := fun a b => nestedSample 4 m a b [.shift 1,.shift 1]
    let err : Event := ([],true)
    let five : Event := ([.int 5],false)
    let seven : Event := ([.int 7],false)
    see yes yes = ([err,err,five,seven],([.int 5,.int 7],true)) ∧
    see yes no = ([five,seven],([.int 5,.int 7],false)) ∧
    see yes bad = ([err,five,seven],([.int 5,.int 7],true)) ∧
    see no bad = ([seven],seven) ∧
    see bad yes = ([err,seven],([.int 7],true)) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive.GuardedChoiceEvents
