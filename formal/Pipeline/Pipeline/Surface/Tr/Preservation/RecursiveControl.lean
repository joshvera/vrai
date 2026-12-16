import Pipeline.Surface.Tr.Preservation.ReceiverSafety

/-! Experimental #249. Check nested failures in a guard or its body,
and their respective disabled controls from reset. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive
open ScalarDemo (sourceReach)
open Pipeline (SafeC)
open TypedTLA (Reachable)

variable {src : Source} {b : Int}

open SpockIR (i64min)

def exampleArms (b : Int) :=
  [result 115 (-3),nest 125 218 0 [result 141 1,
    nest 151 206 b [shifted 167 i64min],result 207 1],result 219 1]

def exampleGraph (b : Int) := graph [] (choice (exampleArms b))

def exampleWrites (b : Int) :=
  returned 219 ++ ((returned 207 ++ (shiftedWrites 167 ++ (cutoff 151 b).marks) ++
    returned 141) ++ (cutoff 125 0).marks) ++ returned 115

def candidates (b n : Int) : List Int :=
  -3 :: (if n < 0 then 1 :: (if n < b then [n+i64min] else []) ++ [1] else []) ++ [1]

private theorem example_shape (b : Int) :
    Branches (fun _ => 19) (exampleArms b) (exampleWrites b) (candidates b) :=
  .leaf (.lit 115 (-3)) (.guard 125 218 0
    (.leaf (.lit 141 1) (.guard 151 206 b (.leaf (.shift 167 i64min) .nil)
      (.leaf (.lit 207 1) .nil))) (.leaf (.lit 219 1) .nil))

private theorem reached {req : InputFile} (v : Valid (graphAt req [] (choice (exampleArms b))) req.key src) :
    sourceReach src (row "n" (-3)) := by
  obtain ⟨reset,_,_,pred⟩ := ScalarDemo.fixed (ss := []) (e := choice (exampleArms b)) v
  have zero : sourceReach src (row "n" 0) := by
    apply Reachable.init
    rw [reset]
    exact ⟨⟨_,rfl,.head _⟩,(pred 0).1⟩
  refine .step zero (.inl ?_)
  rw [(raw (example_shape b) v 0).2]
  exact ⟨⟨[row "n" (-3),row "n" 1],rfl,.head _⟩,(pred _).1⟩

/-- At -3 the inner test succeeds, and only the middle shift fails.
The surviving candidates remain observable but cannot extend a clean path. -/
theorem enabled :
    ∃ src t as, Valid (exampleGraph (-2)) "demo" src ∧
      Corresponds (exampleGraph (-2)) src (exampleWrites (-2)) t ∧
      sourceReach src (row "n" (-3)) ∧ t.model.M.next = .any as ∧
      targetEvents t.model.M.cfg (-3) 15 as =
        [([.int (-3)],false),([.int 1],false),([],true),([.int 1],false),([.int 1],false)] ∧
      successors src (row "n" (-3)) = ([row "n" (-3),row "n" 1,row "n" 1,row "n" 1],true) ∧
      expansion (successors src (row "n" (-3))) = none ∧ ¬ SafeC t.model.M := by
  have start : observed (exampleGraph (-2)) 0 ([row "n" (-3),row "n" 1],false) := by
    rw [observed_iff]
    decide +kernel
  obtain ⟨src,v,_⟩ := start
  have shape := example_shape (-2)
  obtain ⟨t,c,_,_,_,⟨as,actual,each⟩,iff⟩ := safety shape v
  have reach := reached v
  refine ⟨src,t,as,v,c,reach,actual,each (-3),(raw shape v (-3)).2,?_,?_⟩
  · rw [(raw shape v (-3)).2]; rfl
  · intro safe
    have fit := (iff.mp safe (-3) reach).2.2 (-3+i64min) (by decide)
    contradiction

/-- At equality the inner test disables the very same failing shift.
It would still fail at -4, which cannot be reached from this reset. -/
theorem disabled :
    ∃ src t as, Valid (exampleGraph (-3)) "demo" src ∧
      Corresponds (exampleGraph (-3)) src (exampleWrites (-3)) t ∧
      sourceReach src (row "n" (-3)) ∧ t.model.M.next = .any as ∧
      targetEvents t.model.M.cfg (-3) 15 as =
        [([.int (-3)],false),([.int 1],false),([.int 1],false),([.int 1],false)] ∧
      successors src (row "n" (-3)) = ([row "n" (-3),row "n" 1,row "n" 1,row "n" 1],false) ∧
      expansion (successors src (row "n" (-4))) = none ∧ SafeC t.model.M := by
  have start : observed (exampleGraph (-3)) 0 ([row "n" (-3),row "n" 1],false) := by
    rw [observed_iff]
    decide +kernel
  obtain ⟨src,v,_⟩ := start
  have shape := example_shape (-3)
  obtain ⟨t,c,_,_,_,⟨as,actual,each⟩,iff⟩ := safety shape v
  refine ⟨src,t,as,v,c,reached v,actual,each (-3),(raw shape v (-3)).2,?_,iff.mpr ?_⟩
  · rw [(raw shape v (-4)).2]; rfl
  obtain ⟨reset,_,_,_⟩ := ScalarDemo.fixed (ss := []) (e := choice (exampleArms (-3))) v
  have closed (r) (reach : sourceReach src r) :
      r = row "n" 0 ∨ r = row "n" (-3) ∨ r = row "n" 1 := by
    induction reach with
    | init start =>
      obtain ⟨⟨_,done,mem⟩,_⟩ := start
      rw [reset] at done
      cases done
      exact .inl (List.mem_singleton.mp mem)
    | step _ edge ih =>
      rcases edge with ⟨⟨_,done,mem⟩,_⟩ | rfl
      · rcases ih with rfl | rfl | rfl <;> rw [(raw shape v _).2] at done <;> cases done
        all_goals simp [outputs,candidates,show i64 (-3) = true by rfl,show i64 1 = true by rfl] at mem
        all_goals exact .inr mem
      · exact ih
  intro n reach
  have origins := closed _ reach
  simp [row] at origins
  rcases origins with rfl | rfl | rfl <;> decide

open SpockIR (i64max)

def siblingArms (x : Int) (c : Limit) :=
  [result 115 x,nest 125 218 2 [result 141 x,
    guardedAt 151 216 c [result 194 2,result 204 3]],result 219 x]

def siblingWrites (c : Limit) :=
  returned 219 ++ ((returned 204 ++ returned 194 ++ c.marks 151 ++
    returned 141) ++ (cutoff 125 2).marks) ++ returned 115

def siblingLabels (x : Int) (c : Limit) (n : Int) : List Int :=
  x :: ((Limit.direct 2).choose n (x :: (c.choose n [2,3] ++ [])) ++ [x])

private theorem sibling_shape (x : Int) (c : Limit) :
    CheckedBranches (fun _ => 19) (siblingArms x c) (siblingWrites c) (siblingLabels x c) :=
  .leaf (.lit 115 x) (.guard 125 218 (.direct 2)
    (.leaf (.lit 141 x) (.guard 151 216 c
      (.leaf (.lit 194 2) (.leaf (.lit 204 3) .nil)) .nil)) (.leaf (.lit 219 x) .nil))

def arithmeticArms (q : Int) := siblingArms 1 (.add q 0)
def arithmeticGraph (q : Int) := graph [] (choice (arithmeticArms q))
def arithmeticWrites (q : Int) := siblingWrites (.add q 0)
def arithmeticLabels (q n : Int) : List Int := siblingLabels 1 (.add q 0) n

private theorem arithmetic_shape (q : Int) :
    CheckedBranches (fun _ => 19) (arithmeticArms q) (arithmeticWrites q) (arithmeticLabels q) :=
  sibling_shape 1 (.add q 0)

private theorem first_edge {req : InputFile} {x : Int} {es} (v : Valid (graphAt req [] (choice es)) req.key src)
    (initial : successors src (row "n" 0) = ([row "n" x,row "n" x,row "n" x],false)) :
    sourceReach src (row "n" x) := by
  obtain ⟨reset,_,_,pred⟩ := ScalarDemo.fixed (ss := []) (e := choice es) v
  have zero : sourceReach src (row "n" 0) := by
    apply Reachable.init
    rw [reset]
    exact ⟨⟨_,rfl,.head _⟩,(pred 0).1⟩
  refine .step zero (.inl ?_)
  rw [initial]
  exact ⟨⟨[row "n" x,row "n" x,row "n" x],rfl,.head _⟩,(pred _).1⟩

private theorem clean_cycle {req : InputFile} {x : Int} {es ps f w}
    (shape : CheckedBranches w es ps f) (v : Valid (graphAt req [] (choice es)) req.key src)
    (zero : f 0 = [x,x,x]) (repeatAt : f x = [x,x,x]) (small : x < 2) (fit : i64 x = true) :
    ∀ n, sourceReach src (row "n" n) → n < 2 ∧ f n ≠ [] ∧ ∀ y ∈ f n, i64 y = true := by
  obtain ⟨reset,_,_,_⟩ := ScalarDemo.fixed (ss := []) (e := choice es) v
  have closed (r) (reach : sourceReach src r) : r = row "n" 0 ∨ r = row "n" x := by
    induction reach with
    | init start =>
      obtain ⟨⟨_,done,mem⟩,_⟩ := start
      rw [reset] at done
      cases done
      exact .inl (List.mem_singleton.mp mem)
    | step _ edge ih =>
      rcases edge with ⟨⟨_,done,mem⟩,_⟩ | rfl
      · rcases ih with rfl | rfl
        all_goals rw [(checked_raw shape v _).2] at done
        all_goals simp only [zero,repeatAt] at done
        all_goals simp [expansion,outputs,fit] at done
        all_goals subst_vars; exact .inr (by simpa using mem)
      · exact ih
  intro n reach
  have origins := closed _ reach
  simp [row] at origins
  rcases origins with rfl | rfl <;> simp [zero,repeatAt,small,fit]

/-- The guard fails at the first successor. Neither child runs and the
three surviving candidates cannot justify another step. -/
theorem guard_overflow :
    ∃ src t as, Valid (arithmeticGraph i64max) "demo" src ∧
      Corresponds (arithmeticGraph i64max) src (arithmeticWrites i64max) t ∧
      sourceReach src (row "n" 1) ∧ t.model.M.next = .any as ∧
      targetEvents t.model.M.cfg 1 15 as =
        [([.int 1],false),([.int 1],false),([],true),([.int 1],false)] ∧
      successors src (row "n" 1) = ([row "n" 1,row "n" 1,row "n" 1],true) ∧
      expansion (successors src (row "n" 1)) = none ∧ ¬ SafeC t.model.M := by
  have start : observed (arithmeticGraph i64max) 0 ([row "n" 1,row "n" 1,row "n" 1],false) := by
    rw [observed_iff]
    decide +kernel
  obtain ⟨src,v,initial⟩ := start
  have shape := arithmetic_shape i64max
  obtain ⟨t,c,_,_,_,⟨as,actual,each⟩,iff⟩ := checked_safety shape v
  have reach := first_edge v initial
  refine ⟨src,t,as,v,c,reach,actual,each 1,(checked_raw shape v 1).2,?_,?_⟩
  · rw [(checked_raw shape v 1).2]; rfl
  · intro safe
    have fit := (iff.mp safe 1 reach).2.2 (1+i64max) (by decide)
    contradiction

/-- Lowering the offset by one leaves the same three candidates.
The guard now evaluates to false, so expansion succeeds at both origins. -/
theorem guard_false :
    ∃ src t as, Valid (arithmeticGraph (i64max-1)) "demo" src ∧
      Corresponds (arithmeticGraph (i64max-1)) src (arithmeticWrites (i64max-1)) t ∧
      sourceReach src (row "n" 1) ∧ t.model.M.next = .any as ∧
      targetEvents t.model.M.cfg 1 15 as =
        [([.int 1],false),([.int 1],false),([.int 1],false)] ∧
      expansion (successors src (row "n" 1)) = some [row "n" 1,row "n" 1,row "n" 1] ∧
      SafeC t.model.M := by
  have start : observed (arithmeticGraph (i64max-1)) 0 ([row "n" 1,row "n" 1,row "n" 1],false) := by
    rw [observed_iff]
    decide +kernel
  obtain ⟨src,v,initial⟩ := start
  have shape := arithmetic_shape (i64max-1)
  obtain ⟨t,c,_,_,_,⟨as,actual,each⟩,iff⟩ := checked_safety shape v
  refine ⟨src,t,as,v,c,first_edge v initial,actual,each 1,?_,iff.mpr ?_⟩
  · rw [(checked_raw shape v 1).2]; rfl
  exact clean_cycle (x := 1) shape v rfl rfl (by decide) rfl

def differenceGraph (q : Int) := graph [] (choice (siblingArms (-2) (.sub q i64min)))

/-- At -2, subtracting MAX goes below MIN. The failure occurs once
before the final sibling, even though the guarded choice has two arms. -/
theorem guard_underflow :
    ∃ src t as, Valid (differenceGraph i64max) "demo" src ∧
      Corresponds (differenceGraph i64max) src (siblingWrites (.sub i64max i64min)) t ∧
      sourceReach src (row "n" (-2)) ∧ t.model.M.next = .any as ∧
      targetEvents t.model.M.cfg (-2) 15 as =
        [([.int (-2)],false),([.int (-2)],false),([],true),([.int (-2)],false)] ∧
      successors src (row "n" (-2)) = ([row "n" (-2),row "n" (-2),row "n" (-2)],true) ∧
      expansion (successors src (row "n" (-2))) = none ∧ ¬ SafeC t.model.M := by
  have start : observed (differenceGraph i64max) 0 ([row "n" (-2),row "n" (-2),row "n" (-2)],false) := by
    rw [observed_iff]
    decide +kernel
  obtain ⟨src,v,initial⟩ := start
  have shape := sibling_shape (-2) (.sub i64max i64min)
  obtain ⟨t,c,_,_,_,⟨as,actual,each⟩,iff⟩ := checked_safety shape v
  have reach := first_edge v initial
  refine ⟨src,t,as,v,c,reach,actual,each (-2),(checked_raw shape v (-2)).2,?_,?_⟩
  · rw [(checked_raw shape v (-2)).2]; rfl
  · intro safe
    have fit := (iff.mp safe (-2) reach).2.2 (-2-i64max) (by decide)
    contradiction

/-- At -2 the difference now equals MIN. Strict comparison disables
the two children, leaving three clean successors at both reachable states. -/
theorem guard_minimum :
    ∃ src t as, Valid (differenceGraph (i64max-1)) "demo" src ∧
      Corresponds (differenceGraph (i64max-1)) src (siblingWrites (.sub (i64max-1) i64min)) t ∧
      sourceReach src (row "n" (-2)) ∧ t.model.M.next = .any as ∧
      targetEvents t.model.M.cfg (-2) 15 as =
        [([.int (-2)],false),([.int (-2)],false),([.int (-2)],false)] ∧
      expansion (successors src (row "n" (-2))) = some [row "n" (-2),row "n" (-2),row "n" (-2)] ∧
      SafeC t.model.M := by
  have start : observed (differenceGraph (i64max-1)) 0 ([row "n" (-2),row "n" (-2),row "n" (-2)],false) := by
    rw [observed_iff]
    decide +kernel
  obtain ⟨src,v,initial⟩ := start
  have shape := sibling_shape (-2) (.sub (i64max-1) i64min)
  obtain ⟨t,c,_,_,_,⟨as,actual,each⟩,iff⟩ := checked_safety shape v
  refine ⟨src,t,as,v,c,first_edge v initial,actual,each (-2),?_,iff.mpr ?_⟩
  · rw [(checked_raw shape v (-2)).2]; rfl
  exact clean_cycle (x := -2) shape v rfl rfl (by decide) rfl

/-- MIN is a valid right operand. At -1 the difference is MAX.
At reset it overflows. Checking the negation of MIN first would fail
at both origins. -/
theorem subtract_minimum :
    let g := graph [] (choice (siblingArms (-2) (.sub i64min 0)))
    ∃ src t as, Valid g "demo" src ∧ Corresponds g src (siblingWrites (.sub i64min 0)) t ∧
      t.model.M.next = .any as ∧
      targetEvents t.model.M.cfg (-1) 15 as =
        [([.int (-2)],false),([.int (-2)],false),([.int (-2)],false)] ∧
      targetEvents t.model.M.cfg 0 15 as =
        [([.int (-2)],false),([.int (-2)],false),([],true),([.int (-2)],false)] ∧
      expansion (successors src (row "n" 0)) = none := by
  intro g
  have start : observed g 0 ([row "n" (-2),row "n" (-2),row "n" (-2)],true) := by
    rw [observed_iff]
    decide +kernel
  obtain ⟨src,v,out⟩ := start
  have shape := sibling_shape (-2) (.sub i64min 0)
  obtain ⟨t,c,_,_,_,⟨as,actual,each⟩,_⟩ := checked_safety shape v
  exact ⟨src,t,as,v,c,actual,each (-1),each 0,by rw [out]; rfl⟩

/-- Compare (self.n + q) - 1 with zero. The alternate spelling adds -1,
so the checker flattens the addition chain but execution still checks its prefix. -/
def cancel (flat : Bool) (q : Int) : Limit :=
  .nested 41 ⟨.op flat ⟨158,188⟩ (.op true ⟨158,185⟩ (.field 158) (.lit q ⟨166,185⟩))
    (.lit (if flat then -1 else 1) ⟨186,188⟩),.lit 0 ⟨190,191⟩,⟨158,191⟩⟩

def cancelGraph (flat : Bool) (q : Int) := graph [] (choice (siblingArms 1 (cancel flat q)))

/-- Reassociation to self.n + (MAX - 1) would miss the reachable error. -/
theorem intermediate_overflow :
    i64 ((1+i64max)-1) = true ∧ (cancel false i64max).sum 1 = 1+i64max ∧
    ∃ src t as, Valid (cancelGraph false i64max) "demo" src ∧
      Corresponds (cancelGraph false i64max) src (siblingWrites (cancel false i64max)) t ∧
      sourceReach src (row "n" 1) ∧ t.model.M.next = .any as ∧
      targetEvents t.model.M.cfg 1 15 as =
        [([.int 1],false),([.int 1],false),([],true),([.int 1],false)] ∧
      successors src (row "n" 1) = ([row "n" 1,row "n" 1,row "n" 1],true) ∧
      expansion (successors src (row "n" 1)) = none ∧ ¬ SafeC t.model.M := by
  refine ⟨rfl,rfl,?_⟩
  have start : observed (cancelGraph false i64max) 0 ([row "n" 1,row "n" 1,row "n" 1],false) := by
    rw [observed_iff]
    decide +kernel
  obtain ⟨src,v,initial⟩ := start
  have shape := sibling_shape 1 (cancel false i64max)
  obtain ⟨t,c,_,_,_,⟨as,actual,each⟩,iff⟩ := checked_safety shape v
  have reach := first_edge v initial
  refine ⟨src,t,as,v,c,reach,actual,each 1,(checked_raw shape v 1).2,?_,?_⟩
  · rw [(checked_raw shape v 1).2]; rfl
  · intro safe
    have fit := (iff.mp safe 1 reach).2.2 (1+i64max) (by decide)
    contradiction

/-- Lowering the offset by one leaves the same three candidates.
The guard now evaluates to false, so expansion succeeds at both origins. -/
theorem intermediate_disabled :
    ∃ src t as, Valid (cancelGraph false (i64max-1)) "demo" src ∧
      Corresponds (cancelGraph false (i64max-1)) src (siblingWrites (cancel false (i64max-1))) t ∧
      sourceReach src (row "n" 1) ∧ t.model.M.next = .any as ∧
      targetEvents t.model.M.cfg 1 15 as =
        [([.int 1],false),([.int 1],false),([.int 1],false)] ∧
      expansion (successors src (row "n" 1)) = some [row "n" 1,row "n" 1,row "n" 1] ∧
      SafeC t.model.M := by
  have start : observed (cancelGraph false (i64max-1)) 0 ([row "n" 1,row "n" 1,row "n" 1],false) := by
    rw [observed_iff]
    decide +kernel
  obtain ⟨src,v,initial⟩ := start
  have shape := sibling_shape 1 (cancel false (i64max-1))
  obtain ⟨t,c,_,_,_,⟨as,actual,each⟩,iff⟩ := checked_safety shape v
  refine ⟨src,t,as,v,c,first_edge v initial,actual,each 1,?_,iff.mpr ?_⟩
  · rw [(checked_raw shape v 1).2]; rfl
  exact clean_cycle (x := 1) shape v rfl rfl (by decide) rfl

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive

