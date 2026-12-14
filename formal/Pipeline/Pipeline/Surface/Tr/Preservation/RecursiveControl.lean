import Pipeline.Surface.Tr.Preservation.ReceiverSafety

/-! Experimental #249. The same nested shift is reachable or disabled
depending on a strict cutoff. Check both models from reset. -/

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

private theorem reached (v : Valid (exampleGraph b) "demo" src) :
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

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive
