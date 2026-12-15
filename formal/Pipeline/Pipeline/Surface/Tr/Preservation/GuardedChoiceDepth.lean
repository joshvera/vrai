import Pipeline.Surface.Tr.Preservation.GuardedChoiceEvents

/-! # Experimental F0019 / #249, a guarded choice with return siblings

Expose one observation layer with an arbitrary continuation for nested
choices. Two layers suffice for a guard with return children and siblings.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive.GuardedChoiceEvents
open TypedTLA

/-- At depth zero or one every action contributes one evaluator result.
Opening a require and its choice spends two levels on the children only. -/
def layer (cfg : Cfg) (ρ : ValEnv) (below : Nat → List Action → List Event) :
    Nat → List Action → List Event
  | d+2, as => as.flatMap fun a => match a with
    | .req guard (.any cs) =>
      match evalM cfg .empty ρ guard with
      | .ok (.bool true) => below d cs
      | .ok (.bool false) => []
      | _ => [([],true)]
    | _ => [evalActionM cfg ρ a]
  | _, as => as.map (evalActionM cfg ρ)

variable (cfg : Cfg) (ρ : ValEnv) (below : Nat → List Action → List Event) (d : Nat)

theorem singleton_return (e : Expr) :
    layer cfg ρ below d [.ret e] = [evalActionM cfg ρ (.ret e)] := by
  match d with
  | 0 | 1 | _+2 => rfl

theorem layer_append (xs ys : List Action) :
    layer cfg ρ below d (xs ++ ys) =
      layer cfg ρ below d xs ++ layer cfg ρ below d ys := by
  match d with
  | 0 | 1 | _+2 => simp [layer]

def Returns (xs : List Action) : Prop := ∀ a ∈ xs, ∃ e, a = .ret e

theorem layer_returns {xs : List Action} (onlyRet : Returns xs) :
    layer cfg ρ below d xs = xs.map (evalActionM cfg ρ) := by
  induction xs with
  | nil =>
    match d with
    | 0 | 1 | _+2 => rfl
  | cons a xs ih =>
    obtain ⟨e,rfl⟩ := onlyRet a (.head _)
    rw [show Action.ret e :: xs = [.ret e] ++ xs from rfl, layer_append,
      singleton_return, ih (fun b m => onlyRet b (.tail _ m))]
    rfl

theorem leaf_returns (xs : List Leaf) : Returns (xs.map Leaf.arm) := by
  intro a ha
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  cases x <;> exact ⟨_,rfl⟩

/-- No restriction on the guard or the expressions returned. In particular
a failing guard leaves all later returns at their original depth. -/
theorem layer_inspect (test : Expr) {cs es : List Action}
    (inside : Returns cs) (rest : Returns es) :
    layer cfg ρ (layer cfg ρ below) (d+2) (.req test (.any cs) :: es) =
      inspect cfg ρ test cs es := by
  have first (f : Nat → List Action → List Event) :
      layer cfg ρ f (d+2) [.req test (.any cs)] =
        (match evalM cfg .empty ρ test with
         | .ok (.bool true) => f d cs
         | .ok (.bool false) => []
         | _ => [([],true)]) := by
    simp [layer]
  rw [show Action.req test (.any cs) :: es = [.req test (.any cs)] ++ es from rfl,
    layer_append, first, layer_returns cfg ρ below d inside,
    layer_returns cfg ρ _ _ rest]
  rfl

theorem layer_eval (test : Expr) {cs es : List Action}
    (inside : Returns cs) (rest : Returns es) :
    collect (layer cfg ρ (layer cfg ρ below) (d+2) (.req test (.any cs) :: es)) =
      evalActionM cfg ρ (.any (.req test (.any cs) :: es)) := by
  rw [layer_inspect cfg ρ below d test inside rest, collect_inspect]

/-- Depth one collapses the middle error into the grouped result.
At depth two the duplicate returns surround the error, as at fifteen. -/
theorem depth_control :
    let m : Int := -9223372036854775808
    let cfg : Cfg := { ints := .checked64 }
    let ρ := Model.env (.int (m+1))
    let x := (Leaf.shift (-1)).arm
    let y := (Leaf.shift (-2)).arm
    let see := fun d => layer cfg ρ (layer cfg ρ (fun _ _ => [])) d
      [.req (testExpr 1 1) (.any [x,y,x]),.ret (.intLit 7)]
    let hit : Event := ([.int m],false)
    let last : Event := ([.int 7],false)
    see 1 = [([.int m,.int m],true),last] ∧
    see 2 = [hit,([],true),hit,last] ∧ see 15 = see 2 ∧ see 1 ≠ see 15 := by
  decide +kernel

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive.GuardedChoiceEvents
