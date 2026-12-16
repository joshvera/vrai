import Pipeline.Surface.Tr.Preservation.MixedLayout
import Pipeline.Surface.Tr.Preservation.Actions

/-! Experimental F0019 / #249. A domain can fail, succeed with no
visits, or supply an ordered list. The same relation drives all three
consumers. In particular a permutation is not enough. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Binders
open TypedTLA Pipeline.SymEval MixedLayout

inductive Visits (t : Kind) : Option (List t.Data) → EvalRes → Prop
  | error : Visits t none .err
  | ok {xs : List t.Data} {vs} (order : sortVals vs = xs.map t.encode) : Visits t (some xs) (.ok (.set vs))

variable {t : Kind} {xs : Option (List t.Data)} {r : EvalRes} {key : String}

def choose (t : Kind) (xs : Option (List t.Data)) (body : Scalar → Raw) : Raw :=
  match xs with
  | none => ([], true)
  | some vs => vs.foldr (fun v rest => combine (body (t.scalar v)) rest) ([], false)

theorem Visits.choice (h : Visits t xs r) {f : Scalar → Raw} {g : Val → List Val × Bool}
    (body : ∀ v, Same key (f (t.scalar v)) (g (t.encode v))) :
    Same key (choose t xs f) (oneR r g) := by
  cases h with
  | error => exact ⟨[],rfl,rfl,rfl⟩
  | @ok vs _ order =>
    rw [oneR_ok, order, choose]
    clear order
    induction vs with
    | nil => exact ⟨[],rfl,rfl,rfl⟩
    | cons i is ih =>
      rw [List.foldr_cons, List.map_cons, evalOneOfList_cons]
      exact (body i).append ih

/-- The empty answer is also the value that continues the search.
The opposite answer suppresses any later errors. -/
def quantify (all : Bool) (t : Kind) (xs : Option (List t.Data))
    (body : Scalar → Option Value) : Option Value :=
  match xs with
  | none => none
  | some vs => vs.foldr (fun v rest =>
      match body (t.scalar v) with
      | some (.scalar (.bool b)) => if b == all then rest else some (.scalar (.bool b))
      | _ => none) (some (.scalar (.bool all)))

theorem Visits.quantifier (h : Visits t xs r) (all : Bool)
    {f : Scalar → Option Value} {g : Val → EvalRes}
    (body : ∀ v, BooleanResult (f (t.scalar v)) (g (t.encode v))) :
    BooleanResult (quantify all t xs f)
      (quantR (if all then evalForallList else evalExistsList) r g) := by
  cases h with
  | error => exact .error
  | @ok vs _ order =>
    rw [quantR_ok, order, quantify]
    clear order
    induction vs with
    | nil => cases all <;> exact .ok _
    | cons i is ih =>
      rw [List.foldr_cons, List.map_cons]
      rcases (body i).casesOf with ⟨a,b⟩ | ⟨v,a,b⟩
      · cases all <;> simp only [a, Bool.false_eq_true, ↓reduceIte, evalForallList_cons,
          evalExistsList_cons, b] <;> exact .error
      · cases all <;> cases v <;>
          simp only [a, Bool.false_eq_true, ↓reduceIte, evalForallList_cons, evalExistsList_cons, b] <;>
          first | exact ih | exact .ok _

end Pipeline.Surface.Tr.Fragment.Preservation.Binders
