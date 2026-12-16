import Pipeline.Surface.Tr.Preservation.GuardedChoiceNested

/-! # Experimental F0019 / #249, checked labels for finite guarded choices

Compute the ordered integer labels independently of the action evaluator.
One overflow contributes one out-of-range label at its original position.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive.GuardedChoiceEvents
open TypedTLA

inductive LabelTree where
  | leaves (xs : List Leaf)
  | guard (q b : Int) (child : LabelTree)
  | siblings (left right : LabelTree)

namespace LabelTree

def arms : LabelTree → List Action
  | .leaves xs => xs.map Leaf.arm
  | .guard q b child => [.req (testExpr q b) (.any child.arms)]
  | .siblings left right => left.arms ++ right.arms

def height : LabelTree → Nat
  | .leaves _ => 0
  | .guard _ _ child => child.height + 1
  | .siblings left right => max left.height right.height

/-- Check literals, offsets and bounds. The sums with the receiver may overflow. -/
def Fits : LabelTree → Prop
  | .leaves xs => ∀ x ∈ xs, x.fits
  | .guard q b child => inI64b q = true ∧ inI64b b = true ∧ child.Fits
  | .siblings left right => left.Fits ∧ right.Fits

/-- A guard uses the original receiver, as do all its descendants.
Failure emits the offending sum and suppresses the entire child. -/
def labels (n : Int) : LabelTree → List Int
  | .leaves xs => xs.map (label n)
  | .guard q b child => gate n q b (labels n child)
  | .siblings left right => labels n left ++ labels n right

theorem select_labels {c : Cfg} (mode : c.ints = .checked64) (n q b : Int)
    (offset : inI64b q = true) (bound : inI64b b = true) (xs : List Int) :
    select c (Model.env (.int n)) (testExpr q b) (xs.map mark) =
      (gate n q b xs).map mark := by
  unfold select
  cases ok : inI64b (n+q) <;> by_cases lt : n+q < b <;>
    simp [testExpr,gate,evalM,Model.env,ValEnv.extend,mode,IntMode.chk,offset,bound,ok,lt,mark]

/-- Construct one shape for all checked configurations and receivers. -/
theorem shape_labels (t : LabelTree) (fit : t.Fits) :
    ∃ f, Shape t.height t.arms f ∧ ∀ c : Cfg, c.ints = .checked64 → ∀ n : Int,
      f c (Model.env (.int n)) = (t.labels n).map mark := by
  induction t with
  | leaves xs =>
    refine ⟨_,Shape.returns (leaf_returns xs),?_⟩
    intro c mode n
    exact leaf_events mode n xs fit
  | guard q b child ih =>
    rw [Fits] at fit
    obtain ⟨f,s,ordered⟩ := ih fit.2.2
    refine ⟨_,Shape.guard (testExpr q b) s,?_⟩
    intro c mode n
    rw [ordered c mode n,labels]
    exact select_labels mode n q b fit.1 fit.2.1 _
  | siblings left right ihLeft ihRight =>
    rw [Fits] at fit
    obtain ⟨f,s,first⟩ := ihLeft fit.1
    obtain ⟨g,u,last⟩ := ihRight fit.2
    refine ⟨_,s.siblings u,?_⟩
    intro c mode n
    rw [first c mode n,last c mode n,labels,List.map_append]

/-- With enough layers and depth, the labels determine every ordered event
and the exact candidates and error bit of the enclosing action. -/
theorem preserves (t : LabelTree) (fit : t.Fits) {c : Cfg} (mode : c.ints = .checked64)
    (n : Int) (below : Nat → List Action → List Event) {k d : Nat}
    (enough : t.height ≤ k) (depth : 2*t.height ≤ d) :
    let env := Model.env (.int n)
    let xs := t.labels n
    let events := layers c env below (k+1) d t.arms
    let result := evalActionM c env (.any t.arms)
    events = xs.map mark ∧ collect events = result ∧
    result = ((xs.filter inI64b).map Val.int,xs.any fun i => !inI64b i) := by
  intro env xs events result
  obtain ⟨f,s,ordered⟩ := t.shape_labels fit
  have pair := s.preserves c env below enough depth
  have eq := pair.1.trans (ordered c mode n)
  exact ⟨eq,pair.2,pair.2.symm.trans ((congrArg collect eq).trans (collect_marks xs))⟩

/-- Three nested tests and a separate guarded sibling. At the signed
maximum the sibling fails between equal successes, masking the error bit
of the first subtree. Only the innermost test varies. -/
def controlTree (q : Int) : LabelTree :=
  let m : Int := 9223372036854775807
  let inner := guard q m (.leaves [.shift 1,.shift 1])
  let middle := guard (-1) m (.siblings inner (.leaves [.literal 5]))
  let outer := guard (-1) m (.siblings (.leaves [.literal 3]) middle)
  .siblings outer (.guard (-1) m (.leaves [.literal 7,.shift 1,.literal 7]))

/-- Equality masks both child overflows, a failed guard emits one error,
and an enabled guard exposes both. All three evaluator folds coincide. -/
theorem overflow_control :
    let m : Int := 9223372036854775807
    let c : Cfg := { ints := .checked64 }
    let env := Model.env (.int m)
    let see := fun q =>
      let t := controlTree q
      (t.labels m,layers c env (fun _ _ => []) 4 6 t.arms,evalActionM c env (.any t.arms))
    let hit := fun i : Int => (([Val.int i],false) : Event)
    let err : Event := ([],true)
    let tail := [hit 5,hit 7,err,hit 7]
    let result : Event := ([.int 3,.int 5,.int 7,.int 7],true)
    see 0 = ([3,5,7,m+1,7],hit 3 :: tail,result) ∧
    see 1 = ([3,m+1,5,7,m+1,7],hit 3 :: err :: tail,result) ∧
    see (-1) = ([3,m+1,m+1,5,7,m+1,7],hit 3 :: err :: err :: tail,result) ∧
    (see 0).2.1 ≠ (see 1).2.1 ∧ (see 1).2.1 ≠ (see (-1)).2.1 := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · intro eq
    have impossible : (5 : Nat) = 6 := congrArg List.length eq
    cases impossible
  · intro eq
    have impossible : (6 : Nat) = 7 := congrArg List.length eq
    cases impossible

end LabelTree
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive.GuardedChoiceEvents
