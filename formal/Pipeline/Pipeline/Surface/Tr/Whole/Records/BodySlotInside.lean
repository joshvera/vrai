import Pipeline.Surface.Tr.Whole.Records.BodySlotRetarget

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence

open _root_.Surface.Check (St M)
variable {s t z st : St} {g : Graph} {m : String} {w : History g m st}
  {xs ys : List Visit} {v : Visit} {q : Block} {sp : Span}

variable {k : Focus} {n : Nat} {e : Expr}

theorem costRoot (d : Nat) (e : Expr) :
    Cost e.sp (BodyLimits.Occurrence.visit d (.expr e)) 1 := by
  cases d with
  | zero => intro x y h; contradiction
  | succ d =>
    obtain ⟨kind,s⟩ := e
    rw [BodyLimits.Occurrence.visit.eq_def]
    dsimp only
    refine Cost.seq (i := 1) (j := 0) ?_ ?_
    · intro x y r; cases r; change x.count (pin s) + 1 ≤ (pin s :: x).count (pin s); simp
    · have g : ∀ n node, Grows s (BodyLimits.Occurrence.visit n node) := fun _ _ => growsVisit
      count_sites

theorem children {d} (room : Room e.sp (BodyLimits.Occurrence.visit d (.expr e)) 1)
    (same : k.key.span = e.sp) : Good k e.k := by
  obtain ⟨x,y,h,l⟩ := room
  cases d with
  | zero => contradiction
  | succ n =>
    refine Inside.kind (n := n) (fun _ => ⟨_,_,h,?_⟩)
    simpa [same,role,pin,ByRole.pin,List.count_cons] using l

theorem probe {n : Nat} {a : Expr} (_a : Good k a.k) :
    Safe k (Check.actionCallAt n a) := by
  cases n with
  | zero => rw [Check.actionCallAt]; exact failure
  | succ n =>
    have _ih := step n
    rw [Check.actionCallAt.eq_def]
    try dsimp -zeta only
    checker_slots

private theorem firstRound {α} [Support α] {init : α}
    {body : Nat → α → M (ForInStep α)}
    (first : Safe k (body 0 init))
    (later : ∀ i acc, Good k acc → Safe k (body i acc)) :
    Safe k (forIn [0:checkDepth] init body) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  change Safe k (forIn (List.range' 0 ((checkDepth-1)+1) 1) init body)
  rw [List.range'_succ,List.forIn_cons]
  apply seq first
  intro out good
  cases out with
  | done => exact ret good
  | yield => exact eachStep (fun _ _ => trivial) good (fun i acc _ => later i acc)

set_option maxHeartbeats 2500000 in
private theorem firstIf {n : Nat} {a : Expr} {c t o} (b)
    (eq : a.k = .if_ c t o) (safe : Good k a.k) :
    Safe k (Check.ifExprAt n a b) := by
  rw [eq] at safe
  cases n with
  | zero => rw [Check.ifExprAt]; exact failure
  | succ n =>
    have _ih := step n
    rw [Check.ifExprAt.eq_def]
    try dsimp -zeta only
    apply seq
    · apply firstRound
      · dsimp only
        rw [eq]
        cases o
        · intro _ _ _ _ h; contradiction
        simp only [Array.isEmpty_empty, Bool.not_true,Bool.false_eq_true,ite_false]
        all_goals checker_slots
      · intro i acc h
        checker_slots
    · intro acc h
      checker_slots


set_option maxHeartbeats 2400000 in
/-- Everything below the selected expression runs while its own slot
is still empty. The if-chain records nested tests only after the first
iteration, when its current expression is a strict child. -/
theorem insideBody {n : Nat} {a : Expr} {b} (_a : Good k a.k) :
    Safe k (Check.exprBodyAt n a b) := by
  cases n with
  | zero => rw [Check.exprBodyAt]; exact failure
  | succ n =>
    have _ih := step n
    rw [Check.exprBodyAt.eq_def]
    dsimp -zeta only
    split
    all_goals split
    all_goals first | exact firstIf _ (by assumption) _a | checker_slots

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
