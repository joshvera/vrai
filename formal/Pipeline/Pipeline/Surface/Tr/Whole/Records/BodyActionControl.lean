import Pipeline.Surface.Tr.Whole.Records.BodyVisitCore

/-! F0019, #440. The action forms that branch, sequence or draw.
The condition uses the same expected-type visit as a Boolean actual.
A random outcome is a value block. Its domain runs first. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (Problem ScanCx splitRun directValue)
open BodyLimits.Failure (visit expected choiceRun choiceInputs choiceBody)

inductive ControlChild (c : ScanCx) (n : Nat) : Expr → Child → Prop where
  | block : ControlChild c n (.mk (.block b) s) (.job c n (.block true b))
  | fallback : ControlChild c n (.mk (.if_ x b none) s) (.job c n (.value (.mk (.if_ x b none) s)))
  | condition : ControlChild c n (.mk (.if_ x b (some y)) s) (.argument c (n+1) .bool x)
  | yes : ControlChild c n (.mk (.if_ x b (some y)) s) (.job c n (.block true b))
  | no : ControlChild c n (.mk (.if_ x b (some y)) s) (.job c n (.action y))
  | domain : ControlChild c n (.mk (.random name x b) s) (.job c n (.value x))
  | outcome : ControlChild c n (.mk (.random name x b) s) (.job c n (.block false b))
  | choice : ControlChild c n (.mk (.any bs (.block b)) s) (.job c (n-bs.length-1) (.block true b))
  | arm (mem : z ∈ x :: ys) :
      ControlChild c n (.mk (.any bs (.arms (x :: ys))) s) (.job c (n-bs.length-1) (.action z))

inductive ControlRest (d : Nat) (c : ScanCx) (n : Nat) (p : Problem) : Expr → Prop where
  | matching : ControlRest d c n p (.mk (.match_ x arms) s)
  | input (bad : choiceInputs d c n bs = .error p) : ControlRest d c n p (.mk (.any bs body) s)

inductive EmptyChoice (n : Nat) : Expr → Prop where
  | spent {bs : List Binder} (short : n ≤ bs.length) : EmptyChoice n (.mk (.any bs (.arms [])) s)

variable {c : ScanCx} {d n : Nat} {x y : Expr} {b : Block} {s : Span} {name : Ident}
  {child : Child} {p : Problem}

private theorem branches : visit (d+1) c (n+1) (.action (.mk (.if_ x b (some y)) s)) = (do
    expected d c n x
    visit d c n (.block true b)
    visit d c n (.action y)) := rfl

private theorem randomRun : visit (d+1) c (n+1) (.action (.mk (.random name x b) s)) = (do
    visit d c n (.value x)
    visit d c n (.block false b)) := rfl

theorem ControlChild.passes (edge : ControlChild c n x child)
    (ok : visit (d+1) c (n+1) (.action x) = .ok ()) : child.run d = .ok () := by
  cases edge with
  | block | fallback => exact ok
  | condition =>
    rw [branches] at ok
    exact (splitRun ok).choose_spec.1
  | yes =>
    rw [branches] at ok
    exact (splitRun (splitRun ok).choose_spec.2).choose_spec.1
  | no =>
    rw [branches] at ok
    exact (splitRun (splitRun ok).choose_spec.2).choose_spec.2
  | domain =>
    rw [randomRun] at ok
    exact (splitRun ok).choose_spec.1
  | outcome =>
    rw [randomRun] at ok
    exact (splitRun ok).choose_spec.2
  | choice =>
    rw [choiceRun] at ok
    exact (splitRun ok).choose_spec.2
  | arm mem =>
    rw [choiceRun] at ok
    obtain ⟨_,_,arms⟩ := splitRun ok
    simp only [choiceBody] at arms
    exact BodyLimits.eachScan (splitRun arms).choose_spec.1 _ mem

theorem EmptyChoice.rejects (why : EmptyChoice n x) :
    visit (d+1) c (n+1) (.action x) ≠ .ok () := by
  intro ok
  cases why with
  | spent short =>
    rw [choiceRun] at ok
    obtain ⟨_,_,body⟩ := splitRun ok
    rw [Nat.sub_eq_zero_of_le short] at body
    contradiction

theorem controlFailure (other : directValue x.k = false) (plain : ¬ IsCall x)
    (bad : visit (d+1) c (n+1) (.action x) = .error p) :
    (Located c x.sp p ∧ p.kind = .limit .bodyFuel ∧ EmptyChoice n x) ∨
    (∃ next, ControlChild c n x next ∧ Child.run d next = .error p) ∨ ControlRest d c n p x := by
  obtain ⟨kind,sp⟩ := x
  cases kind <;> try contradiction
  case block => exact .inr (.inl ⟨_,.block,bad⟩)
  case call => exact False.elim (plain ⟨_,_,_,.function⟩)
  case method => exact False.elim (plain ⟨_,_,_,.method⟩)
  case match_ => exact .inr (.inr .matching)
  case if_ cond yes no =>
    cases no with
    | none => exact .inr (.inl ⟨_,.fallback,bad⟩)
    | some no =>
      rw [branches] at bad
      rcases failedBind bad with fail | ⟨_,_,rest⟩
      · exact .inr (.inl ⟨_,.condition,fail⟩)
      rcases failedBind rest with fail | ⟨_,_,fail⟩
      · exact .inr (.inl ⟨_,.yes,fail⟩)
      exact .inr (.inl ⟨_,.no,fail⟩)
  case random =>
    rw [randomRun] at bad
    rcases failedBind bad with fail | ⟨_,_,fail⟩
    · exact .inr (.inl ⟨_,.domain,fail⟩)
    exact .inr (.inl ⟨_,.outcome,fail⟩)
  case any bs body =>
    rw [choiceRun] at bad
    rcases failedBind bad with fail | ⟨_,_,rest⟩
    · exact .inr (.inr (.input fail))
    cases body with
    | block => exact .inr (.inl ⟨_,.choice,rest⟩)
    | arms xs =>
      cases xs with
      | nil =>
        cases left : n-bs.length with
        | zero =>
          rw [left] at rest
          cases rest
          exact .inl ⟨⟨rfl,rfl,rfl⟩,rfl,.spent (by omega)⟩
        | succ => rw [left] at rest; contradiction
      | cons y ys =>
        simp only [choiceBody] at rest
        rcases failedBind rest with loop | ⟨_,_,impossible⟩
        · obtain ⟨_,mem,fail⟩ := failedEach loop
          exact .inr (.inl ⟨_,.arm mem,fail⟩)
        contradiction

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
