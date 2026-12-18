import Pipeline.Surface.Tr.Whole.Records.BodyChoiceInput

/-! F0019, #440. The action forms that branch, sequence or draw.
The condition goes through the expected-type visit.
A random outcome is a value block. Its domain runs first. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (Problem ScanCx splitRun directValue)
open BodyLimits.Failure (visit expected choiceRun choiceBody ChoiceMap choiceOrdinary setInput)

inductive ControlChild (c : ScanCx) (n : Nat) : Expr → Child → Prop where
  | block : ControlChild c n (.mk (.block b) s) (.job c n (.block true b))
  | fallback : ControlChild c n (.mk (.if_ x b none) s) (.job c n (.value (.mk (.if_ x b none) s)))
  | condition : ControlChild c n (.mk (.if_ x b (some y)) s) (.expected c n x)
  | yes : ControlChild c n (.mk (.if_ x b (some y)) s) (.job c n (.block true b))
  | no : ControlChild c n (.mk (.if_ x b (some y)) s) (.job c n (.action y))
  | domain : ControlChild c n (.mk (.random name x b) s) (.job c n (.value x))
  | outcome : ControlChild c n (.mk (.random name x b) s) (.job c n (.block false b))
  | pick {bs : List Binder} (item : (b,i) ∈ bs.zipIdx) (shape : ChoiceMap b keys vals)
      (edge : PickChild c (n-i-1) keys vals next) :
      ControlChild c n (.mk (.any bs body) s) next
  | choice : ControlChild c n (.mk (.any bs (.block b)) s) (.job c (n-bs.length-1) (.block true b))
  | arm (mem : z ∈ x :: ys) :
      ControlChild c n (.mk (.any bs (.arms (x :: ys))) s) (.job c (n-bs.length-1) (.action z))

inductive ControlRest (d : Nat) (c : ScanCx) (n : Nat) (p : Problem) : Expr → Prop where
  | matching : ControlRest d c n p (.mk (.match_ x arms) s)
  | input {bs : List Binder} (item : (b,i) ∈ bs.zipIdx) (plain : ¬ ∃ keys vals, ChoiceMap b keys vals)
      (bad : setInput d c (n-i) b = .error p) : ControlRest d c n p (.mk (.any bs body) s)

inductive EmptyChoice (n : Nat) : Expr → Prop where
  | spent {bs : List Binder} (short : n ≤ bs.length) : EmptyChoice n (.mk (.any bs (.arms [])) s)

inductive ChoiceFault (c : ScanCx) (n : Nat) : Expr → Span → BodyLimits.Tag → Prop where
  | empty {x : Expr} (why : EmptyChoice n x) : ChoiceFault c n x x.sp .bodyFuel
  | pick {bs : List Binder} (item : (b,i) ∈ bs.zipIdx) (shape : ChoiceMap b keys vals)
      (why : PickFault c (n-i-1) keys t) : ChoiceFault c n (.mk (.any bs body) s) keys.sp t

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
  | pick item shape edge =>
    have pass := inputPass item ok
    rw [shape.run] at pass
    exact edge.passes pass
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

theorem ChoiceFault.rejects {loc tag} (why : ChoiceFault c n x loc tag) :
    visit (d+1) c (n+1) (.action x) ≠ .ok () := by
  intro ok
  cases why with
  | empty why => exact why.rejects ok
  | pick item shape why =>
    have pass := inputPass item ok
    rw [shape.run] at pass
    exact why.rejects pass

theorem controlFailure (other : directValue x.k = false) (plain : ¬ IsCall x)
    (bad : visit (d+1) c (n+1) (.action x) = .error p) :
    (∃ loc tag, Located c loc p ∧ p.kind = .limit tag ∧ ChoiceFault c n x loc tag) ∨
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
    · obtain ⟨b,i,item,input⟩ := inputFailure fail
      by_cases map : ∃ keys vals, ChoiceMap b keys vals
      · obtain ⟨keys,vals,shape⟩ := map
        rw [shape.run] at input
        rcases pickCases input with ⟨loc,_,eq,why⟩ | ⟨_,edge,child⟩
        · exact .inl ⟨_,_,loc,eq,.pick item shape why⟩
        exact .inr (.inl ⟨_,.pick item shape edge,child⟩)
      rw [choiceOrdinary map] at input
      rcases failedBind input with bad | ⟨_,_,impossible⟩
      · exact .inr (.inr (.input item map bad))
      contradiction
    cases body with
    | block => exact .inr (.inl ⟨_,.choice,rest⟩)
    | arms xs =>
      cases xs with
      | nil =>
        cases left : n-bs.length with
        | zero =>
          rw [left] at rest
          cases rest
          exact .inl ⟨_,_,⟨rfl,rfl,rfl⟩,rfl,.empty (.spent (by omega))⟩
        | succ => rw [left] at rest; contradiction
      | cons y ys =>
        simp only [choiceBody] at rest
        rcases failedBind rest with loop | ⟨_,_,impossible⟩
        · obtain ⟨_,mem,fail⟩ := failedEach loop
          exact .inr (.inl ⟨_,.arm mem,fail⟩)
        contradiction

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
