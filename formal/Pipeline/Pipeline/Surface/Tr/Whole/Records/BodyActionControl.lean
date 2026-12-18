import Pipeline.Surface.Tr.Whole.Records.BodyArmPlan
import Pipeline.Surface.Tr.Whole.Records.BodyDomainSize
import Pipeline.Surface.Tr.Whole.Records.BodySetInput

/-! F0019, #440. The action forms that branch, sequence or draw.
The condition goes through the expected-type visit.
A random outcome is a value block. Its domain runs first. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (Problem ScanCx splitRun directValue typed matching)
open BodyLimits.Failure (visit expected choiceRun choiceBody ChoiceMap choiceOrdinary choiceInput typeSize)

inductive ControlChild (c : ScanCx) (n : Nat) : Expr → Child → Prop where
  | block : ControlChild c n (.mk (.block b) s) (.job c n (.block true b))
  | fallback : ControlChild c n (.mk (.if_ x b none) s) (.job c n (.value (.mk (.if_ x b none) s)))
  | condition : ControlChild c n (.mk (.if_ x b (some y)) s) (.expected c n x)
  | yes : ControlChild c n (.mk (.if_ x b (some y)) s) (.job c n (.block true b))
  | no : ControlChild c n (.mk (.if_ x b (some y)) s) (.job c n (.action y))
  | scrutinee : ControlChild c n (.mk (.match_ x arms) s) (.job c (n-1) (.value x))
  | selected {x : Expr} (read : typed c x.sp = some ty)
      (edge : ArmPlan.Reaches (ArmPlan.plan c x.sp true ty (n-1) arms) m e) :
      ControlChild c n (.mk (.match_ x arms) s) (.job c m (.action e))
  | domain : ControlChild c n (.mk (.random name x b) s) (.job c n (.value x))
  | outcome : ControlChild c n (.mk (.random name x b) s) (.job c n (.block false b))
  | pick {bs : List Binder} (item : (b,i) ∈ bs.zipIdx) (shape : ChoiceMap b keys vals)
      (edge : PickChild c (n-i-1) keys vals next) :
      ControlChild c n (.mk (.any bs body) s) next
  | domainValue {bs : List Binder} (item : (.mk q (.in_ x) pos,i) ∈ bs.zipIdx)
      (plain : ¬ ∃ keys vals, ChoiceMap (.mk q (.in_ x) pos) keys vals) :
      ControlChild c n (.mk (.any bs body) s) (.job c (n-i-2) (.value x))
  | rangeValue {bs : List Binder} (item : (.mk q (.type te) pos,i) ∈ bs.zipIdx)
      (read : c.patTyRec c.unit q.sp = some ty)
      (target : (key,fuel) ∈ (Sizing.ofType c (n-i-2) .typeDom ty).targets)
      (hit : c.st.boundExprs.get? key = some (e,u,adj)) :
      ControlChild c n (.mk (.any bs body) s) (.job (endpoint c key u) fuel (.value e))
  | choice : ControlChild c n (.mk (.any bs (.block b)) s) (.job c (n-bs.length-1) (.block true b))
  | arm (mem : z ∈ x :: ys) :
      ControlChild c n (.mk (.any bs (.arms (x :: ys))) s) (.job c (n-bs.length-1) (.action z))

inductive ControlRest (c : ScanCx) (n : Nat) (p : Problem) : Expr → Prop where
  | scrutinee {x : Expr} (loc : Located c x.sp p) (kind : p.kind = .missingRecord)
      (miss : typed c x.sp = none) : ControlRest c n p (.mk (.match_ x arms) s)
  | arm {x : Expr} (read : typed c x.sp = some ty)
      (loc : Located c z p) (kind : p.kind = .missingRecord)
      (why : ArmPlan.Issue c ty (ArmPlan.plan c x.sp true ty (n-1) arms) z .missingRecord) :
      ControlRest c n p (.mk (.match_ x arms) s)
  | missing {bs : List Binder} (item : (.mk q dom pos,i) ∈ bs.zipIdx)
      (plain : ¬ ∃ keys vals, ChoiceMap (.mk q dom pos) keys vals)
      (loc : Located c z p) (kind : p.kind = .missingRecord)
      (why : SetIssue c (n-i) q pos z .missingRecord) : ControlRest c n p (.mk (.any bs body) s)
  | missingBound {bs : List Binder} (item : (.mk q (.type te) pos,i) ∈ bs.zipIdx)
      (read : c.patTyRec c.unit q.sp = some ty)
      (loc : Located c pos p) (kind : p.kind = .missingRecord)
      (miss : (Sizing.ofType c (n-i-2) .typeDom ty).result = .error .missingRecord) :
      ControlRest c n p (.mk (.any bs body) s)

inductive EmptyChoice (n : Nat) : Expr → Prop where
  | spent {bs : List Binder} (short : n ≤ bs.length) : EmptyChoice n (.mk (.any bs (.arms [])) s)

inductive ControlFault (c : ScanCx) (n : Nat) : Expr → Span → BodyLimits.Tag → Prop where
  | arm {x : Expr} (read : typed c x.sp = some ty)
      (why : ArmPlan.Issue c ty (ArmPlan.plan c x.sp true ty (n-1) arms) z (.limit tag)) :
      ControlFault c n (.mk (.match_ x arms) s) z tag
  | empty {x : Expr} (why : EmptyChoice n x) : ControlFault c n x x.sp .bodyFuel
  | pick {bs : List Binder} (item : (b,i) ∈ bs.zipIdx) (shape : ChoiceMap b keys vals)
      (why : PickFault c (n-i-1) keys t) : ControlFault c n (.mk (.any bs body) s) keys.sp t
  | binder {bs : List Binder} (item : (.mk q dom pos,i) ∈ bs.zipIdx)
      (plain : ¬ ∃ keys vals, ChoiceMap (.mk q dom pos) keys vals)
      (why : SetIssue c (n-i) q pos z (.limit t)) : ControlFault c n (.mk (.any bs body) s) z t
  | size {bs : List Binder} (item : (.mk q (.type te) pos,i) ∈ bs.zipIdx)
      (read : c.patTyRec c.unit q.sp = some ty)
      (why : (Sizing.ofType c (n-i-2) .typeDom ty).result = .error (.limit t)) :
      ControlFault c n (.mk (.any bs body) s) pos t

variable {c : ScanCx} {d n : Nat} {x y : Expr} {b : Block} {s : Span} {name : Ident}
  {child : Child} {p : Problem}

/-- Every remaining action case identifies a missing checker record. -/
theorem ControlRest.missingRecord (more : ControlRest c n p x) : p.kind = .missingRecord := by
  cases more <;> assumption

private theorem matchAction {arms} :
    visit (d+1) c (n+1) (.action (.mk (.match_ x arms) s)) =
    matching (visit d) c (n-1) true x arms := rfl

private theorem branches : visit (d+1) c (n+1) (.action (.mk (.if_ x b (some y)) s)) = (do
    expected d c n x
    visit d c n (.block true b)
    visit d c n (.action y)) := rfl

private theorem randomRun : visit (d+1) c (n+1) (.action (.mk (.random name x b) s)) = (do
    visit d c n (.value x)
    visit d c n (.block false b)) := rfl

private theorem sizePass {q : Pattern} {te pos ty}
    (read : c.patTyRec c.unit q.sp = some ty)
    (ok : choiceInput d c n (.mk q (.type te) pos) = .ok ()) :
    ∃ m, typeSize (valueAt d) c pos (n-2) ty = .ok m := by
  rw [choiceOrdinary (by rintro ⟨_,_,shape⟩; cases shape)] at ok
  obtain ⟨_,slot,tail⟩ := (setPassed (splitRun ok).choose_spec.1).2
  cases Option.some.inj (slot.symm.trans read)
  rw [BodyLimits.Failure.setTail] at tail
  obtain ⟨m,pass,_⟩ := splitRun tail
  exact ⟨m,pass⟩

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
  | scrutinee =>
    rw [matchAction] at ok
    exact (ArmPlan.passed ok).1
  | selected read edge =>
    rw [matchAction] at ok
    obtain ⟨_,slot,pass⟩ := (ArmPlan.passed ok).2
    cases Option.some.inj (slot.symm.trans read)
    exact edge.passes pass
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
  | domainValue item plain =>
    have pass := inputPass item ok
    rw [choiceOrdinary plain] at pass
    obtain ⟨_,_,tail⟩ := (setPassed (splitRun pass).choose_spec.1).2
    exact tail
  | rangeValue item read target hit =>
    obtain ⟨_,pass⟩ := sizePass read (inputPass item ok)
    exact ((Sizing.accounts _ _ _ _ .typeDom _).ok pass).2 target hit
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

theorem ControlFault.rejects {loc tag} (why : ControlFault c n x loc tag) :
    visit (d+1) c (n+1) (.action x) ≠ .ok () := by
  intro ok
  cases why with
  | arm read why =>
    rw [matchAction] at ok
    obtain ⟨_,slot,pass⟩ := (ArmPlan.passed ok).2
    cases Option.some.inj (slot.symm.trans read)
    exact why.rejects pass
  | empty why => exact why.rejects ok
  | binder item plain why =>
    have pass := inputPass item ok
    rw [choiceOrdinary plain] at pass
    exact (setPassed (splitRun pass).choose_spec.1).1 why
  | size item read why =>
    obtain ⟨_,pass⟩ := sizePass read (inputPass item ok)
    have eq := ((Sizing.accounts _ _ _ _ .typeDom _).ok pass).1
    rw [why] at eq
    contradiction
  | pick item shape why =>
    have pass := inputPass item ok
    rw [shape.run] at pass
    exact why.rejects pass

theorem controlFailure (other : directValue x.k = false) (plain : ¬ IsCall x)
    (bad : visit (d+1) c (n+1) (.action x) = .error p) :
    (∃ loc tag, Located c loc p ∧ p.kind = .limit tag ∧ ControlFault c n x loc tag) ∨
    (∃ next, ControlChild c n x next ∧ Child.run d next = .error p) ∨ ControlRest c n p x := by
  obtain ⟨kind,sp⟩ := x
  cases kind <;> try contradiction
  case block => exact .inr (.inl ⟨_,.block,bad⟩)
  case call => exact False.elim (plain ⟨_,_,_,.function⟩)
  case method => exact False.elim (plain ⟨_,_,_,.method⟩)
  case match_ x arms =>
    rw [matchAction, ArmPlan.matchRun] at bad
    rcases failedBind bad with child | ⟨_,_,fail⟩
    · exact .inr (.inl ⟨_,.scrutinee,child⟩)
    cases read : typed c x.sp with
    | none =>
      rw [read] at fail
      cases fail
      exact .inr (.inr (.scrutinee ⟨rfl,rfl,rfl⟩ rfl read))
    | some ty =>
      rw [read] at fail
      rcases ArmPlan.failure fail with ⟨_,loc,why⟩ | ⟨_,_,edge,child⟩
      · rcases why.kinds with miss | ⟨tag,eq⟩
        · rw [miss] at why
          exact .inr (.inr (.arm read loc miss why))
        rw [eq] at why
        exact .inl ⟨_,_,loc,eq,.arm read why⟩
      exact .inr (.inl ⟨_,.selected read edge,child⟩)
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
      case inr => contradiction
      obtain ⟨q,dom,pos⟩ := b
      rcases setFailed bad with ⟨z,loc,why⟩ | ⟨ty,read,tail⟩
      · rcases why.kinds with miss | ⟨t,eq⟩
        · rw [miss] at why
          exact .inr (.inr (.missing item map loc miss why))
        rw [eq] at why
        exact .inl ⟨_,_,loc,eq,.binder item map why⟩
      cases dom with
      | in_ => exact .inr (.inl ⟨_,.domainValue item map,tail⟩)
      | type =>
        rw [BodyLimits.Failure.setTail] at tail
        rcases failedBind tail with fail | ⟨_,_,impossible⟩
        case inr => contradiction
        rcases (Sizing.accounts _ _ _ _ .typeDom _).bad fail with
          ⟨loc,eq,kind⟩ | ⟨_,_,_,_,_,target,hit,child⟩
        · rcases kind with miss | ⟨t,tag⟩
          · rw [miss] at eq
            exact .inr (.inr (.missingBound item read loc miss eq))
          rw [tag] at eq
          exact .inl ⟨_,_,loc,tag,.size item read eq⟩
        exact .inr (.inl ⟨_,.rangeValue item read target hit,child⟩)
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
