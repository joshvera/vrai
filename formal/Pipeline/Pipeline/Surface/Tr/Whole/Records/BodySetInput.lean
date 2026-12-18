import Pipeline.Surface.Tr.Whole.Records.BodyChoiceInput
import Pipeline.Surface.Tr.Whole.Records.BodyPatternFailure

/-! F0019, #440. A choice binder checks its own pattern slot and
layout before touching its domain. Keep absent checker records distinct
from limits, including those found inside nested binding patterns. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (Problem ScanCx simple splitRun layout)
open BodyLimits.Failure (visit setInput setBinder setTail singletonRun)

inductive SetIssue (c : ScanCx) (n : Nat) (q : Pattern) (s : Span) :
    Span → BodyLimits.Kind → Prop where
  | spent (zero : n = 0) : SetIssue c n q s s (.limit .bodyFuel)
  | conflict (why : TypeConflict c q.sp .pattern) : SetIssue c n q s q.sp (.limit .siteConflict)
  | absent (miss : c.patTyRec c.unit q.sp = none) : SetIssue c n q s q.sp .missingRecord
  | shape (read : c.patTyRec c.unit q.sp = some t) (why : Diagnosis c.st t k) :
      SetIssue c n q s q.sp k
  | pattern (read : c.patTyRec c.unit q.sp = some t) (complex : (simple q).isNone = true)
      (why : PatternIssue c true (n-1) t q loc k) : SetIssue c n q s loc k

abbrev valueAt (d : Nat) : BodyLimits.ValueVisit := fun c n x => visit d c n (.value x)

variable {c : ScanCx} {d n : Nat} {q : Pattern} {s loc : Span} {p : Problem}
  {dom : Domain} {k : BodyLimits.Kind} {r : Bool}

theorem setRun :
    setInput d c n (.mk q dom s) = (do setBinder (valueAt d) c n q dom s; pure true) :=
  singletonRun

theorem SetIssue.kinds (why : SetIssue c n q s loc k) :
    k = .missingRecord ∨ ∃ tag, k = .limit tag := by
  cases why with
  | shape _ why =>
    rcases why.kinds with miss | ⟨tag,eq,_⟩
    · exact .inl miss
    exact .inr ⟨tag,eq⟩
  | pattern _ _ why => exact why.kinds
  | absent => exact .inl rfl
  | _ => exact .inr ⟨_,rfl⟩

theorem setPassed (ok : setInput d c n (.mk q dom s) = .ok r) :
    (∀ {z kind}, ¬ SetIssue c n q s z kind) ∧
    ∃ ty, c.patTyRec c.unit q.sp = some ty ∧ setTail (valueAt d) c s (n-2) ty dom = .ok () := by
  rw [setRun] at ok
  obtain ⟨_,pass,_⟩ := splitRun ok
  unfold setBinder at pass
  obtain ⟨_,room,pass⟩ := splitRun pass
  obtain ⟨_,clean,pass⟩ := splitRun pass
  split at pass <;> try contradiction
  rename_i ty read
  obtain ⟨_,lay,pass⟩ := splitRun pass
  constructor
  · intro z kind why
    cases why with
    | spent zero => rw [zero] at room; contradiction
    | conflict why => exact TypeConflict.excluded clean why
    | absent miss => rw [miss] at read; contradiction
    | shape other why =>
      cases Option.some.inj (other.symm.trans read)
      simp only [layout,why.missing,Option.isNone_none,↓reduceIte] at lay
      obtain ⟨_,_,bad⟩ := splitRun lay
      contradiction
    | pattern other complex why =>
      cases Option.some.inj (other.symm.trans read)
      simp only [complex,↓reduceIte] at pass
      exact why.rejects (splitRun pass).choose_spec.1
  refine ⟨ty,read,?_⟩
  split at pass
  · exact (splitRun pass).choose_spec.2
  exact pass

theorem setFailed (bad : setInput d c n (.mk q dom s) = .error p) :
    (∃ z, Located c z p ∧ SetIssue c n q s z p.kind) ∨
    ∃ ty, c.patTyRec c.unit q.sp = some ty ∧ setTail (valueAt d) c s (n-2) ty dom = .error p := by
  rw [setRun] at bad
  rcases failedBind bad with fail | ⟨_,_,impossible⟩
  case inr => contradiction
  unfold setBinder at fail
  rcases failedBind fail with spent | ⟨_,_,fail⟩
  · cases n with
    | zero => cases spent; exact .inl ⟨_,⟨rfl,rfl,rfl⟩,.spent rfl⟩
    | succ => contradiction
  rcases failedBind fail with clash | ⟨_,_,fail⟩
  · obtain ⟨whereAt,eq,why⟩ := typeFailure clash
    rw [eq]
    exact .inl ⟨_,whereAt,.conflict why⟩
  cases read : c.patTyRec c.unit q.sp with
  | none =>
    rw [read] at fail
    cases fail
    exact .inl ⟨_,⟨rfl,rfl,rfl⟩,.absent read⟩
  | some ty =>
    rw [read] at fail
    rcases failedBind fail with shape | ⟨_,_,rest⟩
    · obtain ⟨whereAt,why⟩ := layoutFailure shape
      exact .inl ⟨_,whereAt,.shape read why⟩
    split at rest
    · rename_i complex
      rcases failedBind rest with issue | ⟨_,_,tail⟩
      · obtain ⟨_,whereAt,why⟩ := patternFailure issue
        exact .inl ⟨_,whereAt,.pattern read complex why⟩
      exact .inr ⟨_,rfl,tail⟩
    exact .inr ⟨_,rfl,rest⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
