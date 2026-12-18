import Pipeline.Surface.Tr.Whole.Records.BodyVisitCore

/-! F0019, #440. Recover the indexed binder in a failed choice.
A map draw uses two value visits and, for nonempty closed keys,
the tightest expected-type visit at the last pick. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (Problem ScanCx enumeration budget splitRun)
open BodyLimits.Failure (visit choiceRun choiceInputs choiceInput choiceInputsRun
  ChoiceMap choiceOrdinary setInput mapPicks picksRun)

inductive PickChild (c : ScanCx) (n : Nat) (keys vals : Expr) : Child → Prop where
  | keys : PickChild c n keys vals (.job c (n-1) (.value keys))
  | vals : PickChild c n keys vals (.job c (n-1) (.value vals))
  | last (size : enumeration c keys = .ok (.closed count)) (many : count > 0) :
      PickChild c n keys vals (.expected c (n-1-count) vals)

inductive PickFault (a : Cx) (n : Nat) (keys : Expr) : BodyLimits.Tag → Prop where
  | unknown (miss : enumeration a keys = .error msg) : PickFault a n keys .openEnumeration
  | spent (size : enumeration a keys = .ok (.closed count)) (short : n-1 ≤ count) :
      PickFault a n keys .bodyFuel

variable {c : ScanCx} {d n : Nat} {p : Problem} {keys vals : Expr}
  {child : Child} {tag : BodyLimits.Tag} {bs : List Binder} {b : Binder}
  {i : Nat} {body : AnyBody} {s : Span}

theorem PickChild.passes (edge : PickChild c n keys vals child)
    (ok : mapPicks d c n keys vals = .ok ()) : child.run d = .ok () := by
  rw [picksRun] at ok
  obtain ⟨_,dom,rest⟩ := splitRun ok
  obtain ⟨_,ran,done⟩ := splitRun rest
  cases edge with
  | keys => exact dom
  | vals => exact ran
  | last size many =>
    simp only [size,many,↓reduceIte] at done
    exact (splitRun done).choose_spec.2

theorem PickFault.rejects (why : PickFault c n keys tag) :
    mapPicks d c n keys vals ≠ .ok () := by
  intro ok
  rw [picksRun] at ok
  obtain ⟨_,_,rest⟩ := splitRun ok
  obtain ⟨_,_,done⟩ := splitRun rest
  cases why with
  | unknown miss => rw [miss] at done; contradiction
  | spent size short =>
    simp only [size] at done
    obtain ⟨_,paid,_⟩ := splitRun done
    rw [Nat.sub_eq_zero_of_le short] at paid
    contradiction

theorem pickCases (bad : mapPicks d c n keys vals = .error p) :
    (Located c keys.sp p ∧ ∃ t, p.kind = .limit t ∧ PickFault c n keys t) ∨
    ∃ next, PickChild c n keys vals next ∧ Child.run d next = .error p := by
  rw [picksRun] at bad
  rcases failedBind bad with fail | ⟨_,_,rest⟩
  · exact .inr ⟨_,.keys,fail⟩
  rcases failedBind rest with fail | ⟨_,_,done⟩
  · exact .inr ⟨_,.vals,fail⟩
  split at done
  · rename_i hit
    cases done
    exact .inl ⟨⟨rfl,rfl,rfl⟩,_,rfl,.unknown hit⟩
  · contradiction
  rename_i count hit
  rcases failedBind done with short | ⟨_,_,last⟩
  · unfold budget at short
    split at short <;> try contradiction
    rename_i zero
    have empty := eq_of_beq zero
    cases short
    exact .inl ⟨⟨rfl,rfl,rfl⟩,_,rfl,.spent hit (by omega)⟩
  split at last <;> try contradiction
  rename_i many
  exact .inr ⟨_,.last hit many,last⟩

theorem inputPass (item : (b,i) ∈ bs.zipIdx)
    (ok : visit (d+1) c (n+1) (.action (.mk (.any bs body) s)) = .ok ()) :
    choiceInput d c (n-i) b = .ok () := by
  rw [choiceRun,choiceInputsRun] at ok
  obtain ⟨_,loop,_⟩ := splitRun ok
  obtain ⟨_,pass,_⟩ := splitRun loop
  exact BodyLimits.eachScan pass _ item

theorem inputFailure (bad : choiceInputs d c n bs = .error p) :
    ∃ b i, (b,i) ∈ bs.zipIdx ∧ choiceInput d c (n-i) b = .error p := by
  rw [choiceInputsRun] at bad
  rcases failedBind bad with loop | ⟨_,_,impossible⟩
  · obtain ⟨⟨b,i⟩,mem,fail⟩ := failedEach loop
    exact ⟨_,_,mem,fail⟩
  contradiction

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
