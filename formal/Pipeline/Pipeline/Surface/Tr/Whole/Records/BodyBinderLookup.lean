import Pipeline.Surface.Tr.Whole.Records.BodyLookupRules
import Pipeline.Surface.Tr.Whole.Records.BodySizingLookup
import Pipeline.Surface.Tr.Whole.Records.BodyBinderChildren

/-! F0019, #440. Classify local missing records separately from
failures inside a binder child. Keep the binder and actual type
recording even when a nested product asks for a missing range key. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Requirements
open _root_.Surface
open BodyLimits (ScanCx)
variable {c : ScanCx} {bs : List Binder} {n : Nat} {s : Span}

inductive BinderGap (c : ScanCx) (bs : List Binder) : Span → Prop where
  | slot (hit : Binder.mk p dom pos ∈ bs) (absent : c.patTyRec c.unit p.sp = none) :
      BinderGap c bs p.sp
  | layout (hit : Binder.mk p dom pos ∈ bs) (read : c.patTyRec c.unit p.sp = some t)
      (why : Diagnosis c.st t .missingRecord) : BinderGap c bs p.sp
  | pattern (hit : Binder.mk p dom pos ∈ bs) (read : c.patTyRec c.unit p.sp = some t)
      (why : PatternIssue c true depth t p loc .missingRecord) : BinderGap c bs loc
  | bound (hit : Binder.mk p dom pos ∈ bs) (read : c.patTyRec c.unit p.sp = some t)
      (order : (Sizing.ofType c depth step t).targets = before ++ [(key,fuel)])
      (absent : c.st.boundExprs.get? key = none) : BinderGap c bs pos

private theorem sizeGap {p dom step t} (hit : Binder.mk p dom s ∈ bs)
    (read : c.patTyRec c.unit p.sp = some t) :
    Gaps (BinderGap c bs) ((inputs c).size s n step t) := by
  rintro _ ⟨rfl,bad⟩
  obtain ⟨_,_,_,order,miss⟩ := Sizing.missingSource c n step t bad
  exact .bound hit read order miss

theorem domainGap {mode} : Gaps (BinderGap c bs) (domains (inputs c) n mode bs) := by
  unfold domains
  apply Gaps.bind
  case right => rintro ⟨_|_,_⟩ <;> exact Gaps.pure
  apply Gaps.loop
  rintro ⟨⟨p,dom,s⟩,i⟩ ix _
  have hit : Binder.mk p dom s ∈ bs := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp ix)
  dsimp only
  refine Gaps.bind Gaps.pay ?_
  intro _
  refine Gaps.branch Gaps.stopped ?_
  refine Gaps.bind (fun _ h => nomatch h.2.1) ?_
  intro _
  split
  case h_2 =>
    rename_i absent
    rintro _ (⟨rfl,_⟩ | ⟨_,bad,_⟩)
    · apply BinderGap.slot hit
      cases eq : c.patTyRec c.unit p.sp with
      | none => rfl
      | some => exact False.elim (absent _ eq)
    exact False.elim bad
  rename_i t read
  refine Gaps.bind ?_ ?_
  · rintro _ ⟨rfl,why⟩
    exact .layout hit read why
  intro _
  apply Gaps.branch
  case' yes => refine Gaps.bind (fun _ h => .pattern hit read h) ?_; intro _
  all_goals
    cases dom
    case type => exact Gaps.bind (sizeGap hit read) (fun _ => Gaps.branch Gaps.pure Gaps.pure)
    dsimp only
    split
    case' h_1 =>
      refine Gaps.branch Gaps.stopped ?_
      apply Gaps.branch
      · split
        case h_2 => exact Gaps.stopped
        refine Gaps.branch Gaps.pure ?_
        apply Gaps.bind
        · apply Gaps.loop
          exact fun _ _ _ => Gaps.bind Gaps.ask (fun _ => Gaps.pure)
        exact fun _ => Gaps.pure
    all_goals
      refine Gaps.bind Gaps.ask ?_
      intro _
      apply Gaps.branch
      case' yes =>
        apply Gaps.bind
        · unfold discard
          exact Gaps.bind (sizeGap hit read) (fun _ => Gaps.pure)
        intro _
      all_goals
        apply Gaps.branch
        · split <;> first | exact Gaps.stopped | exact Gaps.pure
        exact Gaps.pure

theorem projectGap {seq x filter} :
    Gaps (BinderGap c bs) (project (inputs c) n s seq x bs filter) := by
  unfold project
  refine Gaps.branch Gaps.stopped ?_
  refine Gaps.bind domainGap ?_
  intro _
  apply Gaps.branch
  · refine Gaps.bind Gaps.ask ?_
    intro _
    cases filter
    · exact Gaps.pure
    exact Gaps.ask
  exact Gaps.pure

theorem mapGap {key x} : Gaps (BinderGap c bs) (mapOf (inputs c) n key x bs) := by
  unfold mapOf
  refine Gaps.branch ?_ Gaps.stopped
  split
  · exact Gaps.bind domainGap (fun _ => Gaps.bind Gaps.ask (fun _ => Gaps.ask))
  exact Gaps.bind domainGap (fun _ => Gaps.ask)

theorem quantGap {q b} : Gaps (BinderGap c bs) (quantify (inputs c) n s q bs b) := by
  cases q
  all_goals first
    | exact Gaps.bind domainGap (fun _ => Gaps.ask)
    | exact Gaps.branch (Gaps.bind domainGap (fun _ => Gaps.ask)) Gaps.stopped

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Requirements
