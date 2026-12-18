import Pipeline.Surface.Tr.Whole.Records.BodyRecursive
/-! F0019, #440. Trace match visits and missing constructor records
to the source arms, including flat probes and ordered retries. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (ScanCx)
namespace ArmPlan

/-- Every ordered retry expands only top-level alternatives. The
associated expression still belongs to the original source arm. -/
inductive Alternative : Pattern → Pattern → Prop where
  | here : Alternative q q
  | or (item : p ∈ ps) (more : Alternative p q) : Alternative (.mk (.or ps) s) q

theorem Alternative.trans {p q r} (first : Alternative p q) (next : Alternative q r) :
    Alternative p r := by
  induction first with
  | here => exact next
  | or h _ ih => exact .or h (ih next)

def SourceArm (xs : List Arm) (q : Pattern) (e : Expr) : Prop :=
  ∃ pat site, Arm.mk pat e site ∈ xs ∧ Alternative pat q

def Traced (xs : List Arm) : ArmPlan → Prop
  | .done | .replay .. | .spent .. => True
  | .test _ q rest => (∃ e, SourceArm xs q e) ∧ Traced xs rest
  | .arm _ e rest => (∃ q site, Arm.mk q e site ∈ xs) ∧ Traced xs rest

variable {c : ScanCx} {n : Nat} {s : Span} {t : Check.Ty} {xs ys : List Arm}
  {step : Bool} {e : Expr} {k : Check.Ctor}

private theorem orderedTraced (fromSource : ∀ q e z, Arm.mk q e z ∈ ys → SourceArm xs q e) :
    Traced xs (ordered c s t n ys) := by
  induction n generalizing ys with
  | zero => trivial
  | succ n ih =>
    cases ys with
    | nil => trivial
    | cons a rest =>
      obtain ⟨⟨kind,pos⟩,e,site⟩ := a
      obtain ⟨pat,z,mem,alt⟩ := fromSource _ _ _ List.mem_cons_self
      have tail := fun q y b h => fromSource q y b (List.mem_cons_of_mem _ h)
      cases kind <;> simp only [ordered]
      case or ps =>
        apply ih
        intro p y b item
        rcases List.mem_append.mp item with hit | later
        · obtain ⟨q,h,eq⟩ := List.mem_map.mp hit
          cases eq
          exact ⟨_,_,mem,alt.trans (.or h .here)⟩
        exact tail _ _ _ later
      all_goals
        refine ⟨⟨e,pat,z,mem,alt⟩,⟨pat,z,mem⟩,?_⟩
        first | exact ih tail | trivial | (split <;> first | exact ih tail | trivial)

private theorem selectedSource (hit : probe c n xs k = some (.selected,e)) :
    ∃ q z, Arm.mk q e z ∈ xs := by
  obtain ⟨l,⟨q,y,z⟩,r,rfl,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp found
  cases eq
  exact ⟨q,z,by simp⟩

private theorem flatTraced {retry : ArmPlan} {ks : List Check.Ctor} (ok : Traced xs retry) :
    Traced xs (flat c n xs retry ks) := by
  induction ks with
  | nil => trivial
  | cons k ks ih =>
    rw [flat]
    cases hit : probe c n xs k with
    | none => exact ok
    | some pair =>
      obtain ⟨tag,y⟩ := pair
      cases tag with
      | exhausted => trivial
      | retry => exact ok
      | selected => exact ⟨selectedSource hit,ih⟩

theorem traced : Traced xs (plan c s step t n xs) := by
  have retry : Traced xs (ordered c s t n xs) :=
    orderedTraced fun q _ z mem => ⟨q,z,mem,.here⟩
  unfold plan
  dsimp only
  split
  · trivial
  split
  · exact retry
  exact flatTraced retry

theorem Reaches.source {fuel} (edge : Reaches (plan c s step t n xs) fuel e) :
    ∃ q site, Arm.mk q e site ∈ xs := by
  have trace : Traced xs (plan c s step t n xs) := traced
  generalize plan c s step t n xs = a at edge trace
  induction edge with
  | here => exact trace.1
  | test _ ih | arm _ ih => exact ih trace.2

theorem Issue.source {loc} (why : Issue c t (plan c s step t n xs) loc .missingRecord) :
    ∃ q y fuel, SourceArm xs q y ∧ PatternIssue c false fuel t q loc .missingRecord := by
  have trace : Traced xs (plan c s step t n xs) := traced
  generalize plan c s step t n xs = a at why trace
  generalize h : BodyLimits.Kind.missingRecord = reason at why
  induction why with
  | replay | spent => contradiction
  | pattern issue =>
    cases h
    obtain ⟨e,source⟩ := trace.1
    exact ⟨_,e,_,source,issue⟩
  | test _ ih | arm _ ih => exact ih trace.2 h

/-- A top-level alternative is expanded before its payload is tested.
A nested alternative inside a payload stays a named pattern limit. -/
def AlternativesKnown (c : ScanCx) (t : Check.Ty) (p : Pattern) :=
  ∀ q, Alternative p q → PatternKnown c q t

theorem AlternativesKnown.or {ps : List Pattern}
    (known : ∀ p ∈ ps, AlternativesKnown c t p) :
    AlternativesKnown c t (.mk (.or ps) s) := by
  intro q alt
  cases alt with
  | here => exact PatternKnown.simple rfl
  | or item next => exact known _ item _ next

end ArmPlan

variable {c : ScanCx} {p : BodyLimits.Problem} {i n : Nat}
    {s : Span} {x : Expr} {xs : List Arm}

inductive MatchGap (cx : ScanCx) (err : BodyLimits.Problem) (scrutinee : Expr)
    (arms : List Arm) : Prop where
  | scrutinee (loc : Located cx scrutinee.sp err) (miss : BodyLimits.typed cx scrutinee.sp = none)
  | pattern (read : BodyLimits.typed cx scrutinee.sp = some ty) (loc : Located cx z err)
      (source : ArmPlan.SourceArm arms q e)
      (why : PatternIssue cx false fuel ty q z .missingRecord)

theorem Frontier.actionMatch (more : Frontier p i (.job c n (.action (.mk (.match_ x xs) s)))) :
    MatchGap c p x xs := by
  cases more with
  | action rest =>
    cases rest with
    | scrutinee loc _ miss => exact .scrutinee loc miss
    | arm read loc _ why =>
      obtain ⟨_,_,_,source,issue⟩ := why.source
      exact .pattern read loc source issue

theorem Frontier.valueMatch (more : Frontier p i (.job c n (.value (.mk (.match_ x xs) s)))) :
    MatchGap c p x xs := by
  generalize eq : ExprKind.match_ x xs = k at more
  cases more with
  | missing _ loc why =>
    subst k
    cases why with
    | scrutinee miss => exact .scrutinee loc miss
    | arm read why =>
      obtain ⟨_,_,_,source,issue⟩ := why.source
      exact .pattern read loc source issue
  | path form | nonValue form | compound form => subst k; cases form
  | record => contradiction
  | emptyType =>
    have ne : ∀ a : CollectionLiteral, ExprKind.match_ x xs ≠ a.kind := by
      rintro (⟨t,_⟩ | _) h
      · cases t <;> cases h
      cases h
    exact False.elim (ne _ eq)

theorem MatchGap.excludes {t} (gap : MatchGap c p x xs)
    (read : BodyLimits.typed c x.sp = some t)
    (known : ∀ q e site, Arm.mk q e site ∈ xs → ArmPlan.AlternativesKnown c t q) : False := by
  cases gap with
  | scrutinee _ miss => rw [read] at miss; contradiction
  | pattern saved _ source why =>
    cases Option.some.inj (read.symm.trans saved)
    obtain ⟨q,site,mem,alt⟩ := source
    exact known q _ site mem _ alt why rfl

/-- The action and value budgets differ, but all selected expressions
come from the same original list. -/
theorem BranchChild.armSource {child} (edge : BranchChild c n (.match_ x xs) child) :
    child = .job c n (.value x) ∨
    ∃ fuel e q site, child = .expected c fuel e ∧ Arm.mk q e site ∈ xs := by
  cases edge with
  | scrutinee => exact .inl rfl
  | selected _ reach =>
    obtain ⟨q,site,mem⟩ := reach.source
    exact .inr ⟨_,_,q,site,rfl,mem⟩

theorem ControlChild.armSource {child} (edge : ControlChild c n (.mk (.match_ x xs) s) child) :
    child = .job c (n-1) (.value x) ∨
    ∃ fuel e q site, child = .job c fuel (.action e) ∧ Arm.mk q e site ∈ xs := by
  cases edge with
  | scrutinee => exact .inl rfl
  | selected _ reach =>
    obtain ⟨q,site,mem⟩ := reach.source
    exact .inr ⟨_,_,q,site,rfl,mem⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
