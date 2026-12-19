import Pipeline.Surface.Tr.Whole.Records.BodyLayoutFailure
import Pipeline.Surface.Tr.Whole.Records.BodyPatternFailure

/-! F0019, #440. Recover the arms visited by a match, including the
prefix of constructor probes before a retry with ordered patterns. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (ScanCx Problem Result pattern typed ctors probePattern FlatProbe matching
  sequential stop missing splitRun)
open BodyLimits.Failure (visit expected)

variable {c : ScanCx} {d n : Nat} {s : Span} {step : Bool} {t : Check.Ty}
  {xs : List Arm} {x : Expr} {p : Problem}

inductive ArmPlan where
  | done
  | replay (site : Span)
  | spent (site : Span) (flat : Bool)
  | test (fuel : Nat) (pat : Pattern) (rest : ArmPlan)
  | arm (fuel : Nat) (expr : Expr) (rest : ArmPlan)

namespace ArmPlan

def armVisit (d : Nat) (c : ScanCx) (step : Bool) (n : Nat) (e : Expr) :=
  if step then visit d c n (.action e) else expected d c n e

def run (d : Nat) (c : ScanCx) (step : Bool) (t : Check.Ty) : ArmPlan → Result
  | .done => pure ()
  | .replay z => stop c z .patternReplay "pattern decision changed"
  | .spent z flat => stop c z .bodyFuel (if flat then "flat pattern" else "sequential arms")
  | .test m q rest => do
    pattern c false m t q
    rest.run d c step t
  | .arm m e rest => do
    armVisit d c step m e
    rest.run d c step t

def ordered (c : ScanCx) (s : Span) (t : Check.Ty) : Nat → List Arm → ArmPlan
  | 0, _ => .spent s false
  | _+1, [] => .done
  | m+1, .mk (.mk (.or ps) _) e z :: rest =>
    ordered c s t m (ps.map (Arm.mk · e z) ++ rest)
  | m+1, .mk q e _ :: rest =>
    let covers := match q with
      | .mk .wild _ => true
      | .mk (.path path) _ => path.segments.length ≤ 1 && (c.toCx.lookupCtor t path).isNone
      | _ => false
    .test m q (.arm m e (if covers then .done else ordered c s t m rest))

theorem orderedRun : sequential (visit d) c s step t n xs =
    (ordered c s t n xs).run d c step t := by
  induction n generalizing xs with
  | zero => rfl
  | succ m ih =>
    cases xs with
    | nil => rfl
    | cons a rest =>
      obtain ⟨⟨k,z⟩,e,sp⟩ := a
      cases step <;> cases k <;> simp only [sequential,ordered,run,armVisit,ih,Bool.false_eq_true,↓reduceIte]
      all_goals try rfl
      all_goals split <;> rfl

def probe (c : ScanCx) (fuel : Nat) (xs : List Arm) (k : Check.Ctor) : Option (FlatProbe × Expr) :=
  let fields := k.fields.map c.toCx.patternField
  xs.findSome? fun (.mk p e _) => (probePattern k.name fields fuel p).map (·,e)

def flat (c : ScanCx) (fuel : Nat) (xs : List Arm) (retry : ArmPlan) :
    List Check.Ctor → ArmPlan
  | [] => .done
  | k :: ks =>
    match probe c fuel xs k with
    | none | some (.retry, _) => retry
    | some (.exhausted sp, _) => .spent sp true
    | some (.selected, e) => .arm fuel e (flat c fuel xs retry ks)

private def flatLoop (d : Nat) (c : ScanCx) (step : Bool) (fuel : Nat) (xs : List Arm)
    (retry : Unit → Result) (ks : List Check.Ctor) : Result := do
  for k in ks do
    match probe c fuel xs k with
    | none | some (.retry, _) => return ← retry ()
    | some (.exhausted sp, _) => stop c sp .bodyFuel "flat pattern"
    | some (.selected, e) =>
      if step then visit d c fuel (.action e) else expected d c fuel e

private theorem flatRun {retry : ArmPlan} {ks : List Check.Ctor} :
    flatLoop d c step n xs (fun _ => retry.run d c step t) ks =
    (flat c n xs retry ks).run d c step t := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    unfold flatLoop at ih ⊢
    rw [flat,List.forIn_cons]
    cases h : probe c n xs k with
    | none =>
      cases retry.run d c step t <;> rfl
    | some pair =>
      obtain ⟨what,e⟩ := pair
      cases what with
      | retry => cases retry.run d c step t <;> rfl
      | exhausted => rfl
      | selected =>
        rw [run]
        cases step <;> simp only [armVisit,Bool.false_eq_true,↓reduceIte,bind_assoc,pure_bind] at ih ⊢
        all_goals congr 1; funext x; exact ih

def plan (c : ScanCx) (s : Span) (step : Bool) (t : Check.Ty) (n : Nat) (xs : List Arm) :=
  if let some z := BodyLimits.replaySite c.toCx t xs then ArmPlan.replay z else
  let cs := ctors c t
  let retry := ordered c s t n xs
  if cs.isEmpty || !flatNames c.toCx t xs then retry
  else flat c (if step then n else n-1) xs retry cs

theorem matchRun : matching (visit d) c n step x xs = (do
    visit d c n (.value x)
    let some ty := typed c x.sp | missing c x.sp "scrutinee"
    (plan c x.sp step ty n xs).run d c step ty) := by
  unfold matching
  congr 1
  funext _
  cases typed c x.sp with
  | none => rfl
  | some ty =>
    unfold plan
    dsimp only
    cases BodyLimits.replaySite c.toCx ty xs
    case some => rfl
    dsimp only
    split
    · exact orderedRun
    rw [← flatRun]
    simp only [← orderedRun]
    rfl

/-- A pattern test can itself fail. Only the selected expressions are
children. An exhausted probe stops without picking an expression. -/
inductive Issue (c : ScanCx) (t : Check.Ty) : ArmPlan → Span → BodyLimits.Kind → Prop where
  | replay : Issue c t (.replay z) z (.limit .patternReplay)
  | spent : Issue c t (.spent z isFlat) z (.limit .bodyFuel)
  | pattern (why : PatternIssue c false m t q z k) : Issue c t (.test m q rest) z k
  | test (more : Issue c t rest z k) : Issue c t (.test m q rest) z k
  | arm (more : Issue c t rest z k) : Issue c t (.arm m e rest) z k

inductive Reaches : ArmPlan → Nat → Expr → Prop where
  | here : Reaches (.arm m e rest) m e
  | test (more : Reaches rest fuel child) : Reaches (.test m q rest) fuel child
  | arm (more : Reaches rest fuel child) : Reaches (.arm m e rest) fuel child

variable {a : ArmPlan} {z : Span} {k : BodyLimits.Kind}

theorem replayIssue (hit : BodyLimits.replaySite c.toCx t xs = some z) :
    Issue c t (plan c s step t n xs) z (.limit .patternReplay) := by
  rw [plan,hit]
  exact .replay

theorem replaySource (hit : BodyLimits.replaySite c.toCx t xs = some z) :
    ∃ q e site, Arm.mk q e site ∈ xs ∧ BodyLimits.replayPattern c.toCx checkDepth t q = some z := by
  obtain ⟨l,⟨q,e,site⟩,r,rfl,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact ⟨q,e,site,by simp,found⟩

theorem Issue.kinds (why : Issue c t a z k) :
    k = .missingRecord ∨ ∃ tag, k = .limit tag := by
  induction why with
  | replay | spent => exact .inr ⟨_,rfl⟩
  | pattern why => exact why.kinds
  | test _ ih | arm _ ih => exact ih

theorem Issue.rejects (why : Issue c t a z k) : a.run d c step t ≠ .ok () := by
  intro ok
  induction why with
  | replay | spent => contradiction
  | pattern why =>
    rw [run] at ok
    exact why.rejects (splitRun ok).choose_spec.1
  | test _ ih | arm _ ih =>
    rw [run] at ok
    exact ih (splitRun ok).choose_spec.2

theorem Reaches.passes (edge : Reaches a n x) (ok : a.run d c step t = .ok ()) :
    armVisit d c step n x = .ok () := by
  induction edge with
  | here =>
    rw [run] at ok
    exact (splitRun ok).choose_spec.1
  | test _ ih | arm _ ih =>
    rw [run] at ok
    exact ih (splitRun ok).choose_spec.2

theorem failure (bad : a.run d c step t = .error p) :
    (∃ z, Located c z p ∧ Issue c t a z p.kind) ∨
    ∃ m e, Reaches a m e ∧ armVisit d c step m e = .error p := by
  induction a with
  | done => contradiction
  | replay =>
    rw [run] at bad
    cases bad
    exact .inl ⟨_,⟨rfl,rfl,rfl⟩,.replay⟩
  | spent =>
    rw [run] at bad
    cases bad
    exact .inl ⟨_,⟨rfl,rfl,rfl⟩,.spent⟩
  | test m q rest ih =>
    rw [run] at bad
    rcases failedBind bad with issue | ⟨_,_,tail⟩
    · obtain ⟨_,loc,why⟩ := patternFailure issue
      exact .inl ⟨_,loc,.pattern why⟩
    rcases ih tail with ⟨_,loc,why⟩ | ⟨_,_,edge,err⟩
    · exact .inl ⟨_,loc,.test why⟩
    exact .inr ⟨_,_,.test edge,err⟩
  | arm m e rest ih =>
    rw [run] at bad
    rcases failedBind bad with err | ⟨_,_,tail⟩
    · exact .inr ⟨_,_,.here,err⟩
    rcases ih tail with ⟨_,loc,why⟩ | ⟨_,_,edge,err⟩
    · exact .inl ⟨_,loc,.arm why⟩
    exact .inr ⟨_,_,.arm edge,err⟩

theorem passed (ok : matching (visit d) c n step x xs = .ok ()) :
    visit d c n (.value x) = .ok () ∧
    ∃ ty, typed c x.sp = some ty ∧ (plan c x.sp step ty n xs).run d c step ty = .ok () := by
  rw [matchRun] at ok
  obtain ⟨_,child,arms⟩ := splitRun ok
  refine ⟨child,?_⟩
  split at arms
  · exact ⟨_,by assumption,arms⟩
  contradiction

end ArmPlan

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
