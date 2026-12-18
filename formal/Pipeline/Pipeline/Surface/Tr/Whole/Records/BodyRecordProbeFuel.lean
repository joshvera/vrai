import Pipeline.Surface.Tr.Whole.Records.BodyRecordValueDispatch
import Pipeline.Surface.Tr.Whole.Records.BodyArmPlan

/-! F0019, #440. A flat probe spends fuel only at the head pattern
and when entering an alternative. Keep the prefix of misses at
each level so a later arm cannot account for an earlier refusal. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open Families.Matching (Constructor Cases)

variable {name : String} {fields : List PatternField} {k : Nat}
  {xs : Arms} {p : Pattern}

private def Paid {α : Type} (m : E α) : Prop := m ≠ .error exhausted

private theorem Paid.ret {α : Type} {x : α} : Paid (pure x) := by
  intro h
  contradiction

private theorem Paid.fail {α : Type} {msg : String} (other : msg ≠ exhausted) :
    Paid (throw msg : E α) := fun h => other (Except.error.inj h)

private theorem Paid.bind {α β : Type} {f : α → E β} {m : E α}
    (first : Paid m) (rest : ∀ x, Paid (f x)) : Paid (m >>= f) := by
  cases m with
  | ok x => exact rest x
  | error e => exact Paid.fail (msg := e) (fun eq => first (by rw [eq]))

private theorem Paid.list {α β : Type} {f : α → E β} {ys : List α}
    (item : ∀ x, Paid (f x)) : Paid (ys.mapM f) := by
  induction ys with
  | nil => exact Paid.ret
  | cons y ys ih =>
    rw [List.mapM_cons]
    exact Paid.bind (item y) (fun _ => Paid.bind ih (fun _ => Paid.ret))

-- An arbitrary constructor or field spelling cannot turn a
-- diagnostic about a malformed pattern into a fuel failure.
private theorem otherMessage {start : String} (s : String)
    (diff : start.toList ≠ exhausted.toList.take start.toList.length) :
    start ++ s ≠ exhausted := by
  intro eq
  apply diff
  rw [← eq,String.toList_append,List.take_left]

set_option maxHeartbeats 1600000 in
private theorem paidSingle (single : ∀ ps s, p ≠ Pattern.mk (.or ps) s) :
    patBinds name fields (k+1) p ≠ some (.error exhausted) := by
  intro h
  obtain ⟨kind,s⟩ := p
  cases kind <;> simp only [patBinds] at h
  case or => exact single _ _ rfl
  case path => split at h <;> cases h
  case wild => cases h
  case positional | named =>
    split at h <;> try contradiction
    refine (show Paid _ from ?_) (Option.some.inj h)
    all_goals
      repeat' first
        | exact Paid.ret
        | apply Paid.fail
        | apply Paid.list; intro x; cases x
        | refine Paid.bind ?_ (fun _ => ?_)
        | split
    all_goals first | decide | simp only [String.append_assoc]; exact otherMessage _ (by decide)
  all_goals
    exact Paid.fail (msg := "translator: not yet a match on a literal or tuple pattern")
      (by decide) (Option.some.inj h)

/-- The second pattern is exactly the one probed at zero fuel.
An earlier positive or negative result would end the search. -/
inductive SpentPattern (name : String) (fields : List PatternField) :
    Nat → Pattern → Pattern → Prop where
  | here {p : Pattern} : SpentPattern name fields 0 p p
  | alt {pre : List Pattern} {q rest s n leaf}
      (skipped : ∀ a ∈ pre, patBinds name fields n a = none)
      (child : SpentPattern name fields n q leaf) :
      SpentPattern name fields (n+1) (.mk (.or (pre ++ q :: rest)) s) leaf

private theorem spentPattern :
    patBinds name fields k p = some (.error exhausted) ↔
      ∃ leaf, SpentPattern name fields k p leaf := by
  induction k generalizing p with
  | zero => exact ⟨fun _ => ⟨_,.here⟩,fun _ => rfl⟩
  | succ k ih =>
    constructor
    · intro failed
      by_cases alt : ∃ ps s, p = Pattern.mk (.or ps) s
      · obtain ⟨ps,s,rfl⟩ := alt
        change ps.findSome? (patBinds name fields k) = some (.error exhausted) at failed
        obtain ⟨pre,q,rest,rfl,hit,miss⟩ := List.findSome?_eq_some_iff.mp failed
        obtain ⟨leaf,child⟩ := ih.mp hit
        exact ⟨_,.alt miss child⟩
      exact False.elim (paidSingle (fun ps s eq => alt ⟨ps,s,eq⟩) failed)
    · rintro ⟨leaf,run⟩
      cases run with
      | @alt pre q rest s _ _ skipped child =>
        exact List.findSome?_eq_some_iff.mpr ⟨pre,q,rest,rfl,ih.mpr ⟨_,child⟩,skipped⟩

/-- A witness includes the body and span of the source arm even
when the pattern at zero fuel is several alternatives deep. -/
def SpentArm (name : String) (fields : List PatternField) (k : Nat) (xs : Arms)
    (leaf : Pattern) (body : SExpr) (pos : Span) : Prop :=
  ∃ pre p rest, xs = pre ++ _root_.Surface.Arm.mk p body pos :: rest ∧
    (∀ arm ∈ pre, patBinds name fields k (headPattern arm) = none) ∧
    SpentPattern name fields k p leaf

theorem spentArm :
    ctorArm name fields k xs = .error exhausted ↔
      ∃ leaf body pos, SpentArm name fields k xs leaf body pos := by
  let f := fun (.mk p body _ : _root_.Surface.Arm) =>
    (patBinds name fields k p).map (·,body)
  unfold ctorArm
  constructor
  · intro failed
    split at failed
    · rename_i binds body found
      cases binds with
      | ok => contradiction
      | error msg =>
        cases failed
        obtain ⟨pre,⟨p,e,pos⟩,rest,rfl,hit,miss⟩ := List.findSome?_eq_some_iff.mp found
        change (patBinds name fields k p).map (·,e) = some (.error exhausted,body) at hit
        obtain ⟨result,run,same⟩ := Option.map_eq_some_iff.mp hit
        cases same
        obtain ⟨leaf,spent⟩ := spentPattern.mp run
        refine ⟨leaf,_,_,pre,p,rest,rfl,?_,spent⟩
        rintro ⟨a,b,s⟩ mem
        exact Option.map_eq_none_iff.mp (miss _ mem)
    · exact False.elim (otherMessage (start := "translator: a match without an arm for ") name
        (by decide) (Except.error.inj failed))
  · rintro ⟨leaf,body,pos,pre,p,rest,rfl,miss,spent⟩
    have found : (pre ++ _root_.Surface.Arm.mk p body pos :: rest).findSome? f =
        some (.error exhausted,body) := by
      refine List.findSome?_eq_some_iff.mpr ⟨pre,_,rest,rfl,?_,?_⟩
      · exact Option.map_eq_some_iff.mpr ⟨_,spentPattern.mpr ⟨_,spent⟩,rfl⟩
      rintro ⟨q,e,s⟩ mem
      exact Option.map_eq_none_iff.mpr (miss _ mem)
    erw [found]
    rfl

theorem SpentArm.leaf {body pos}
    (spent : SpentArm name fields k xs p body pos) : ArmLeaf xs (.mk p body pos) := by
  obtain ⟨pre,q,rest,eq,miss,child⟩ := spent
  have start : ArmLeaf xs (.mk q body pos) := .source (by rw [eq]; simp)
  clear eq miss
  induction child with
  | here => exact start
  | alt _ _ ih => exact ih (.expand start (by simp))

open _root_.Surface.Check (St V)
open Front (CTy)

variable {Γ : TyEnv} {c : Cx} {st b z : St} {d : Nat} {t state : CTy} {s : Span}

/-- A step probe can only report fuel exhaustion for a constructor
after a successful prefix and at the span of a checked pattern. -/
def StepSpent (c : Cx) (k : Nat) (xs : Arms) (cs : List Constructor)
    (d : Nat) (t state : CTy) (b : St) (loc : Span) : Prop :=
  ∃ ctor i p body pos, ProbeAt (ctorProbe c k xs) cs.zipIdx (ctor,i) ∧
    SpentArm ctor.1 (ctor.2.map c.patternField) k xs p body pos ∧
    Origin d t state b xs (.mk p body pos) ∧ loc = p.sp

theorem FirstRefusal.spent {Φ : FnTyEnv} {F : TyEnv → Type} {alg : Alg Φ F}
    {out : Out Φ F} {pts : List Ty} {cs : List Constructor} {seen}
    (failed : FirstRefusal Γ c alg out k xs pts cs exhausted)
    (runs : ArmRuns d t state s b seen xs z) :
    ∃ loc, StepSpent c k xs cs d t state b loc := by
  obtain ⟨pre,name,fs,i,rest,eq,prior,stop⟩ := failed
  obtain ⟨leaf,body,pos,spent⟩ := spentArm.mp stop
  refine ⟨leaf.sp,(name,fs),i,leaf,body,pos,⟨pre,rest,eq,?_⟩,spent,spent.leaf.origin runs,rfl⟩
  rintro ⟨ctor,j⟩ mem
  obtain ⟨binds,e,_,hit,_⟩ := prior ctor j mem
  exact ⟨(binds,e),hit⟩

/-- A value probe keeps the rightward chain of payload environments.
The original source index still supplies its actual pattern result. -/
theorem ValueRefusal.spent {cs : Cases} {Δ : TyEnv} {rs : BodyLimits.RequestRoots st}
    {want : Option CTy} {e : SExpr} {raw result : V} {after : St} {n : Nat} {τ : Ty}
    (failed : ValueRefusal c k xs Δ cs exhausted)
    (visit : Visit rs (d+1) b (.mk (.match_ e xs) s) want raw z result after n Γ c τ)
    (recorded : ∀ {v u}, (Check.exprAt d e none).run b = .ok (v,u) → v.ty = t) :
    ∃ env ctor ty rest leaf body pos,
      ValueChain c k xs Δ cs env ((ctor,ty)::rest) ∧
      SpentArm ctor.1 (ctor.2.map c.patternField) k xs leaf body pos ∧
      ValueBranch st d b e xs want t τ (.mk leaf body pos) := by
  obtain ⟨env,ctor,ty,rest,path,stop⟩ := failed
  obtain ⟨leaf,body,pos,spent⟩ := spentArm.mp stop
  exact ⟨env,ctor,ty,rest,leaf,body,pos,path,spent,spent.leaf.valueBranch visit recorded⟩

open BodyLimits (probePattern ScanCx)
open BodyLayout (ArmPlan)

private theorem lastName (x : Option Ident) :
    (x.map (·.text) == some name) = x.any (·.text == name) := by
  cases x <;> rfl

/-- A miss, including a whole list of missed alternatives, skips
the same pattern in the source scan and the flat translator. -/
theorem probeMiss : probePattern name fields k p = none ↔ patBinds name fields k p = none := by
  induction k generalizing p with
  | zero => simp [probePattern,patBinds]
  | succ k ih =>
    obtain ⟨kind,s⟩ := p
    cases kind <;> simp only [probePattern,patBinds,lastName,List.findSome?_eq_none_iff,ih]
    all_goals first | rfl | solve | simp | split <;> simp

private theorem scannedPattern {loc : Span} :
    probePattern name fields k p = some (.exhausted loc) ↔
      ∃ leaf, SpentPattern name fields k p leaf ∧ leaf.sp = loc := by
  induction k generalizing p with
  | zero =>
    constructor
    · intro hit
      cases hit
      exact ⟨_,.here,rfl⟩
    · rintro ⟨_,run,rfl⟩
      cases run
      rfl
  | succ k ih =>
    constructor
    · intro failed
      obtain ⟨kind,s⟩ := p
      cases kind <;> simp only [probePattern] at failed
      case or =>
        obtain ⟨pre,q,rest,rfl,hit,miss⟩ := List.findSome?_eq_some_iff.mp failed
        obtain ⟨leaf,child,same⟩ := ih.mp hit
        exact ⟨_,.alt (fun a h => probeMiss.mp (miss a h)) child,same⟩
      all_goals repeat' first | contradiction | split at failed | cases failed
    · rintro ⟨leaf,run,rfl⟩
      cases run with
      | @alt pre q rest s _ _ skipped child =>
        exact List.findSome?_eq_some_iff.mpr ⟨pre,q,rest,rfl,ih.mpr ⟨_,child,rfl⟩,
          fun a h => probeMiss.mpr (skipped a h)⟩

/-- A scan exhaustion identifies the very same body and source
pattern as the translator, even for an expanded alternative. -/
theorem scannedExhaustion {sc : ScanCx} {ctor : Check.Ctor} {loc : Span} {body : SExpr} :
    ArmPlan.probe sc k xs ctor = some (.exhausted loc,body) ↔
      ∃ leaf pos, SpentArm ctor.name (ctor.fields.map sc.toCx.patternField) k xs leaf body pos ∧
        leaf.sp = loc := by
  unfold ArmPlan.probe
  constructor
  · intro found
    obtain ⟨pre,⟨q,e,pos⟩,rest,rfl,hit,miss⟩ := List.findSome?_eq_some_iff.mp found
    obtain ⟨result,run,same⟩ := Option.map_eq_some_iff.mp hit
    cases same
    obtain ⟨leaf,spent,site⟩ := scannedPattern.mp run
    refine ⟨leaf,_,⟨pre,q,rest,rfl,?_,spent⟩,site⟩
    rintro ⟨a,b,s⟩ mem
    exact probeMiss.mp (Option.map_eq_none_iff.mp (miss _ mem))
  · rintro ⟨leaf,pos,⟨pre,q,rest,rfl,miss,spent⟩,rfl⟩
    refine List.findSome?_eq_some_iff.mpr ⟨pre,_,rest,rfl,?_,?_⟩
    · exact Option.map_eq_some_iff.mpr ⟨_,scannedPattern.mpr ⟨_,spent,rfl⟩,rfl⟩
    rintro ⟨a,b,s⟩ mem
    exact Option.map_eq_none_iff.mpr (probeMiss.mpr (miss _ mem))

theorem probeExhausted {sc : ScanCx} {ctor : Check.Ctor} :
    ctorArm ctor.name (ctor.fields.map sc.toCx.patternField) k xs = .error exhausted ↔
      ∃ loc body, ArmPlan.probe sc k xs ctor = some (.exhausted loc,body) := by
  rw [spentArm]
  constructor
  · rintro ⟨leaf,body,pos,spent⟩
    exact ⟨_,_,scannedExhaustion.mpr ⟨leaf,pos,spent,rfl⟩⟩
  · rintro ⟨loc,body,hit⟩
    obtain ⟨leaf,pos,spent,_⟩ := scannedExhaustion.mp hit
    exact ⟨leaf,body,pos,spent⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
