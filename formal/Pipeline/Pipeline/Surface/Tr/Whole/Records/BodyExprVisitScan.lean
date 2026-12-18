import Pipeline.Surface.Tr.Whole.Records.BodyExprImmediate
import Pipeline.Surface.Tr.Whole.Records.BodyStmtFlatProbe

/-! F0019, #440. Project a successful scanner run to expression visits. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open BodyLimits (ScanCx splitRun AtTypeScan)
open BodyLayout.ArmPlan (ordered flat probe)

namespace VisitScan

variable {c : Cx} {q : ScanCx} {d n : Nat} {s : Span} {t : Check.Ty} {arms : List Arm}

private theorem head {p : Pattern} {e : SExpr} {sp}
    (same : q.toCx = c) (single : ∀ ps pos, p ≠ .mk (.or ps) pos)
    (ok : (ordered q s t (n+1) (.mk p e sp :: arms)).run d q false t = .ok ()) :
    BodyLimits.pattern c false n t p = .ok () ∧
    BodyLimits.Failure.expected d q n e = .ok () ∧
    (¬ Stops c t p → (ordered q s t n arms).run d q false t = .ok ()) := by
  obtain ⟨kind,pos⟩ := p
  cases kind <;> simp only [ordered,BodyLayout.ArmPlan.run] at ok
  case or => exact False.elim (single _ _ rfl)
  all_goals
    obtain ⟨_,pat,rest⟩ := splitRun ok
    obtain ⟨_,body,tail⟩ := splitRun rest
    rw [same] at pat
    refine ⟨pat,body,fun more => ?_⟩
    first
    | exact tail
    | exact False.elim (more trivial)
    | split at tail
      · rename_i cover
        simp [same] at cover
        exact False.elim (more cover)
      · exact tail

/-- Ordered retries spend one step per alternative expansion or
tested head. Do not require any suffix after an unconditional arm. -/
theorem queue (same : q.toCx = c)
    (child : ∀ k x, BodyLimits.Failure.expected d q k x = .ok () → AtTypeScan d c k x)
    (ok : (ordered q s t n arms).run d q false t = .ok ()) : QueueScan c t n arms := by
  induction n generalizing arms with
  | zero => rw [ordered,BodyLayout.ArmPlan.run] at ok; contradiction
  | succ n ih =>
    cases arms with
    | nil => exact .empty
    | cons row rest =>
      obtain ⟨p,e,sp⟩ := row
      by_cases alt : ∃ ps pos, p = .mk (.or ps) pos
      · obtain ⟨ps,pos,rfl⟩ := alt
        rw [ordered] at ok
        exact .expand (ih ok)
      have single := fun ps => not_exists.mp (not_exists.mp alt ps)
      obtain ⟨pat,body,tail⟩ := head same single ok
      exact .visit single pat (child _ _ body) fun more => ih (tail more)


/-- A successful flat prefix may stop on a refusal. Use the ordered
queue only when the actual probe returned a completed refusal. -/
theorem flatRows {k : Nat} {ks : List Check.Ctor} (same : q.toCx = c)
    (child : ∀ m x, BodyLimits.Failure.expected d q m x = .ok () → AtTypeScan d c m x)
    (nonempty : ks ≠ [])
    (ok : (flat q k arms (ordered q s t (k+1) arms) ks).run d q false t = .ok ()) :
    FlatScan c t k arms (ks.map fun row => (row.name,row.fields)) := by
  induction ks with
  | nil => exact False.elim (nonempty rfl)
  | cons row rest ih =>
    have agree := BodyStmt.MatchRhs.Probe.arm (q := q) (n := k) (arms := arms) (k := row)
    rw [same] at agree
    rw [flat] at ok
    cases found : probe q k arms row with
    | none =>
      rw [found] at agree ok
      obtain ⟨_,done,failed⟩ := agree
      exact .refuse failed done (queue same child ok)
    | some pair =>
      obtain ⟨tag,e⟩ := pair
      cases tag <;> rw [found] at agree ok
      case exhausted => contradiction
      case retry =>
        obtain ⟨_,done,failed⟩ := agree
        exact .refuse failed done (queue same child ok)
      case selected =>
        obtain ⟨_,pick⟩ := agree
        obtain ⟨_,seen,tail⟩ := splitRun ok
        cases rest with
        | nil => exact .last pick (child _ _ seen)
        | cons => exact .more pick (child _ _ seen) (ih (by simp) tail)

private theorem table :
    match c.ctorInfo t with
    | .ok cs => (BodyLimits.ctors c t).map (fun row => (row.name,row.fields)) = cs
    | .error _ => BodyLimits.ctors c t = [] := by
  cases t <;> try rfl
  case def_ i =>
    simp only [Cx.ctorInfo,BodyLimits.ctors]
    cases c.st.types[i]? with
    | none => rfl
    | some decl =>
      obtain ⟨_,kind⟩ := decl
      cases kind <;> rfl

theorem armsOfPlan {k : Nat} (same : q.toCx = c)
    (child : ∀ m x, BodyLimits.Failure.expected d q m x = .ok () → AtTypeScan d c m x)
    (ok : (BodyLayout.ArmPlan.plan q s false t (k+1) arms).run d q false t = .ok ()) :
    ArmScan c t k arms := by
  have rows := table (c := c) (t := t)
  unfold BodyLayout.ArmPlan.plan at ok
  rw [same] at ok
  cases replay : BodyLimits.replaySite c t arms <;> rw [replay] at ok
  case some => contradiction
  unfold ArmScan
  cases names : c.ctorInfo t with
  | error msg =>
    rw [names] at rows
    have empty : BodyLimits.ctors c t = [] := rows
    simp only [empty,List.isEmpty_nil,Bool.true_or,↓reduceIte] at ok
    exact queue same child ok
  | ok cs =>
    rw [names] at rows
    have eq : (BodyLimits.ctors c t).map (fun row => (row.name,row.fields)) = cs := rows
    subst cs
    cases known : flatNames c t arms with
    | false =>
      simp only [known,Bool.not_false,Bool.or_true,Bool.false_eq_true,↓reduceIte] at ok ⊢
      exact queue same child ok
    | true =>
      by_cases empty : BodyLimits.ctors c t = []
      · simp only [empty,List.isEmpty_nil,Bool.true_or,List.map_nil,↓reduceIte] at ok ⊢
        exact .empty (queue same child ok)
      have nonempty : (BodyLimits.ctors c t).isEmpty = false := by simpa using empty
      simp only [nonempty,known,Bool.not_true,Bool.false_or,Bool.false_eq_true,↓reduceIte] at ok ⊢
      exact flatRows same child empty ok


/-- Branch evidence comes from the parent value scan. There is no
independent assumption about which constructor stopped the scan. -/
theorem matchArms {k : Nat} {x : SExpr}
    (scan : BodyLimits.Scanned (d+1) c (k+2) (.value (.mk (.match_ x arms) s)))
    (plain : c.wantAtRec c.unit s = none) (read : BodyLimits.typed c x.sp = some t) :
    ArmScan c t k arms := by
  obtain ⟨q,same,job,child,_⟩ := BodyRecords.contextOf c
  have ok := (job _ _ _).mpr scan
  obtain ⟨_,_,rest⟩ := splitRun ok
  obtain ⟨_,_,passed⟩ := splitRun rest
  change BodyLimits.matching (BodyLimits.Failure.visit d) q (BodyLayout.valueBudget q (k+2) s)
    false x arms = .ok () at passed
  have cost : BodyLayout.valueBudget q (k+2) s = k+1 := by
    simp [BodyLayout.valueBudget,BodyLimits.Failure.charge,same,plain]
  rw [cost] at passed
  obtain ⟨_,_,got,plan⟩ := BodyLayout.ArmPlan.passed passed
  rw [same,read] at got
  cases got
  exact armsOfPlan same (fun _ _ => (child _ _ _).mp) plan

/-- Only the occurrence traversal remains for a complete scan trace. -/
theorem trace {st : Check.St} {rs : BodyLimits.RequestRoots st}
    (visits : ∀ {actual i b x w n}, VisitPath rs c actual i b x w n → VisitScan c n x) :
    ScanTrace rs c where
  visits := visits
  branches _ plain scan _ read := matchArms scan plain read


section Context
open BodyLimits BodyStmt
variable {e : SExpr}

/- The scanner starts before the translator binds its receiver or
locals. Normalize those fields only. In particular, keep the caller's
recording key, recursion stack and declaration source intact. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
theorem normalConvert (c : Cx) : conversion (scanCx c) s n = conversion c s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x y
    rw [conversion.eq_def (c := scanCx c), conversion.eq_def (c := c)]
    simp only [ih]

private theorem normalExplain (c : Cx) : explainLayout (scanCx c) s n = explainLayout c s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext seen x
    rw [explainLayout.eq_def (c := scanCx c),explainLayout.eq_def (c := c)]
    simp only [ih]
    rfl

theorem normalLayout (c : Cx) : layout (scanCx c) s = layout c s := by
  funext x
  unfold layout
  rw [normalExplain]
  rfl

theorem normalSite (c : Cx) : site (scanCx c) s = site c s := by
  unfold site
  simp only [normalLayout,normalConvert]
  rfl

theorem normalPattern (c : Cx) (b : Bool) :
    pattern (scanCx c) b n = pattern c b n := by
  induction n using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => funext t p; rw [pattern,pattern]; rfl
    | succ i =>
      funext t p
      cases p
      rw [pattern.eq_def (c := scanCx c), pattern.eq_def (c := c)]
      have less := fun x y => ih (i-x-y) (by omega)
      simp only [less]
      rfl

private theorem normalHead (n : Nat) :
    (fun c => Observation.head n (scanCx c)) = Observation.head n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext c e
    simp only [Observation.head.eq_def (n+1)]
    rw [← ih]
    rfl

private theorem normalObserve (n : Nat) :
    (fun c => observe n (scanCx c)) = observe n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext c env self e
    rw [observe_succ,observe_succ, ← ih]
    unfold Observation.step Observation.member
    rw [← normalHead n]
    rfl

theorem normalEnum (c : Cx) : enumeration (scanCx c) e = enumeration c e := by
  rw [enumeration_eq,enumeration_eq,← normalObserve 1000]
  rfl

private theorem normalBound (c : Cx) : boundValue (scanCx c) = boundValue c := by
  funext k
  unfold boundValue
  rw [← normalObserve 1000]
  rfl

end Context

end VisitScan
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
