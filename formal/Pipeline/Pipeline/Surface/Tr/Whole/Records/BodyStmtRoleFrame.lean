import Pipeline.Surface.Tr.Whole.Records.BodyStmtResolver
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingVisit

/-! F0019, #440. Observe pattern decisions through committed intervals.
Track ordinary and specialized keys separately until the read. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.RecordingFrame

variable {c : Cx} {sp pos : Span} {b m a z : St} {d : Nat} {x : SExpr}
  {v y : V} {w : Option Check.Ty} {t : Check.Ty} {role : Check.PatternRole}

def slot (c : Cx) (sp : Span) (s : St) := read { c with st := s } sp

abbrev Key := Option String × Nat × Nat × Nat

def address (b : St) (pos : Span) : Key :=
  (if b.inMono || b.synthetic then b.within else none,b.cur,pos.lo,pos.hi)

/-- The write must either miss the watched keys or find a prior
observation there. A specialized hit also masks any ordinary write. -/
def Safe (c : Cx) (sp : Span) (b : St) (pos : Span) : Prop :=
  b.record = true →
    (address b pos = (some c.key,c.unit,sp.lo,sp.hi) →
      (some c.key,c.unit,sp.lo,sp.hi) ∈ b.patternRoles) ∧
    (address b pos = (none,c.unit,sp.lo,sp.hi) → slot c sp b ≠ none)

def policy (c : Cx) (sp : Span) : Policy where
  checked f b := ∀ ⦃x z⦄, f.run b = .ok (x,z) →
    z.patternRoles = b.patternRoles ∨
    ∃ pos t role, Safe c sp b pos ∧ z.patternRoles = b.observePattern pos t role
  value _ _ _ _ _ := True

abbrev Interval (c : Cx) (sp : Span) := CommittedInterval (policy c sp)

private theorem keepKey {k : Key} (skip : b.record = true →
    address b pos = k → k ∈ b.patternRoles) :
    (b.observePattern pos t role).get? k = b.patternRoles.get? k := by
  cases flag : b.record with
  | false => simp [Check.St.observePattern,flag]
  | true =>
    simp only [Check.St.observePattern,flag,Bool.not_true,Bool.false_eq_true,↓reduceIte,
      Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew,beq_iff_eq]
    generalize hk : (if b.inMono || b.synthetic then b.within else none) = owner
    have no := skip flag
    unfold address at no
    rw [hk] at no
    split <;> grind

theorem Safe.write (ok : Safe c sp b pos) :
    slot c sp { b with patternRoles := b.observePattern pos t role } = slot c sp b := by
  cases old : slot c sp b with
  | some prior =>
    apply selected (pos := pos) (t := t) (role := role) old
    intro empty
    rw [keepKey (fun active => (ok active).1),empty]
  | none =>
    have base : b.record = true → address b pos = (none,c.unit,sp.lo,sp.hi) →
        (none,c.unit,sp.lo,sp.hi) ∈ b.patternRoles :=
      fun active key => False.elim ((ok active).2 key old)
    simp only [slot,read,keepKey (fun active => (ok active).1),keepKey base]
    exact old

set_option maxHeartbeats 1000000 in
private theorem innerRoles (body : (Check.exprBodyAt d x w).run b = .ok (v,m))
    (run : (Check.exprInnerAt (d+1) x w).run b = .ok (v,a)) :
    a.patternRoles = m.patternRoles := by
  rw [Check.exprInnerAt,StateT.run_bind,body,okBind] at run
  cases mono : m.inMono <;> cases syn : m.synthetic <;> cases flag : m.record
  all_goals
    repeat' first
      | simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
          pure_bind,Check.unit,mono,syn,flag,Bool.not_false,Bool.not_true,
          Bool.true_or,Bool.false_or,Bool.true_and,Bool.false_and,Bool.false_eq_true,↓reduceIte] at run
      | split at run
      | cases run
  all_goals rfl

private theorem expectedRoles (run : (Check.expectedV x v w).run a = .ok (y,z)) :
    z.patternRoles = a.patternRoles := by
  cases w with
  | none => cases run; rfl
  | some t =>
    have ok := (BodyExpr.expectedResult run).1 t rfl
    simp only [Check.expectedV,ok,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte] at run
    simp only [Check.expectTy,ok,↓reduceIte,pure_bind] at run
    split at run <;> split at run <;> (try split at run)
    all_goals try solve | cases run
    all_goals
      obtain ⟨_,_,get,final⟩ := bindRun run
      cases get
      repeat' first | cases final | split at final
    all_goals rfl

theorem preserves (c : Cx) (sp : Span) : RecordingFrame.Preserves (policy c sp) (slot c sp) where
  checked := by
    intro α f b z x run allow
    rcases allow run with same | ⟨pos,t,role,safe,write⟩
    · simp only [slot,read,same]
    · simpa only [slot,read,write] using safe.write (t := t) (role := role)
  value := by
    intro d b e w x a v z m visit stamp meet _
    simp only [slot,read,expectedRoles meet,innerRoles visit.body stamp]

theorem survives (steps : Interval c sp b z) :
    slot c sp z = slot c sp b := RecordingFrame.frame (preserves c sp) steps

theorem Safe.apart (apart : b.cur ≠ c.unit ∨ pos ≠ sp) : Safe c sp b pos := by
  intro _
  constructor <;> intro h <;> simp only [address,Prod.mk.injEq] at h <;>
    obtain ⟨_,unit,lo,hi⟩ := h <;> cases pos <;> cases sp <;> simp_all

theorem Safe.specialized (hit : (some c.key,c.unit,sp.lo,sp.hi) ∈ b.patternRoles) :
    Safe c sp b pos := by
  intro _
  refine ⟨fun _ => hit,fun _ => ?_⟩
  simp [slot,read,hit]

theorem unchanged {α : Type} {f : Check.M α} {y : α}
    (run : f.run b = .ok (y,z)) (same : z.patternRoles = b.patternRoles) :
    Interval c sp b z := by
  refine .checked run ?_
  intro x u h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (h.symm.trans run))
  exact .inl same

/-- Pair and membership checks can return immediately after the stamp.
Use the successful suffix itself as the committed interval. -/
theorem stampInterval (body : (Check.exprBodyAt d x w).run b = .ok (v,m))
    (run : (Check.exprInnerAt (d+1) x w).run b = .ok (v,a)) :
    Interval c sp m a := by
  have same := innerRoles body run
  rw [Check.exprInnerAt,StateT.run_bind,body,okBind] at run
  exact unchanged run same

theorem valueInterval (visit : BodyExpr.Trace d b x w v a y z)
    (body : Interval c sp b a) : Interval c sp b z :=
  RecordingFrame.complete visit body (fun _ _ => trivial)

theorem boolInterval {flag : Bool}
    (run : (Check.exprAt d (.mk (.bool flag) pos) w).run b = .ok (v,z)) :
    Interval c sp b z := by
  obtain ⟨i,raw,mid,_,visit⟩ := BodyExpr.traceExpr run
  apply valueInterval visit
  apply unchanged visit.body
  have body := visit.body
  cases i <;> rw [Check.exprBodyAt.eq_def] at body
  · contradiction
  · change Except.ok (ε := Check.Diag) (({ ty := .bool } : V),b) = .ok (raw,mid) at body
    cases body
    rfl

variable {p : _root_.Surface.Path} {n : Nat} {pat : Check.IPat}

theorem shortInterval (short : p.segments.length ≤ 1)
    (run : (Check.patternAt (d+2) (.mk (.path p) pos) t none).run b = .ok (pat,z))
    (safe : Safe c sp b pos) : Interval c sp b z := by
  refine .checked run ?_
  intro x u h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (h.symm.trans run))
  obtain ⟨r,_,written,_⟩ := shortWrite short h
  exact .inr ⟨pos,t,r,safe,written⟩

theorem vacant (before : Interval c sp (BodyEntry.recordingStart c.st) b) :
    slot c sp b = none := by
  rw [survives before]
  simp [slot,read,BodyEntry.recordingStart]

/-- Separate the two recording intervals at the actual binding.
A repeated decision may occur later without displacing this one. -/
theorem bindingOfIntervals (short : p.segments.length ≤ 1)
    (run : (Check.patternAt (d+2) (.mk (.path p) sp) t none).run b = .ok (.bind,z))
    (active : b.record = true) (unit : b.cur = c.unit) (owner : b.within = some c.key)
    (before : Interval c sp (BodyEntry.recordingStart c.st) b)
    (after : Interval c sp z c.st)
    (ok : BodyLimits.replayPattern c (n+1) t (.mk (.path p) sp) = none) :
    Lookups c (d+2) b (.mk (.path p) sp) t :=
  shortBinding short run active unit owner (vacant before) (survives after) ok

/-- A gap preserving the selected observation also preserves the
specialized key independently. The ordinary fallback can be masked. -/
def specific (c : Cx) (sp : Span) (s : St) :=
  s.patternRoles.get? (some c.key,c.unit,sp.lo,sp.hi)

theorem specificSurvives (steps : Interval c sp b z) :
    specific c sp z = specific c sp b := by
  refine RecordingFrame.frame (slot := specific c sp) ?_ steps
  constructor
  · intro α f b z x run allow
    rcases allow run with same | ⟨pos,t,role,safe,write⟩
    · simp only [specific,same]
    · unfold specific
      rw [write]
      exact keepKey (fun active => (safe active).1)
  · intro d b e w x a v z m visit stamp meet _
    simp only [specific,expectedRoles meet,innerRoles visit.body stamp]

/-- The first visit occupies its actual key. Rechecking the same
source after a gap cannot replace that observation, even if the
second probe now chooses a different role. -/
theorem repeatedShort {i : Nat} {u : Check.Ty} {other : Check.IPat}
    (short : p.segments.length ≤ 1)
    (initial : (Check.patternAt (d+2) (.mk (.path p) sp) t none).run b = .ok (pat,m))
    (active : b.record = true)
    (gap : Interval c sp m a) (same : address a sp = address b sp)
    (again : (Check.patternAt (i+2) (.mk (.path p) sp) u none).run a = .ok (other,z)) :
    Interval c sp m z := by
  obtain ⟨r,_,write,_⟩ := shortWrite short initial
  have hit : address b sp ∈ m.patternRoles := by
    rw [write]
    simp [Check.St.observePattern,active,address]
  refine .seq gap (shortInterval short again ?_)
  intro _
  rw [same,survives gap]
  constructor
  · intro key
    rw [key] at hit
    rw [Std.HashMap.mem_iff_isSome_getElem?,← Std.HashMap.get?_eq_getElem?] at hit ⊢
    change (specific c sp a).isSome = true
    rw [specificSurvives gap]
    exact hit
  · intro key
    rw [key] at hit
    simp [slot,read,hit]

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
