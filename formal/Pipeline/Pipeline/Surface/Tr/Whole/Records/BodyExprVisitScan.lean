import Pipeline.Surface.Tr.Whole.Records.BodyExprImmediate
import Pipeline.Surface.Tr.Whole.Records.BodyStmtFlatProbe
import Pipeline.Surface.Tr.Whole.Records.BodyRecordMatchScan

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


/-- Normalization commutes with a change of recording owner or unit.
The annotation source stays the one chosen by the scanner. -/
def outer (a : ScanCx) : ScanCx := { a with toCx := scanCx a.toCx }

private theorem normalBounds (v : ValueVisit) (stable : (fun a => v (outer a)) = v) (a : ScanCx) :
    rangeBounds v (outer a) s n = rangeBounds v a s n := by
  funext lo hi
  unfold rangeBounds
  rw [← stable]
  rfl

theorem normalSize (v : ValueVisit) (stable : (fun a => v (outer a)) = v) (a : ScanCx) :
    sizeOfDomain v (outer a) s n = sizeOfDomain v a s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext step ty
    simp only [sizeOfDomain.eq_def v _ _ (n+1),ih,normalBounds v stable,
      show (outer a).toCx = scanCx a.toCx from rfl,normalBound]
    rfl

private theorem normalClosed (c : Cx) : (scanCx c).closedValues = c.closedValues := by
  funext t
  induction t using Cx.closedValues.induct c <;> try rfl
  · assumption
  · rename_i t _ _ h
    cases t <;> first | rfl | exact False.elim (h _ rfl)

theorem normalDomains (v : ValueVisit) (stable : (fun a => v (outer a)) = v) (a : ScanCx) :
    domains v (outer a) n = domains v a n := by
  funext mode bs
  unfold domains
  simp only [normalSize v stable,show (outer a).toCx = scanCx a.toCx from rfl,
    normalLayout,normalPattern,normalEnum,normalClosed,congrFun stable a]
  rfl

private theorem normalReplay (c : Cx) :
    replayPattern (scanCx c) n = replayPattern c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext ty p
    cases p
    simp only [replayPattern.eq_def _ (n+1),ih]
    rfl

/-- Unfold only the private scanner helpers named in the proof. The
result is a definitional reduction, checked by the kernel. -/
local elab "scan_delta " "[" ids:ident+ "]" : tactic => do
  let names := ids.map fun id => Lean.mkPrivateNameCore
    `Pipeline.Surface.Tr.Whole.Records.BodyLimits
    (`Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits ++ id.getId)
  Lean.Elab.Tactic.deltaTarget names

theorem normalSequential (go : Visit) (stable : (fun a => go (outer a)) = go)
    (a : ScanCx) (step : Bool) (t : Check.Ty) :
    sequential go (outer a) s step t n = sequential go a s step t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext rows
    cases rows with
    | nil => rfl
    | cons row rest =>
      obtain ⟨⟨k,_⟩,_,_⟩ := row
      cases k <;> simp only [sequential,ih,show (outer a).toCx = scanCx a.toCx from rfl,normalPattern]
      all_goals
        scan_delta [atType]
        simp only [show (outer a).toCx = scanCx a.toCx from rfl,immediateCheck,normalSite]
        rw [← stable]
        rfl

theorem normalMatching (go : Visit) (stable : (fun a => go (outer a)) = go)
    (a : ScanCx) (step : Bool) :
    matching go (outer a) n step = matching go a n step := by
  funext x arms
  let root : ScanCx := { a with toCx := BodyRecords.ValueScan.scanCx a }
  have names (t : Check.Ty) : flatNames (scanCx a) t arms = flatNames a t arms :=
    (BodyRecords.scanFlatNames (sc := root) (c := scanCx a) rfl).symm.trans
      (BodyRecords.scanFlatNames (sc := root) rfl)
  unfold matching replaySite
  scan_delta [atType]
  simp only [normalSequential go stable,show (outer a).toCx = scanCx a.toCx from rfl,
    immediateCheck,normalSite,normalReplay,names]
  rw [← stable]
  rfl


/-- Refer to a scanner helper in a local congruence lemma without
exporting a new scanner API. -/
local elab "scanner% " id:ident : term =>
  return Lean.mkConst (Lean.mkPrivateNameCore
    `Pipeline.Surface.Tr.Whole.Records.BodyLimits
    (`Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits ++ id.getId))

section Step
variable {go : Visit} (stable : (fun a => go (outer a)) = go) (a : ScanCx)
include stable

private theorem normalExpected :
    (scanner% atType) go (outer a) = (scanner% atType) go a := by
  funext fuel e
  scan_delta [atType]
  simp only [immediateCheck,show (outer a).toCx = scanCx a.toCx from rfl,normalSite]
  rw [← stable]
  rfl

private theorem normalDest :
    (scanner% dest) go (outer a) = (scanner% dest) go a := by
  funext fuel t e
  scan_delta [dest]
  simp only [normalExpected stable,show (outer a).toCx = scanCx a.toCx from rfl,normalConvert]
  rfl

private theorem normalInvoke :
    (scanner% invoke) go (outer a) = (scanner% invoke) go a := by
  funext fuel pos key recv args
  scan_delta [invoke]
  simp only [normalDest stable,normalExpected stable,
    show (outer a).toCx = scanCx a.toCx from rfl,normalLayout]
  rw [← stable]
  rfl

private theorem normalPath :
    (scanner% pathValue) go (outer a) = (scanner% pathValue) go a := by
  funext k pos p
  scan_delta [pathValue]
  rw [← funext (normalDest stable)]
  rfl

private theorem normalRecord :
    (scanner% record) go (outer a) = (scanner% record) go a := by
  funext k pos p fs base
  scan_delta [record]
  simp only [normalDest stable,normalExpected stable,
    show (outer a).toCx = scanCx a.toCx from rfl,normalConvert]
  rfl

private theorem normalCall :
    (scanner% call) go (outer a) = (scanner% call) go a := by
  funext k e callee args
  scan_delta [call]
  simp only [normalExpected stable,normalInvoke stable,normalDest stable]
  rw [← stable]
  rfl

private theorem normalBinary :
    (scanner% binary) go (outer a) = (scanner% binary) go a := by
  funext k op x y
  scan_delta [binary]
  scan_delta [atBitSet]
  simp only [normalExpected stable,show (outer a).toCx = scanCx a.toCx from rfl,normalSite]
  rw [← stable]
  rfl

private theorem normalPicks :
    (scanner% picks) go (outer a) = (scanner% picks) go a := by
  funext k x y
  scan_delta [picks]
  simp only [normalExpected stable,show (outer a).toCx = scanCx a.toCx from rfl,normalEnum]
  rw [← stable]
  rfl

private theorem normalBlock :
    (scanner% block) go (outer a) = (scanner% block) go a := by
  funext k step b
  scan_delta [block]
  simp only [normalExpected stable,normalDest stable,normalPicks stable,
    show (outer a).toCx = scanCx a.toCx from rfl,normalPattern]
  rw [← stable]
  rfl

private theorem valuesStable :
    (fun q => (scanner% value) go (outer q)) = (scanner% value) go := by
  funext q k x
  exact congrFun (congrFun (congrFun stable q) k) _

private theorem normalAction :
    (scanner% action) go (outer a) = (scanner% action) go a := by
  funext k e
  scan_delta [action]
  simp only [normalExpected stable,normalInvoke stable,normalPicks stable,
    normalMatching go stable,normalDomains _ (valuesStable stable)]
  rw [← stable]
  rfl

private theorem normalExpr :
    (scanner% expression) go (outer a) = (scanner% expression) go a := by
  funext k e
  scan_delta [expression]
  simp only [normalExpected stable,normalInvoke stable,normalPath stable,normalRecord stable,
    normalCall stable,normalBinary stable,normalMatching go stable,normalDomains _ (valuesStable stable),
    show (outer a).toCx = scanCx a.toCx from rfl,normalSite]
  rw [← stable]
  rfl

end Step

theorem normalVisit (d : Nat) :
    (fun a => Failure.visit d (outer a)) = Failure.visit d := by
  induction d with
  | zero =>
    funext a n job
    cases job <;> rfl
  | succ d ih =>
    funext a n job
    cases job with
    | value e => exact congrFun (congrFun (normalExpr ih a) n) e
    | action e =>
      change (budget (outer a) e.sp n "action" >>= fun _ =>
        (scanner% action) (Failure.visit d) (outer a) (n-1) e) = _
      rw [normalAction ih]
      rfl
    | block step b =>
      obtain ⟨ss,e,s⟩ := b
      change (budget (outer a) s n "block" >>= fun _ =>
        (scanner% block) (Failure.visit d) (outer a) n step (.mk ss e s)) = _
      rw [normalBlock ih]
      rfl

theorem canonical {job : Job} :
    Scanned d (scanCx c) n job ↔ Scanned d c n job := by
  change Failure.visit d (outer ((scanner% callable) c)) n job = .ok () ↔ _
  rw [congrFun (normalVisit d) ((scanner% callable) c)]
  rfl

theorem canonicalExpected :
    AtTypeScan d (scanCx c) n e ↔ AtTypeScan d c n e := by
  change (scanner% atType) (Failure.visit d) (outer ((scanner% callable) c)) n e = .ok () ↔ _
  rw [normalExpected (normalVisit d)]
  rfl

/-- Both scan forms transport through pattern bindings and translator
temporaries. No equality of the local environments is required. -/
theorem move {cx : Cx} (same : scanCx cx = scanCx c)
    (seen : VisitScan c n e) : VisitScan cx n e := by
  cases seen with
  | value ok =>
    have pass := canonical.mpr ok
    rw [← same] at pass
    exact .value (canonical.mp pass)
  | expected ok lit =>
    have pass := canonicalExpected.mpr ok
    rw [← same] at pass
    exact .expected (canonicalExpected.mp pass) lit

namespace Growth
open BodyLimits

/-- A successful computation returns the same result with more fuel.
In particular a successful domain scan cannot change an empty-fold
decision or the computed size of a finite domain. -/
def Preserves {α : Type} (a b : Except Problem α) : Prop :=
  ∀ {v}, a = .ok v → b = .ok v

private theorem same {α : Type} (a : Except Problem α) : Preserves a a :=
  fun h => h

private theorem bind {α β : Type} {a b : Except Problem α} {f g : α → Except Problem β}
    (first : Preserves a b) (next : ∀ v, Preserves (f v) (g v)) :
    Preserves (a >>= f) (b >>= g) := by
  intro v ok
  obtain ⟨x,run,done⟩ := splitRun ok
  rw [first run]
  exact next x done

private theorem loop {α β : Type} {xs : List α} {init : β}
    {f g : α → β → Except Problem (ForInStep β)}
    (step : ∀ x b, Preserves (f x b) (g x b)) :
    Preserves (forIn xs init f) (forIn xs init g) := by
  induction xs generalizing init with
  | nil => exact same _
  | cons x xs ih =>
    rw [List.forIn_cons,List.forIn_cons]
    apply bind (step x init)
    intro r
    cases r
    · exact same _
    · exact ih

private theorem room {what m} (le : n ≤ m) :
    Preserves (budget c s n what) (budget c s m what) := by
  cases n with
  | zero => intro v ok; contradiction
  | succ n =>
    cases m with
    | zero => omega
    | succ m => exact same _

local macro "grow_step" : tactic =>
  `(tactic| first
    | with_reducible exact same _
    | with_reducible apply bind
    | with_reducible apply loop
    | (apply room; omega)
    | (with_reducible intro)
    | split)

theorem patternFuel {m b p} (le : n ≤ m) :
    Preserves (pattern c b n t p) (pattern c b m t p) := by
  induction n using Nat.strongRecOn generalizing m t p with
  | ind n ih =>
    cases n with
    | zero => intro v ok; rw [pattern] at ok; contradiction
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        obtain ⟨k,sp⟩ := p
        simp only [pattern.eq_def _ _ (n+1),pattern.eq_def _ _ (m+1)]
        repeat' first | (apply ih <;> omega) | grow_step

def Values (visit : ValueVisit) : Prop :=
  ∀ {a k l x}, k ≤ l → Preserves (visit a k x) (visit a l x)

variable {v : ValueVisit} {m : Nat}

theorem rangeFuel {lo hi} (child : Values v) (le : n ≤ m) :
    Preserves (rangeBounds v q s n lo hi) (rangeBounds v q s m lo hi) := by
  unfold rangeBounds
  repeat' first | (apply child; omega) | grow_step

theorem sizeFuel {step} (child : Values v) (le : n ≤ m) :
    Preserves (sizeOfDomain v q s n step t) (sizeOfDomain v q s m step t) := by
  induction n generalizing m step t with
  | zero => intro v ok; rw [sizeOfDomain] at ok; contradiction
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [sizeOfDomain.eq_def _ _ _ (n+1),sizeOfDomain.eq_def _ _ _ (m+1)]
      repeat' first | (apply ih; omega) | (apply rangeFuel (v := v) child; omega) | grow_step

private theorem discardSize {a b : Except Problem Nat} (h : Preserves a b) :
    Preserves (discard a) (discard b) := by
  cases a with
  | error => intro v ok; contradiction
  | ok x => rw [h rfl]; exact same _

theorem domainFuel {mode bs} (child : Values v) (le : n ≤ m) :
    Preserves (domains v q n mode bs) (domains v q m mode bs) := by
  unfold domains
  repeat' first
    | (apply child; omega)
    | apply discardSize
    | (apply sizeFuel (v := v) child <;> omega)
    | (apply patternFuel; omega)
    | grow_step

open BodyLayout.ArmPlan (armVisit run plan)
variable {step : Bool}

def Jobs (d : Nat) : Prop :=
  ∀ {a k l job}, k ≤ l → Preserves (Failure.visit d a k job) (Failure.visit d a l job)

theorem Jobs.expected (child : Jobs d) (le : n ≤ m) :
    Preserves (Failure.expected d q n e) (Failure.expected d q m e) := by
  cases n with
  | zero =>
    obtain ⟨_,no⟩ := Failure.expectedZero (d := d) (c := q) (e := e)
    rw [no]
    intro v ok; contradiction
  | succ n =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Failure.expectedSucc,Failure.expectedSucc]
      split
      · exact same _
      exact child (Nat.le_of_succ_le_succ le)

private theorem armFuel (child : Jobs d) (le : n ≤ m) :
    Preserves (armVisit d q step n e) (armVisit d q step m e) := by
  unfold armVisit
  split
  · exact child le
  exact child.expected le

theorem orderedFuel (child : Jobs d) (le : n ≤ m) :
    Preserves ((ordered q s t n arms).run d q step t)
      ((ordered q s t m arms).run d q step t) := by
  induction n generalizing m arms with
  | zero => rw [ordered,run]; intro v ok; contradiction
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have next := Nat.le_of_succ_le_succ le
      cases arms with
      | nil => rw [ordered,ordered]; apply same
      | cons a rest =>
        obtain ⟨⟨k,sp⟩,x,z⟩ := a
        cases k <;> simp only [ordered,run]
        all_goals repeat' first
          | (apply ih; exact next)
          | exact patternFuel next
          | exact armFuel child next
          | grow_step

/-- More fuel can only change a probe that stopped at exhaustion.
A refusal that triggers ordered matching remains a refusal. -/
private theorem probePatternFuel {name fields p} (le : n ≤ m) :
    (∃ z, probePattern name fields n p = some (.exhausted z)) ∨
      probePattern name fields n p = probePattern name fields m p := by
  induction n generalizing m p with
  | zero => exact .inl ⟨_,rfl⟩
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨k,sp⟩ := p
      cases k <;> try exact .inr rfl
      case or alts =>
        simp only [probePattern]
        induction alts with
        | nil => exact .inr rfl
        | cons a xs rest =>
          simp only [List.findSome?_cons]
          rcases ih (p := a) (Nat.le_of_succ_le_succ le) with ⟨z,spent⟩ | eq
          · rw [spent]; exact .inl ⟨_,rfl⟩
          rw [eq]
          cases probePattern name fields m a
          · exact rest
          · exact .inr rfl

theorem probeFuel {k} (le : n ≤ m) :
    (∃ z x, probe q n arms k = some (.exhausted z,x)) ∨
      probe q n arms k = probe q m arms k := by
  unfold probe
  induction arms with
  | nil => exact .inr rfl
  | cons a xs rest =>
    obtain ⟨p,e,sp⟩ := a
    simp only [List.findSome?_cons]
    rcases probePatternFuel (name := k.name) (fields := k.fields.map q.toCx.patternField)
      (p := p) le with ⟨z,spent⟩ | eq
    · rw [spent]; exact .inl ⟨_,_,rfl⟩
    rw [eq]
    cases probePattern k.name (k.fields.map q.toCx.patternField) m p
    · exact rest
    · exact .inr rfl

theorem flatFuel {a b : BodyLayout.ArmPlan} {ks}
    (child : Jobs d) (le : n ≤ m) (retry : Preserves (a.run d q step t) (b.run d q step t)) :
    Preserves ((flat q n arms a ks).run d q step t) ((flat q m arms b ks).run d q step t) := by
  induction ks with
  | nil => exact same _
  | cons k ks ih =>
    rw [flat,flat]
    rcases probeFuel (q := q) (arms := arms) (k := k) le with ⟨z,x,spent⟩ | eq
    · rw [spent]; intro v ok; contradiction
    rw [eq]
    cases probe q m arms k with
    | none => exact retry
    | some pair =>
      obtain ⟨result,e⟩ := pair
      cases result with
      | retry => exact retry
      | exhausted => exact same _
      | selected => exact bind (armFuel child le) (fun _ => ih)

theorem matchFuel (child : Jobs d) (le : n ≤ m) :
    Preserves (matching (Failure.visit d) q n step e arms)
      (matching (Failure.visit d) q m step e arms) := by
  rw [BodyLayout.ArmPlan.matchRun,BodyLayout.ArmPlan.matchRun]
  apply bind (child le)
  intro
  simp only [BodyLayout.ArmPlan.plan]
  repeat' first
    | (apply orderedFuel child; exact le)
    | (apply flatFuel child; first | omega | split <;> omega; apply orderedFuel child; exact le)
    | grow_step

theorem destFuel (child : Jobs d) (le : n ≤ m) :
    Preserves (Failure.destination d q n t e) (Failure.destination d q m t e) := by
  rw [Failure.destinationRun,Failure.destinationRun]
  repeat' first | (apply child.expected; omega) | grow_step

private theorem destEq :
    (scanner% dest) (Failure.visit d) = Failure.destination d := rfl

private theorem expectedEq :
    (scanner% atType) (Failure.visit d) = Failure.expected d := rfl

theorem pathFuel {p} (child : Jobs d) (le : n ≤ m) :
    Preserves ((scanner% pathValue) (Failure.visit d) q n s p)
      ((scanner% pathValue) (Failure.visit d) q m s p) := by
  scan_delta [pathValue]
  simp only [destEq]
  repeat' first | (apply destFuel child; omega) | grow_step

theorem recordFuel {p fs base} (child : Jobs d) (le : n ≤ m) :
    Preserves ((scanner% record) (Failure.visit d) q n s p fs base)
      ((scanner% record) (Failure.visit d) q m s p fs base) := by
  scan_delta [record]
  simp only [destEq,expectedEq]
  repeat' first | (apply destFuel child; omega) | (apply child.expected; omega) | grow_step

private theorem branch {α : Type} {p : Prop} [Decidable p] {a b x y : Except Problem α}
    (yes : Preserves a b) (no : Preserves x y) :
    Preserves (if p then a else x) (if p then b else y) := by
  split <;> assumption

private theorem stopped {α β : Type} {tag msg} {f : α → Except Problem β} {b} :
    Preserves (stop c s tag msg >>= f) b := by
  intro v h; contradiction

theorem invokeFuel {key recv args} (child : Jobs d) (le : n ≤ m) :
    Preserves ((scanner% invoke) (Failure.visit d) q n s key recv args)
      ((scanner% invoke) (Failure.visit d) q m s key recv args) := by
  scan_delta [invoke]
  scan_delta [value]
  simp only [destEq,expectedEq]
  repeat' first
    | with_reducible apply stopped
    | with_reducible apply branch
    | (apply child; omega)
    | (apply destFuel child; omega)
    | (apply child.expected; omega)
    | grow_step

theorem callFuel {callee args} (child : Jobs d) (le : n ≤ m) :
    Preserves ((scanner% call) (Failure.visit d) q n e callee args)
      ((scanner% call) (Failure.visit d) q m e callee args) := by
  scan_delta [call]
  scan_delta [value]
  simp only [destEq,expectedEq]
  repeat' first
    | with_reducible apply stopped
    | with_reducible apply branch
    | (apply child; omega)
    | (apply invokeFuel child; omega)
    | (apply destFuel child; omega)
    | (apply child.expected; omega)
    | grow_step

theorem picksFuel {x} (child : Jobs d) (le : n ≤ m) :
    Preserves ((scanner% picks) (Failure.visit d) q n e x)
      ((scanner% picks) (Failure.visit d) q m e x) := by
  scan_delta [picks]
  scan_delta [value]
  simp only [expectedEq]
  repeat' first | (apply child; omega) | (apply child.expected; omega) | grow_step

theorem binaryFuel {op x} (child : Jobs d) (le : n ≤ m) :
    Preserves ((scanner% binary) (Failure.visit d) q n op e x)
      ((scanner% binary) (Failure.visit d) q m op e x) := by
  scan_delta [binary]
  scan_delta [atBitSet]
  scan_delta [value]
  simp only [expectedEq]
  repeat' first
    | with_reducible apply branch
    | (apply child; omega)
    | (apply child.expected; omega)
    | grow_step

/-- A block scan threads residual fuel through its statements. Only
the residual is allowed to grow, not the selected child or its scope. -/
private def Advances (a b : Except Problem (ForInStep Nat)) : Prop :=
  ∀ {x}, a = .ok x → ∃ i j, x = .yield i ∧ b = .ok (.yield j) ∧ i ≤ j

private theorem advanceBind {α : Type} {a b : Except Problem α}
    {f g : α → Except Problem (ForInStep Nat)}
    (first : Preserves a b) (next : ∀ v, Advances (f v) (g v)) :
    Advances (a >>= f) (b >>= g) := by
  intro v ok
  obtain ⟨x,run,done⟩ := splitRun ok
  rw [first run]
  exact next x done

private theorem advanceBranch {p : Prop} [Decidable p] {a b x y}
    (yes : Advances a b) (no : Advances x y) :
    Advances (if p then a else x) (if p then b else y) := by
  split <;> assumption

private theorem advanceStop {α : Type} {tag msg} {f : α → Except Problem (ForInStep Nat)} {b} :
    Advances (stop c s tag msg >>= f) b := by
  intro v h; contradiction

private theorem advanceYield (le : n ≤ m) :
    Advances (pure (.yield n)) (pure (.yield m)) := by
  intro x h
  cases h
  exact ⟨_,_,rfl,rfl,le⟩

private theorem advanceLoop {xs : List Stmt} {f : Stmt → Nat → Except Problem (ForInStep Nat)}
    {finish : Nat → Result} (le : n ≤ m)
    (next : ∀ x i j, i ≤ j → Advances (f x i) (f x j))
    (last : ∀ i j, i ≤ j → Preserves (finish i) (finish j)) :
    Preserves (forIn xs n f >>= finish) (forIn xs m f >>= finish) := by
  induction xs generalizing n m with
  | nil => exact last _ _ le
  | cons x xs ih =>
    rw [List.forIn_cons,List.forIn_cons]
    intro v ok
    obtain ⟨_,loop,done⟩ := splitRun ok
    obtain ⟨_,head,tail⟩ := splitRun loop
    obtain ⟨i,j,rfl,more,lt⟩ := next x n m le head
    rw [more]
    apply ih lt
    change forIn xs i f = .ok _ at tail
    rw [tail]
    exact done

theorem blockFuel {b} (child : Jobs d) (le : n ≤ m) :
    Preserves ((scanner% block) (Failure.visit d) q n step b)
      ((scanner% block) (Failure.visit d) q m step b) := by
  cases b
  scan_delta [block]
  scan_delta [value]
  simp only [destEq,expectedEq]
  apply advanceLoop le
  · intro x i j lt
    cases x <;> cases step <;> simp only [Bool.false_eq_true,↓reduceIte]
    all_goals repeat' first
      | with_reducible apply advanceStop
      | with_reducible apply advanceBranch
      | with_reducible apply advanceBind
      | (apply advanceYield; omega)
      | with_reducible apply stopped
      | with_reducible apply branch
      | (apply child; omega)
      | (apply child.expected; omega)
      | (apply destFuel child; omega)
      | (apply picksFuel child; omega)
      | (apply patternFuel; omega)
      | grow_step
  · intro i j lt
    apply child
    omega

private theorem binderFuel {mode bs} (child : Jobs d) (le : n ≤ m) :
    Preserves (domains ((scanner% value) (Failure.visit d)) q n mode bs)
      (domains ((scanner% value) (Failure.visit d)) q m mode bs) := by
  intro result ok
  refine domainFuel (v := (scanner% value) (Failure.visit d)) ?_ le ok
  intro a k l x h
  exact child h

theorem actionFuel (child : Jobs d) (le : n ≤ m) :
    Preserves ((scanner% action) (Failure.visit d) q n e)
      ((scanner% action) (Failure.visit d) q m e) := by
  scan_delta [action]
  scan_delta [value]
  simp only [expectedEq]
  repeat' first
    | with_reducible apply stopped
    | with_reducible apply branch
    | (apply child; omega)
    | (apply child.expected; omega)
    | (apply binderFuel child; omega)
    | (apply invokeFuel child; omega)
    | (apply picksFuel child; omega)
    | (apply matchFuel child; omega)
    | grow_step

theorem expressionFuel (child : Jobs d) (le : n ≤ m) :
    Preserves ((scanner% expression) (Failure.visit d) q n e)
      ((scanner% expression) (Failure.visit d) q m e) := by
  scan_delta [expression]
  scan_delta [value]
  simp only [expectedEq]
  repeat' first
    | with_reducible apply stopped
    | with_reducible apply branch
    | (apply child; omega)
    | (apply child.expected; omega)
    | (apply binderFuel child; omega)
    | (apply invokeFuel child; omega)
    | (apply pathFuel child; omega)
    | (apply recordFuel child; omega)
    | (apply binaryFuel child; omega)
    | (apply callFuel child; omega)
    | (apply matchFuel child; omega)
    | grow_step

/-- Increase the translation allowance without changing the scanner's
recursion depth. This also covers visits beneath a set element. -/
theorem jobs (d : Nat) : Jobs d := by
  induction d with
  | zero =>
    intro a k l job _ v ok
    cases job <;> contradiction
  | succ d ih =>
    intro a k l job le
    cases job with
    | value e => exact expressionFuel ih le
    | action e =>
      change Preserves (budget a e.sp k "action" >>= fun _ =>
        (scanner% action) (Failure.visit d) a (k-1) e)
        (budget a e.sp l "action" >>= fun _ =>
        (scanner% action) (Failure.visit d) a (l-1) e)
      exact bind (room le) fun _ => actionFuel ih (by omega)
    | block step b =>
      obtain ⟨xs,x,sp⟩ := b
      change Preserves (budget a sp k "block" >>= fun _ =>
        (scanner% block) (Failure.visit d) a k step (.mk xs x sp))
        (budget a sp l "block" >>= fun _ =>
        (scanner% block) (Failure.visit d) a l step (.mk xs x sp))
      exact bind (room le) fun _ => blockFuel ih le

theorem expectedMore (le : n ≤ m) (ok : AtTypeScan d c n e) : AtTypeScan d c m e := by
  obtain ⟨a,_,_,child,_⟩ := BodyRecords.contextOf c
  exact (child _ _ _).mp (Jobs.expected (d := d) (jobs d) le ((child _ _ _).mpr ok))

end Growth

end Context


section Edges
open BodyLimits BodyStmt
variable {st b : Check.St} {rs : RequestRoots st} {x : SExpr}
  {w : Option Check.Ty} {i : Nat} {Γ : TypedTLA.TyEnv}

/-- Recover the actual value scan without assuming a trace for any
other path. An expected scan can skip only a signed or unsigned digit. -/
theorem composite (seen : VisitScan c n x) (other : ¬ ScanLiteral x.k) :
    ∃ j, Scanned (j+1) c n (.value x) := by
  suffices ∃ j, Scanned j c n (.value x) by
    obtain ⟨_|j,ok⟩ := this
    · contradiction
    exact ⟨_,ok⟩
  cases seen with
  | value ok => exact ⟨_,ok⟩
  | expected ok _ =>
    obtain ⟨q,same,job,child,_⟩ := BodyRecords.contextOf c
    have pass := (child _ _ _).mpr ok
    rw [Failure.expectedSucc,same] at pass
    split at pass
    · rename_i imm
      unfold Failure.immediate at imm
      split at imm <;> first | contradiction | (apply False.elim; apply other; rw [‹x.k = _›]; constructor)
    exact ⟨_,(job _ _ _).mp pass⟩

/-- A trAt visit with no shortcut has enough fuel for the value even
when the parent's child budget was expressed by truncated subtraction. -/
theorem regular (ok : AtTypeScan d c n x) (ordinary : Failure.immediate c x = false) :
    VisitScan c (n-1) x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (ScanTrace.atTypeRoom ok))
  obtain ⟨q,same,job,child,_⟩ := BodyRecords.contextOf c
  have pass := (child _ _ _).mpr ok
  rw [Failure.expectedSucc,same,ordinary] at pass
  exact .value ((job _ _ _).mp pass)

theorem returned (ordinary : Ordinary x)
    (ok : Scanned (d+1) (scanCx c) (n+1) (.action x))
    (miss : directValue x.k ≠ true → Failure.boundKey c x = none) :
    VisitScan c n x := by
  have pass := canonical.mp ok
  by_cases plain : directValue x.k = true
  · obtain ⟨_,_,seen⟩ := pass.stateValue plain
    exact .value seen
  obtain ⟨q,same,job,_,_⟩ := BodyRecords.contextOf c
  have scan := (job _ _ _).mpr pass
  have form : ∃ pos recv args, Failure.CallForm x pos recv args := by
    obtain ⟨kind,s⟩ := x
    cases kind <;> first | contradiction | exact False.elim (plain rfl) |
      exact ⟨_,_,_,.function⟩ | exact ⟨_,_,_,.method⟩
  obtain ⟨_,_,_,form⟩ := form
  rcases form.dispatch (c := q) (n := n) (d := d) with ⟨_,eq⟩ | ⟨_,_,_,bad⟩
  · rw [eq,same,miss plain] at scan
    exact .value ((job d n _).mp scan)
  rw [bad] at scan
  contradiction

theorem statementGuard {s ss tail}
    (selected : roots st = .ok rs)
    (site : StmtReached rs true (i+1) b (.require x s :: ss) tail (n+1) Γ c) :
    VisitScan c n x := by
  have enough := site.budget
  rw [List.length_cons] at enough
  exact .expected (canonicalExpected.mp (site.path.scanned selected site.scan).guard) (by omega)

private theorem rootBlock {r step source ss tail sp}
    (selected : roots st = .ok rs) (scan : BodyLimits.scan st = .ok ())
    (entry : BodyEntry.Entry rs step r b c source) (body : r.fn.body = .mk ss tail sp) :
    BlockScan (scanCx c) step (if step then 999 else 998) ss tail := by
  have same (cx : Cx) : scanCx (cx.bindState r.fn) = scanCx cx := by
    unfold Cx.bindState
    split <;> rfl
  have req := entry.requested
  cases step with
  | true =>
    rcases req with ⟨init,_,rfl⟩ | ⟨next,_,rfl⟩
    · exact scanBlock (step := true) selected scan (.inl init) body
    · rw [same]
      exact scanBlock (step := true) selected scan (.inr next) body
  | false =>
    obtain ⟨⟨_,p,hit,eq⟩,rfl⟩ := req
    rw [same]
    exact scanBlock (step := false) selected scan ⟨p,List.mem_of_getElem? hit,eq⟩ body

theorem root {r step source u}
    (selected : roots st = .ok rs) (scan : BodyLimits.scan st = .ok ())
    (entry : BodyEntry.Entry rs step r b c source)
    (pos : RootSite rs r b step i u x w n)
    (miss : step = true → (∃ sp, r.fn.body = .mk [] x sp) →
      (Check.actionCallAt i x).run b = .ok (none,u) →
      Ordinary x → directValue x.k ≠ true → Failure.boundKey c x = none) :
    VisitScan c n x := by
  cases pos with
  | predicate body =>
    exact .value ((canonical (d := 1000)).mp (rootBlock selected scan entry body).tail)
  | returned body ordinary probe =>
    exact returned (d := 999) ordinary (rootBlock selected scan entry body).tail
      (miss rfl ⟨_,body⟩ probe ordinary)
  | guard body =>
    exact .expected (canonicalExpected.mp (rootBlock selected scan entry body).guard) (fun _ => by decide)
  | firstLet body =>
    obtain ⟨_,ann,ok,_⟩ := (rootBlock selected scan entry body).ordinary (j := 997)
      (by simp) (by simp)
    cases ann
    exact .value ((canonical (d := 1000)).mp ok)


variable {a z : Check.St} {y : Check.V} {e : SExpr} {τ : TypedTLA.Ty}

/-- An expected scan that bypassed recursion would be a bit-vector
literal at exactly the saved layout. Use the checker interval here,
before any path budget is available. -/
theorem checkedChild (selected : roots st = .ok rs)
    (path : ValuePath rs c i b e w (n-1)) (enclosed : Enclosed rs c i b e w)
    (run : (Check.exprAt i e w).run b = .ok (y,z))
    (layout : Front.lay st Front.layDepth y.ty = some τ) (visit : ¬ BVLiteral τ e)
    (ok : AtTypeScan d c n e) : VisitScan c (n-1) e := by
  apply regular ok
  apply Bool.eq_false_iff.mpr
  intro imm
  obtain ⟨_,_,checked⟩ := path.checkedModel
  have read := enclosed.immediateLayout checked selected (path.facts selected).caller path.owner run layout
  obtain ⟨q,same,_,child,_⟩ := BodyRecords.contextOf c
  have pass := (child _ _ _).mpr ok
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (ScanTrace.atTypeRoom ok))
  rw [eq] at pass
  exact visit (immediateBits pass (by rw [same]; exact imm) (τ := τ) (by rw [same]; exact read)).1

theorem indexed {key}
    (seen : VisitScan c (n+1) (.mk (.index x key) s)) (plain : c.wantAtRec c.unit s = none) :
    VisitScan c n x ∧ ∃ j, AtTypeScan j c n key := by
  obtain ⟨j,scan⟩ := seen.composite (by intro lit; cases lit)
  obtain ⟨_,_,flow⟩ := splitRun scan
  obtain ⟨_,_,children⟩ := splitRun flow
  obtain ⟨_,base,arg⟩ := splitRun children
  have cost : n+1 - Failure.charge c s - 1 = n := by
    simp [Failure.charge,plain]
  change Scanned j c (n+1 - Failure.charge c s - 1) (.value x) at base
  change AtTypeScan j c (n+1 - Failure.charge c s - 1) key at arg
  rw [cost] at base arg
  exact ⟨.value base,j,arg⟩

theorem indexKey {k t key}
    (selected : roots st = .ok rs)
    (path : ValuePath rs c (i+3) b (.mk (.index x key) s) w (n+1))
    (seen : VisitScan c (n+1) (.mk (.index x key) s)) (plain : c.wantAtRec c.unit s = none)
    (base : (Check.exprAt i x none).run b = .ok (y,a))
    (dom : Domain t y.ty k) (layout : Front.lay st Front.layDepth k = some τ)
    (visit : ¬ BVLiteral τ key) : VisitScan c (n-1) key := by
  have enclosed := path.anchored.indexKey base dom
  obtain ⟨_,_,run⟩ := enclosed.checked
  obtain ⟨_,_,_,_,saved⟩ := traceExpr run
  obtain ⟨_,arg⟩ := (seen.indexed plain).2
  exact checkedChild selected (.indexKey path plain base dom layout visit)
    enclosed run (saved.expectedLayout.trans layout) visit arg

theorem scrutinee
    (seen : VisitScan c (n+1) (.mk (.match_ x arms) s)) (plain : c.wantAtRec c.unit s = none) :
    VisitScan c n x := by
  obtain ⟨j,scan⟩ := seen.composite (by intro lit; cases lit)
  obtain ⟨_,_,flow⟩ := splitRun scan
  obtain ⟨_,_,children⟩ := splitRun flow
  obtain ⟨_,base,_⟩ := splitRun children
  change Scanned j c (n+1 - Failure.charge c s - 1) (.value x) at base
  simp only [Failure.charge,plain,Option.isSome_none,Bool.false_eq_true,↓reduceIte,
    Nat.sub_zero,Nat.add_sub_cancel] at base
  exact .value base

/-- Empty sequence domains consume one step. The filter and the body
share the remaining budget, even though checking visits the filter first. -/
theorem seqScans {filter}
    (seen : VisitScan c (n+3) (.mk (.seqOf x [] filter) s))
    (plain : c.wantAtRec c.unit s = none) :
    ∃ j, AtTypeScan j c.deeper (n+1) x ∧
      ∀ e, filter = some e → AtTypeScan j c.deeper (n+1) e := by
  obtain ⟨j,scan⟩ := seen.composite (by intro lit; cases lit)
  obtain ⟨_,_,flow⟩ := splitRun scan
  obtain ⟨_,_,tail⟩ := splitRun flow
  simp only [_root_.Surface.Expr.k,List.isEmpty_nil,Bool.not_true,Bool.false_and,
    Bool.false_eq_true,↓reduceIte] at tail
  obtain ⟨_,reached,body⟩ := splitRun tail
  cases reached
  change ((budget c x.sp (n+3 - Failure.charge c s - 1 - 1) "expected type" >>= _) >>= _) =
    Except.ok () at body
  obtain ⟨_,check,rest⟩ := splitRun body
  have shift {e} (ok : AtTypeScan j c (n+3 - Failure.charge c s - 1 - 1) e) :
      AtTypeScan j c.deeper (n+1) e := by
    rw [show n+3 - Failure.charge c s - 1 - 1 = n+1 by simp [Failure.charge,plain]] at ok
    have pass := canonicalExpected.mpr ok
    rw [show scanCx c = scanCx c.deeper from rfl] at pass
    exact canonicalExpected.mp pass
  refine ⟨j,shift check,?_⟩
  rintro e rfl
  exact shift rest

theorem seqFilter (selected : roots st = .ok rs)
    (path : ValuePath rs c (i+3) b (.mk (.seqOf x [] (some e)) s) w (n+3))
    (seen : VisitScan c (n+3) (.mk (.seqOf x [] (some e)) s))
    (plain : c.wantAtRec c.unit s = none) (enter : Check.enter.run b = .ok ((),a)) :
    VisitScan c.deeper n e := by
  obtain ⟨_,_,arg⟩ := seen.seqScans plain
  have enclosed := path.anchored.seqFilter enter
  obtain ⟨_,_,run⟩ := enclosed.checked
  obtain ⟨_,_,_,_,saved⟩ := traceExpr run
  exact checkedChild selected (.seqFilter path plain enter) enclosed run
    (τ := .bool) (saved.expectedLayout.trans rfl) (by intro lit; cases lit) (arg e rfl)

theorem seqValue {filter u} (selected : roots st = .ok rs)
    (path : ValuePath rs c (i+3) b (.mk (.seqOf x [] filter) s) w (n+3))
    (seen : VisitScan c (n+3) (.mk (.seqOf x [] filter) s))
    (plain : c.wantAtRec c.unit s = none) (enter : Check.enter.run b = .ok ((),a))
    (guard : FilterRun i a filter u)
    (run : (Check.exprAt i x (seqWant w)).run u = .ok (y,z))
    (layout : Front.lay st Front.layDepth y.ty = some τ) (visit : ¬ BVLiteral τ x) :
    VisitScan c.deeper n x := by
  obtain ⟨_,arg,_⟩ := seen.seqScans plain
  exact checkedChild selected (.seqValue path plain enter guard run layout visit)
    (path.anchored.seqValue enter guard) run layout visit arg

theorem ifGuard {yes other hint} (selected : roots st = .ok rs)
    (path : ValuePath rs c (i+4) b (.mk (.if_ x yes (some other)) s) w (n+2))
    (seen : VisitScan c (n+2) (.mk (.if_ x yes (some other)) s))
    (plain : c.wantAtRec c.unit s = none)
    (start : IfPrefix i b w x yes other a hint)
    (run : (Check.exprAt i x (some .bool)).run a = .ok (y,z)) :
    VisitScan c n x := by
  obtain ⟨_,scan⟩ := seen.composite (by intro lit; cases lit)
  obtain ⟨_,_,branch⟩ := ScanTrace.valueBranches scan
  obtain ⟨_,_,_,_,saved⟩ := traceExpr run
  exact checkedChild selected (.ifGuard path plain start run)
    (path.anchored.ifGuard start run) run (τ := .bool) (saved.expectedLayout.trans rfl)
    (by intro lit; cases lit) (branch plain).guard

/-- The pattern environment can differ from the scrutinee's context.
Move the selected row's scan by caller agreement alone. -/
theorem arm {v t σ original u m hint cx j k r out}
    (selected : roots st = .ok rs)
    (path : ValuePath rs c (i+3) b (.mk (.match_ x arms) s) w (n+1))
    (plain : c.wantAtRec c.unit s = none)
    (child : (Check.exprAt i x none).run b = .ok (y,a))
    (schedule : ArmSchedule i arms y.ty s a w v z)
    (recorded : c.checkTy x.sp = .ok t) (input : Front.lay c.st Front.layDepth t = some σ)
    (row : RowAt i arms y.ty v.ty a w original e u m hint)
    (scope : ArmContext c t σ arms original e (k+1) cx)
    (scanned : SelectedArmScan j c k n e a m cx)
    (checked : (Check.exprAt i e hint).run m = .ok (r,out))
    (layout : Front.lay st Front.layDepth r.ty = some τ) (visit : ¬ BVLiteral τ e) :
    VisitScan cx k e := by
  have same : scanCx cx = scanCx c := by unfold scanCx; rw [scope.sameCaller]
  have pass := canonicalExpected.mpr scanned.seen
  rw [← same] at pass
  exact checkedChild (n := k+1) selected
    (.arm path plain child schedule recorded input row scope scanned checked layout visit)
    ((path.anchored.arm child row).scope scope.sameCaller) checked layout visit
    (canonicalExpected.mp pass)

private theorem tupleIndex {xs ws t m} (pos : Element i b xs ws n a e t m) :
    ∃ j, xs[j]? = some e ∧ m = n-1-j := by
  induction pos with
  | here => exact ⟨0,rfl,by omega⟩
  | later _ _ ih =>
    obtain ⟨j,found,cost⟩ := ih
    exact ⟨j+1,by simpa using found,by omega⟩

open BodyLayout (CollectionLiteral valueBudget)

theorem item {xs ws t m}
    (seen : VisitScan c (n+1) (.mk (.tuple xs) s))
    (plain : c.wantAtRec c.unit s = none)
    (pos : Element i b xs ws n a e t m) : VisitScan c m e := by
  obtain ⟨j,scan⟩ := seen.composite (by intro lit; cases lit)
  obtain ⟨k,found,cost⟩ := tupleIndex pos
  have row : (e,k) ∈ xs.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [found])
  obtain ⟨q,same,job,_,_⟩ := BodyRecords.contextOf c
  have pass := (job _ _ _).mpr scan
  have room : valueBudget q (n+1) s = n := by simp [valueBudget,Failure.charge,same,plain]
  refine .value ((job j _ _).mp ?_)
  rw [cost,← room]
  exact (CollectionLiteral.Entry.item (shape := .tuple) row).passes (d := j) pass

end Edges

end VisitScan
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
