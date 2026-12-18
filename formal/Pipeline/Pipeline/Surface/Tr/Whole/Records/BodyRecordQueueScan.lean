import Pipeline.Surface.Tr.Whole.Records.BodyRecordMatchScan
import Pipeline.Surface.Tr.Whole.Records.BodyRecordQueues
import Pipeline.Surface.Tr.Whole.Records.BodyRecordValueRead
import Pipeline.Surface.Tr.Whole.Records.BodyRecordValueTables

/-! F0019, #440. The ordered scan can stop after a wildcard or
a whole-value binder. The translator can only advance on an actual
conditional result, so it never skips past that stopping point. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open BodyLayout (ArmPlan PatternIssue PatternFields)
open BodyLimits (ScanCx)
open ValueScan (scanCx)

variable {pathFuel : Nat} {Φ : FnTyEnv} {σ : Ty} {input : Open Φ σ} {sc : ScanCx} {c cx : Cx}
  {t : Check.Ty} {s pos : Span} {k n : Nat} {xs queue rest : Arms} {p : Pattern} {body : SExpr}

private theorem conditionalCtor {path : Path} {r : PRes Φ}
    (hit : matchPat .testing k cx (.mk (.path path) pos) t σ input = .ok r)
    (test : r.isTrue = false) : (cx.lookupCtor t path).isNone = false := by
  cases found : cx.lookupCtor t path with
  | some => rfl
  | none =>
    cases k with
    | zero => rw [matchPat] at hit; contradiction
    | succ k =>
      simp only [matchPat,ctorOf,found,pure,Except.pure,Bind.bind,Except.bind] at hit
      split at hit <;> first | contradiction | cases hit; contradiction

private theorem orderedHead (sc : ScanCx) (s : Span) (t : Check.Ty) (k : Nat)
    (body : SExpr) (pos : Span) (rest : Arms) (single : ∀ ps z, p ≠ Pattern.mk (.or ps) z) :
    ∃ tail, ArmPlan.ordered sc s t (k+1) (.mk p body pos :: rest) =
      .test k p (.arm k body tail) := by
  obtain ⟨kind,z⟩ := p
  cases kind <;> first | exact False.elim (single _ _ rfl) | exact ⟨_,rfl⟩

private theorem orderedNext {r : PRes Φ} (s : Span) (body : SExpr) (pos : Span) (rest : Arms)
    (same : sc.toCx = scanCx cx) (single : ∀ ps z, p ≠ Pattern.mk (.or ps) z)
    (hit : matchPat .testing k cx p t σ input = .ok r) (test : r.isTrue = false) :
    ArmPlan.ordered sc s t (k+1) (.mk p body pos :: rest) =
      .test k p (.arm k body (ArmPlan.ordered sc s t k rest)) := by
  obtain ⟨kind,z⟩ := p
  cases kind <;> try rfl
  case or => exact False.elim (single _ _ rfl)
  case wild =>
    cases k <;> rw [matchPat] at hit
    · contradiction
    cases hit
    contradiction
  case path path =>
    have no : (sc.toCx.lookupCtor t path).isNone = false := by
      rw [same]
      exact conditionalCtor (cx := cx) hit test
    simp only [ArmPlan.ordered,no,Bool.and_false,Bool.false_eq_true,↓reduceIte]

/-- Expansion consumes fuel without a test. Moving to the next arm
requires a conditional translation of the current pattern. -/
private theorem QueueAt.lift (path : QueueAt cx t input n xs k queue)
    (same : sc.toCx = scanCx cx) (P : ArmPlan → Prop)
    (prior : ∀ m q e tail, P tail → P (.test m q (.arm m e tail)))
    (here : P (ArmPlan.ordered sc s t k queue)) :
    P (ArmPlan.ordered sc s t n xs) := by
  induction path with
  | start => exact here
  | expand _ ih => exact ih here
  | @next m q e z tail r _ single hit test ih =>
    apply ih
    rw [orderedNext s e z tail same single hit test]
    exact prior _ _ _ _ here

theorem QueueAt.reaches
    (path : QueueAt cx t input n xs (k+1) (.mk p body pos :: rest))
    (same : sc.toCx = scanCx cx) (single : ∀ ps z, p ≠ Pattern.mk (.or ps) z) :
    ArmPlan.Reaches (ArmPlan.ordered sc s t n xs) k body := by
  refine path.lift (s := s) same (fun a => ArmPlan.Reaches a k body)
    (fun _ _ _ _ more => .test (.arm more)) ?_
  obtain ⟨_,eq⟩ := orderedHead sc s t k body pos rest single
  rw [eq]
  exact .test .here

private theorem scannedFields {b : Bool} {kind : PatternKind} {pairs}
    (fs : PatternFields c b t kind k pairs) : PatternFields (scanCx c) b t kind k pairs := by
  cases fs with
  | bare found => exact .bare found
  | tuple => exact .tuple
  | positional found => exact .positional found
  | named found => exact .named found

private theorem scannedIssue {b : Bool} {loc reason}
    (why : PatternIssue c b k t p loc reason) : PatternIssue (scanCx c) b k t p loc reason := by
  induction why with
  | spent => exact .spent
  | bits => exact .bits
  | alternative => exact .alternative
  | binding binds => exact .binding binds
  | positional miss => exact .positional miss
  | named test miss => exact .named test miss
  | fields fs short => exact .fields (scannedFields fs) short
  | child fs hit _ ih => exact .child (scannedFields fs) hit ih

private theorem QueueAt.patternIssue {loc reason}
    (path : QueueAt cx t input n xs (k+1) (.mk p body pos :: rest))
    (source : sc.toCx = scanCx c) (same : sc.toCx = scanCx cx)
    (single : ∀ ps z, p ≠ Pattern.mk (.or ps) z)
    (why : PatternIssue c false k t p loc reason) :
    ArmPlan.Issue sc t (ArmPlan.ordered sc s t n xs) loc reason := by
  refine path.lift (s := s) same (fun a => ArmPlan.Issue sc t a loc reason)
    (fun _ _ _ _ more => .test (.arm more)) ?_
  obtain ⟨_,eq⟩ := orderedHead sc s t k body pos rest single
  rw [eq]
  exact .pattern (by rw [source]; exact scannedIssue why)

/-- An ordered scan includes the pattern at the actual queue head.
This holds even when the shared scanner has cleared the target locals. -/
theorem QueueAt.patternPassed {step : Bool} {depth}
    (path : QueueAt cx t input n xs (k+1) (.mk p body pos :: rest))
    (source : sc.toCx = scanCx c) (same : sc.toCx = scanCx cx)
    (single : ∀ ps z, p ≠ Pattern.mk (.or ps) z)
    (ok : (ArmPlan.ordered sc s t n xs).run depth sc step t = .ok ()) :
    BodyLimits.pattern c false k t p = .ok () := by
  cases test : BodyLimits.pattern c false k t p with
  | ok => rfl
  | error problem =>
    obtain ⟨loc,_,why⟩ := BodyLayout.patternFailure test
    exact False.elim ((path.patternIssue source same single why).rejects ok)

/-- Preserve the exact location and named limit of a failed pattern
or empty budget through earlier tests in the ordered plan. -/
theorem QueueLimit.issue {loc tag}
    (why : QueueLimit c s cx t input n xs loc tag)
    (source : sc.toCx = scanCx c) (same : sc.toCx = scanCx cx) :
    ArmPlan.Issue sc t (ArmPlan.ordered sc s t n xs) loc (.limit tag) := by
  cases why with
  | spent path =>
    exact path.lift (s := s) same (fun a => ArmPlan.Issue sc t a s (.limit .bodyFuel))
      (fun _ _ _ _ more => .test (.arm more)) .spent
  | pattern path single _ _ _ problemAt => exact path.patternIssue source same single problemAt

open _root_.Surface.Check (St V)
open BodyHistory
open BodyHistory.Index (extent Good)
open BodyStmt (Ready letEnv)

variable {Γ : TyEnv} {τ : Ty} {st b z u : St} {rs : BodyLimits.RequestRoots st}
  {d depth : Nat} {e : SExpr}

/-- Supply the ordered induction for a value match, including the
retry from a flat constructor. The child starts from the actual test's
bindings and the expected-type scan at the remaining budget. -/
theorem scannedValueQueue {caller : Cx} {mark} {want : Option Check.Ty} {raw result : V} {after : St}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) want raw z result after pathFuel Γ caller τ)
    (context : c = {caller with met := mark})
    (fits : n+1 ≤ pathFuel)
    (valid : Index.State (extent b) b) (expected : Good (extent b) want)
    (post : Pass.Tables z caller.st)
    (recorded : ∀ {v u}, (Check.exprAt d e none).run b = .ok (v,u) → v.ty = t)
    (layout : Front.lay c.st Front.layDepth t = some σ)
    (same : sc.toCx = scanCx c)
    (plan : (ArmPlan.ordered sc e.sp t n xs).run depth sc false t = .ok ())
    (child : ∀ {k p body pos rest r},
      QueueAt c.deeper t (fun _ => varAt (Φ := Φ) (c.temp "ms") σ)
        n xs (k+1) (.mk p body pos :: rest) →
      k < n → (∀ ps a, p ≠ Pattern.mk (.or ps) a) →
      BodyLimits.Failure.expected depth sc k body = .ok () →
      ValueBranch st d b e xs want t τ (.mk p body pos) →
      BodyLimits.pattern c false k t p = .ok () →
      matchPat .testing k c.deeper p t σ (fun _ => varAt (c.temp "ms") σ) = .ok (r : PRes Φ) →
      Ready r.lets (Γ.extend (c.temp "ms") σ) →
      ∃ a, trAt k Φ (letEnv r.lets (Γ.extend (c.temp "ms") σ)) r.cx τ body = .ok a) :
    OrderedInput Φ st d b e xs want t τ σ c n Γ := by
  rcases valueQueue (Φ := Φ) selected here context fits valid expected post recorded layout
      (fun path le single => child path le single ((path.reaches same single).passes plan))
      with inputs | ⟨_,_,why⟩
  · exact inputs
  exact False.elim ((why.issue same same).rejects plan)

private theorem noCtors (miss : c.ctorInfo t = .error "translator: not a variant") :
    BodyLimits.ctors c t = [] := by
  cases t <;> simp only [Cx.ctorInfo,BodyLimits.ctors] at miss ⊢ <;> try contradiction
  split
  · rename_i hit
    rw [hit] at miss
    contradiction
  · rfl

theorem orderedPlan {step : Bool} (same : sc.toCx = scanCx c)
    (clearRoles : BodyLimits.replaySite sc.toCx t xs = none)
    (skip : c.ctorInfo t = .error "translator: not a variant" ∨ flatNames c t xs = false) :
    ArmPlan.plan sc s step t n xs = ArmPlan.ordered sc s t n xs := by
  rcases skip with miss | binder
  · have empty : BodyLimits.ctors sc.toCx t = [] := by
      rw [same]
      exact noCtors (c := c) miss
    simp [ArmPlan.plan,clearRoles,empty]
  · simp [ArmPlan.plan,clearRoles,scanFlatNames same,binder]

variable {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}

/-- Both a direct ordered match and a retry call the action induction
with the bindings returned by matchPat in the scrutinee environment. -/
def OrderedStepChildren (Γ : TyEnv) (c : Cx) (alg : Alg Φ F) (out : Out Φ F)
    (d : Nat) (t state : Check.Ty) (u : St) (xs : Arms) (σ : Ty) (n : Nat) : Prop :=
  ∀ {sc : ScanCx}, sc.toCx = scanCx c → ∀ {k p body pos rest r},
    QueueAt c t (fun _ => varAt (Φ := Φ) c.matchVar σ) n xs (k+1) (.mk p body pos :: rest) →
    k < n → (∀ ps a, p ≠ Pattern.mk (.or ps) a) →
    BodyLimits.Failure.visit 999 sc k (.action body) = .ok () →
    Origin d t state u xs (.mk p body pos) →
    BodyLimits.pattern c false k t p = .ok () →
    matchPat .testing k c p t σ (fun _ => varAt c.matchVar σ) = .ok (r : PRes Φ) →
    Ready r.lets (Γ.extend c.matchVar σ) →
    ∃ a, trA k Φ (letEnv r.lets (Γ.extend c.matchVar σ)) r.cx F alg out body = .ok a

theorem scannedOrderedStepMatch {v : V}
    (selected : BodyLimits.roots st = .ok rs)
    (here : BodyStmt.ActionReached rs (d+1) rs.state b []
      (.mk (.match_ e xs) s) z (n+2) Γ c alg out)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (layout : Front.lay st Front.layDepth v.ty = some σ)
    {a : ScanCx} (same : a.toCx = scanCx c)
    (plan : (ArmPlan.plan a e.sp true v.ty n xs).run 999 a true v.ty = .ok ())
    {x : Tm Φ Γ σ} (term : tr n Φ Γ c e = .ok ⟨σ,x⟩)
    (ordered : c.ctorInfo v.ty = .error "translator: not a variant" ∨
      ∃ cs, c.ctorInfo v.ty = .ok cs ∧ flatNames c v.ty xs = false)
    (branches : OrderedStepChildren Γ c alg out d v.ty rs.state u xs σ n) :
    ∃ result, trA (n+2) Φ Γ c F alg out (.mk (.match_ e xs) s) = .ok result := by
  rw [orderedPlan same (scannedReplay plan) (ordered.imp_right fun ⟨_,_,skip⟩ => skip)] at plan
  rcases orderedStepMatch selected here expr layout term ordered
      (fun path le single => branches same path le single ((path.reaches same single).passes plan))
      with result | ⟨_,_,why⟩
  · exact result
  exact False.elim ((why.issue same same).rejects plan)

open Families.Matching (Constructor)

private theorem notVariant {msg : String} (miss : c.ctorInfo t = .error msg) :
    c.ctorInfo t = .error "translator: not a variant" := by
  cases t <;> simp only [Cx.ctorInfo] at miss ⊢ <;> try contradiction
  all_goals try rfl
  split
  · rename_i hit
    rw [hit] at miss
    contradiction
  · rfl

/-- Only a flat variant needs evidence of a refused probe. The checked
arm run and successful scanner together rule out probe exhaustion. -/
theorem stepOrderedScan {v : V}
    (selected : BodyLimits.roots st = .ok rs)
    (here : BodyStmt.ActionReached rs (d+1) rs.state b []
      (.mk (.match_ e xs) s) z (n+2) Γ c alg out)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (retry : ∀ {cs}, c.ctorInfo v.ty = .ok cs → flatNames c v.ty xs = true →
      ∃ pts msg, c.payloadTys v.ty = .ok pts ∧
        FirstRefusal (Γ.extend c.matchVar (Front.sumTy pts)) c alg out n xs pts cs msg) :
    ∃ a : ScanCx, a.toCx = scanCx c ∧
      BodyLimits.Failure.visit 999 a n (.value e) = .ok () ∧
      (ArmPlan.ordered a e.sp v.ty n xs).run 999 a true v.ty = .ok () := by
  obtain ⟨a,same,test,plan⟩ := stepMatchScan selected here.site (stepScrutineeRead selected here expr)
  refine ⟨a,same,test,?_⟩
  cases names : c.ctorInfo v.ty with
  | error _ => rwa [orderedPlan same (scannedReplay plan) (.inl (notVariant names))] at plan
  | ok cs =>
    cases flat : flatNames c v.ty xs with
    | false => rwa [orderedPlan same (scannedReplay plan) (.inr flat)] at plan
    | true =>
      obtain ⟨pts,msg,_,failed⟩ := retry names flat
      have known : a.toCx.ctorInfo v.ty = .ok cs := by rw [same]; exact names
      have direct : flatNames a.toCx v.ty xs = true := by rw [scanFlatNames same,flat]
      refine failed.scan same ?_ known direct plan
      rintro rfl
      obtain ⟨_,_,checked,runs⟩ := stepMatch selected here
      rw [expr] at checked
      cases checked
      obtain ⟨loc,spent⟩ := failed.spent runs
      have stop : StepSpent a n xs cs d v.ty rs.state u loc := by rw [same]; exact spent
      exact (stop.issue known direct (scannedReplay plan)).rejects plan

/-- The selected statement tail supplies the scrutinee and every
visited action scan. A spent probe or ordered queue would contradict
that same run, even if an earlier action has already translated. -/
theorem scannedStepMatch {v : V}
    (selected : BodyLimits.roots st = .ok rs)
    (here : BodyStmt.ActionReached rs (d+1) rs.state b []
      (.mk (.match_ e xs) s) z (n+2) Γ c alg out)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (child : ∀ {σ}, Front.lay st Front.layDepth v.ty = some σ →
      BodyLimits.site c e.sp = .ok () → ∀ {a : ScanCx}, a.toCx = scanCx c →
      BodyLimits.Failure.visit 999 a n (.value e) = .ok () →
      ∃ x : Tm Φ Γ σ, tr n Φ Γ c e = .ok ⟨σ,x⟩)
    (payload : ∀ {σ}, Front.lay st Front.layDepth v.ty = some σ →
      ∀ {a : ScanCx}, a.toCx = scanCx c →
      ∀ {cs}, c.ctorInfo v.ty = .ok cs → flatNames c v.ty xs = true →
      ∀ {ctor : Constructor} {i ts binds body p pos fuel},
      ProbeAt (ctorProbe c n xs) cs.zipIdx (ctor,i) →
      ctorProbe c n xs (ctor,i) = .ok (binds,body) →
      BodyLimits.Failure.visit 999 a n (.action body) = .ok () →
      Origin d v.ty rs.state u xs (.mk p body pos) →
      (∀ ps a, p ≠ Pattern.mk (.or ps) a) →
      fuel ≤ n → patBinds ctor.1 (ctor.2.map c.patternField) fuel p = some (.ok binds) →
      ctor.2.mapM (c.lay ·.ty) = .ok ts →
      BodyStmt.Guard.Layouts c (ctor.2.map (·.ty)) ts →
      let env := Γ.extend c.matchVar σ
      if binds.isEmpty then ∃ r, trA n Φ env c F alg out body = .ok r else
        let pair := fieldLets (Φ := Φ) c ts (generated "p") binds
        let branch := env.extend (generated "p") (Front.payloadTy ts)
        ∃ r, trA n Φ (letEnv pair.1 branch) pair.2 F alg out body = .ok r)
    (branches : ∀ {σ}, Front.lay st Front.layDepth v.ty = some σ →
      OrderedStepChildren Γ c alg out d v.ty rs.state u xs σ n) :
    ∃ result, trA (n+2) Φ Γ c F alg out (.mk (.match_ e xs) s) = .ok result := by
  have read := stepScrutineeRead selected here expr
  obtain ⟨a,same,test,plan⟩ := stepMatchScan selected here.site read
  obtain ⟨site,σ,layout⟩ := scannedSiteLayout same test read
  rw [here.site.finalState] at layout
  obtain ⟨x,term⟩ := child layout site same test
  cases names : c.ctorInfo v.ty with
  | error msg =>
    exact scannedOrderedStepMatch selected here expr layout same plan term
      (.inl (notVariant names)) (branches layout)
  | ok cs =>
    cases flat : flatNames c v.ty xs with
    | false =>
      exact scannedOrderedStepMatch selected here expr layout same plan term
        (.inr ⟨cs,names,flat⟩) (branches layout)
    | true =>
      have known : a.toCx.ctorInfo v.ty = .ok cs := by rw [same]; exact names
      have direct : flatNames a.toCx v.ty xs = true := by rw [scanFlatNames same,flat]
      have probe : ctorProbe a n xs = ctorProbe c n xs := by rw [same]; rfl
      rcases flatStepMatch selected here expr layout term names flat
          (fun path hit => payload layout same names flat path hit
            ((ProbeAt.stepReaches (sc := a) (by rw [probe]; exact path)
              known direct (scannedReplay plan) (by rw [probe]; exact hit)).passes plan))
          (fun _ failure paid => fun path le single => branches layout same path le single
            ((path.reaches same single).passes (failure.scan same paid known direct plan)))
          with result | ⟨_,_,_,failure,why⟩
      · exact result
      rcases why with ⟨_,loc,spent⟩ | ⟨paid,loc,tag,limit⟩
      · have stop : StepSpent a n xs cs d v.ty rs.state u loc := by rw [same]; exact spent
        exact False.elim ((stop.issue known direct (scannedReplay plan)).rejects plan)
      exact False.elim ((limit.issue same same).rejects (failure.scan same paid known direct plan))

def ArmAt (Φ : FnTyEnv) (τ : Ty) (Γ : TyEnv) (c : Cx) (k : Nat) (body : SExpr) : Prop :=
  ∃ y, trAt k Φ Γ c τ body = .ok y

/-- The constructor branch uses the context built from the fields
of the constructor selected by the probe. -/
def ValuePayloadChildren (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (st b : St) (d : Nat)
    (e : SExpr) (xs : Arms) (want : Option Check.Ty) (τ : Ty) (depth n : Nat)
    (goal : TyEnv → Cx → Nat → SExpr → Prop := ArmAt Φ τ) : Prop :=
  n-2 < n → ∀ {v u}, (Check.exprAt d e none).run b = .ok (v,u) →
    ∀ {a : ScanCx}, a.toCx = scanCx c →
    ∀ {cs pts}, c.ctorInfo v.ty = .ok cs → c.payloadTys v.ty = .ok pts →
    flatNames c v.ty xs = true → ∀ env ctor p rest binds body pat pos fuel ts,
    ValueChain c (n-2) xs Γ (cs.zip pts) env ((ctor,p)::rest) →
    ctorArm ctor.1 (ctor.2.map c.patternField) (n-2) xs = .ok (binds,body) →
    BodyLimits.Failure.expected (depth-1) a (n-2) body = .ok () →
    ValueBranch st d b e xs want v.ty τ (.mk pat body pos) → CheckedHead d v.ty pat →
    (∀ ps sp, pat ≠ Pattern.mk (.or ps) sp) →
    fuel ≤ n-2 → patBinds ctor.1 (ctor.2.map c.patternField) fuel pat = some (.ok binds) →
    ctor.2.mapM (c.lay ·.ty) = .ok ts → p = Front.payloadTy ts →
    BodyStmt.Guard.Layouts c (ctor.2.map (·.ty)) ts →
    let x := if binds.isEmpty then generated "ignore" else generated "p"
    let pair := fieldLets (Φ := Φ) c ts x binds
    goal (letEnv pair.1 (env.extend x p)) pair.2 (n-2) body

/-- The ordered branch uses the actual lets and context returned
by the pattern test, including on a retry. -/
def OrderedValueChildren (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (st b : St) (d : Nat)
    (e : SExpr) (xs : Arms) (want : Option Check.Ty) (τ : Ty) (depth n : Nat)
    (goal : TyEnv → Cx → Nat → SExpr → Prop := ArmAt Φ τ) : Prop :=
  ∀ {v u σ}, (Check.exprAt d e none).run b = .ok (v,u) →
    Front.lay c.st Front.layDepth v.ty = some σ →
    ∀ {a : ScanCx}, a.toCx = scanCx c → ∀ {k p body pos rest r},
    QueueAt c.deeper v.ty (fun _ => varAt (Φ := Φ) (c.temp "ms") σ)
      (n-1) xs (k+1) (.mk p body pos :: rest) →
    k < n-1 → (∀ ps z, p ≠ Pattern.mk (.or ps) z) →
    BodyLimits.Failure.expected (depth-1) a k body = .ok () →
    ValueBranch st d b e xs want v.ty τ (.mk p body pos) →
    BodyLimits.pattern c false k v.ty p = .ok () →
    matchPat .testing k c.deeper p v.ty σ (fun _ => varAt (c.temp "ms") σ) = .ok (r : PRes Φ) →
    Ready r.lets (Γ.extend (c.temp "ms") σ) →
    goal (letEnv r.lets (Γ.extend (c.temp "ms") σ)) r.cx k body

/-- The scrutinee induction follows the checker call before inference
reorders any arms. The selected visit supplies the recorded type.
The child receives a checked visit and translates at the scan budget.
The scanner and translator may have paid for a destination at a let. -/
theorem scannedValueMatch {caller : Cx} {mark fee} {want : Option Check.Ty} {raw result : V} {after : St}
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) want raw z result after pathFuel Γ caller τ)
    (entry : ValueEntry caller s mark fee) (context : c = {caller with met := mark})
    (fits : n+fee ≤ pathFuel)
    (scan : BodyLimits.Scanned depth (scanCx caller) (n+fee) (.value (.mk (.match_ e xs) s)))
    (child : n-1 < n → ∀ {i p m v u σ}, d = i+2 →
      Visit rs i b e none p m v u (pathFuel-(1+fee)) Γ c σ →
      BodyLimits.Scanned (depth-1) (scanCx c) (n-1) (.value e) →
      ∃ x : Tm Φ Γ σ, tr (n-1) Φ Γ c e = .ok ⟨σ,x⟩)
    (payload : ValuePayloadChildren Φ Γ c st b d e xs want τ depth n)
    (ordered : OrderedValueChildren Φ Γ c st b d e xs want τ depth n) :
    ∃ y, tr n Φ Γ c (.mk (.match_ e xs) s) = .ok ⟨τ,y⟩ := by
  obtain ⟨j,k,rfl,rfl,test⟩ := entry.matchStart scan
  obtain ⟨v,u,_,_,_,_,expr,_⟩ := valueMatch here
  obtain ⟨valid,expected⟩ := here.path.index selected
  have post := here.tables selected
  have target : c.tyAt s = .ok τ := by rw [context]; exact here.target selected trivial
  obtain ⟨original,i,p,m,σ,depth,sub⟩ := here.scrutinee selected entry (by omega) expr test
  have read : c.checkTy e.sp = .ok v.ty := by rw [context]; exact original
  have layout : Front.lay c.st Front.layDepth v.ty = some σ := by
    rw [context]
    change Front.lay caller.st Front.layDepth v.ty = some σ
    rw [here.finalState]
    exact sub.layout
  obtain ⟨x,term⟩ := child (by omega) depth (by rw [context]; exact sub) (by rw [context]; exact test)
  have recorded : ∀ {w y}, (Check.exprAt d e none).run b = .ok (w,y) → w.ty = v.ty := by
    intro w y other
    rw [expr] at other
    cases other
    rfl
  have queue : ∀ a : ScanCx, a.toCx = scanCx c →
      (ArmPlan.ordered a e.sp v.ty (k+1) xs).run j a false v.ty = .ok () →
      OrderedInput Φ st d b e xs want v.ty τ σ c (k+1) Γ :=
    fun _ same plan => scannedValueQueue selected here context (by omega) valid expected post recorded layout same
      plan (ordered expr layout same)
  cases names : c.ctorInfo v.ty with
  | error _ =>
    have miss := notVariant names
    obtain ⟨a,source,_,plan⟩ := entry.matchScan (k := k) scan original
    have same : a.toCx = scanCx c := by rw [context]; exact source
    rw [orderedPlan same (scannedReplay plan) (.inl miss)] at plan
    exact sequentialValue here recorded entry context target read term miss (queue a same plan)
  | ok cs =>
    exact scannedValueDispatch (fee := fee) here scan recorded entry context target read layout names
      (fun _ _ _ => ⟨x,term⟩) (fun _ same _ types => payload (by omega) expr same names types) queue

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
