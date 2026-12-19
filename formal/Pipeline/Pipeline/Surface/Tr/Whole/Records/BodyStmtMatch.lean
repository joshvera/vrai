import Pipeline.Surface.Tr.Whole.Records.BodyExprConversion
import Pipeline.Surface.Tr.Whole.Records.BodyStmtLocalPath
import Pipeline.Surface.Tr.Whole.Records.BodyStmtDefinition
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleCallables
import Pipeline.Surface.Tr.Whole.Records.BodyStmtFlatScope
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleLookup
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleNested
import Pipeline.Surface.Tr.Whole.Records.BodyStmtTagModel
import Pipeline.Surface.Tr.Whole.Records.BodyArmSlots
import Pipeline.Surface.Tr.Whole.Records.BodyLetSlot

/-! F0019, #440. A match initializer checks its scrutinee before
choosing an arm order. Retain each arm at its own checker input. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory
open BodyLimits (Scanned ScanCx)
open BodyLimits.Failure (visit charge)
open BodyLayout (InsideValue ValueRun)
open Front (lay layDepth)

variable {st b a z u m : St} {c : Cx} {Γ : TyEnv} {n d : Nat}
  {x y e : SExpr} {s : Span} {w : Option Check.Ty} {v raw : V} {σ : Ty}
  {arms : List _root_.Surface.Arm} {mark : Option (Nat × Nat × Nat)}

theorem StmtPath.checkerDepth {rs : BodyLimits.RequestRoots st} {tail step xs}
    (path : StmtPath rs tail step d b xs n Γ c) : d = checkDepth-1 := by
  induction path with
  | root => rfl
  | suffix _ _ _ ih => exact ih

theorem StmtPath.valid {rs : BodyLimits.RequestRoots st} {tail step xs} {g model}
    (history : BodyHistory.History g model st) (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs tail step d b xs n Γ c) : Index.State (Index.extent b) b := by
  induction path with
  | root entry _ =>
    obtain ⟨_,_,atBlock,_,_,_,enter,_⟩ := RhsSlots.selectedEntry history selected entry
    exact (Index.Safe.enter (Index.Extent.refl _) (Index.stateAt atBlock) enter).2.1
  | suffix _ head _ ih =>
    have pre := BodyLayout.TailSlot.Prefix.next head .here
    exact (pre.indices (r := .bool) ih (by checker_index)).1

theorem StmtPath.matchBounds {rs : BodyLimits.RequestRoots st} {tail step xs} {g model}
    (history : BodyHistory.History g model st) (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs tail step d b xs n Γ c) :
    c.unit < c.st.units.size ∧ n + 6 ≤ d := by
  induction path with
  | root entry _ =>
    obtain ⟨_,_,atBlock,_,_,_,_,final,unit,_⟩ := RhsSlots.selectedEntry history selected entry
    rw [final,unit]
    exact ⟨Pass.unitAt atBlock,by cases step <;> decide⟩
  | suffix _ _ move ih =>
    have same := moveCaller move
    refine ⟨?_,by omega⟩
    change (caller _).unit < (caller _).st.units.size
    rw [same]
    exact ih.1

def RhsIndices (b : St) (w : Option Check.Ty) :=
  Index.State (Index.extent b) b ∧ Index.Good (Index.extent b) w

theorem StmtReached.rhsIndices {rs : BodyLimits.RequestRoots st} {step p ann xs tail}
    (here : StmtReached rs step (if step then d+1 else d) b (.let_ p ann e s :: xs) tail n Γ c)
    (selected : BodyLimits.roots st = .ok rs)
    (start : BeforeRhs (p := p) step d b ann e w z) : RhsIndices z w := by
  obtain ⟨_,_,hc⟩ := here.checked
  obtain ⟨history⟩ := BodyHistory.checkedHistory hc
  have valid := here.path.valid history selected
  cases step with
  | false => exact BodyLayout.StatementSlot.inputStart valid start
  | true =>
    obtain ⟨_,_,ann,probe⟩ := start
    obtain ⟨pre,dest⟩ := BodyLayout.StatementSlot.inputStart valid ann
    obtain ⟨le,post,_⟩ := (Index.step d).actionCallAt _ (Index.Extent.refl _) pre probe
    exact ⟨post,Index.Bound.more le dest⟩

/-- A computed base extends the temporary environment before translating
the overrides. The statement path excludes the match slot at every depth. -/
structure MatchSpace (c : Cx) : Prop where
  tags : MatchRhs.Tags.Valid c.st
  unit : c.unit < c.st.units.size
  scope : BodyExpr.MatchScope c
  unused : ∀ a : Cx, a.temp "ms" ∉ c.live

theorem MatchSpace.deeper (space : MatchSpace c) : MatchSpace c.deeper := by
  have ms := space.unused c.deeper
  have h := space.scope
  refine ⟨space.tags,space.unit,⟨h.active,h.separate,h.spare.deeper,?_,?_,h.flat⟩,space.unused⟩
  · change c.self ≠ some (c.deeper.temp "ms")
    intro eq; exact ms (by simp [Cx.live,eq])
  · intro x mem; exact ms (by simp [Cx.live]; exact .inl ⟨x,mem⟩)

theorem StmtReached.matchScope {rs : BodyLimits.RequestRoots st} {step xs tail}
    (here : StmtReached rs step d b xs tail n Γ c) (tags : MatchRhs.Tags.Valid c.st)
    (unit : c.unit < c.st.units.size) : MatchSpace c := by
  obtain ⟨unused,flat⟩ := here.path.matchFresh
  have ms := unused c
  refine ⟨tags,unit,⟨here.frame.active,here.path.separate,here.path.spare,?_,?_,flat⟩,unused⟩
  · intro eq; exact ms (by simp [Cx.live,eq])
  · intro x mem; exact ms (by simp [Cx.live]; exact .inl ⟨x,mem⟩)

namespace MatchRhs

/-- Every source arm was checked, including arms visited before their
predecessors to obtain an expected type. Keep nested recordings too. -/
def ArmVisits (c : Cx) (b m : St) (x : SExpr) (s : Span) (arms : List _root_.Surface.Arm) : Prop :=
  ∀ {pat y pos}, _root_.Surface.Arm.mk pat y pos ∈ arms →
    ∃ a u i hint result,
      BodyLayout.Conditions.Window b m (.expr (.mk (.match_ x arms) s)) a u (.expr y) ∧
      (Check.exprAt i y hint).run a = .ok (result,u) ∧
      RhsIndices a hint ∧ ∀ {child last}, InsideValue a u y child last →
        TypeWrite.Survives c last child.sp

theorem visits {q : ScanCx} (eq : q.toCx = scanCx c)
    (run : (Check.exprAt (d+3) (.mk (.match_ x arms) s) w).run b = .ok (v,z))
    (body : (Check.exprBodyAt (d+1) (.mk (.match_ x arms) s) w).run b = .ok (raw,m))
    (frame : BodyExpr.Frame st b Γ c) (tables : RhsTables c b m)
    (valid : RhsIndices b w) (slots : RhsSlots c b z (.mk (.match_ x arms) s)) :
    ArmVisits c b m x s arms := by
  intro pat y pos hit
  obtain ⟨a,u,i,hint,result,part,expr,dest⟩ := BodyLayout.ValueArms.entered (c := q)
    body valid.1 valid.2 (by rw [eq]; exact frame.unit) (by rw [eq]; exact tables.during.toTables) hit
  refine ⟨a,u,i,hint,result,part,expr,⟨part.valid,dest⟩,?_⟩
  intro child last site
  obtain ⟨inside,proper⟩ := part.inside (x := child) (t := last) ⟨site.later,site.cost,site.protect⟩
  have full : ValueRun (d+1) b (.mk (.match_ x arms) s) w z := ⟨v,.inl run⟩
  exact slots trivial (BodyLayout.Operand.wrap full body
    ⟨inside.later,inside.cost,inside.protect⟩ (proper _ rfl))


open Families

/-- A recorded conversion revisits the same match with the outer
destination disabled. Child terms and both dispatch paths use that mark. -/
theorem translate {τ : Ty} {t : Check.Ty} {term : Tm .empty Γ σ}
    (skip : c.wantAtRec c.unit s = none ∨ c.met = some (c.unit,s.lo,s.hi))
    (result : c.tyAt s = .ok τ) (recorded : c.checkTy x.sp = .ok t)
    (child : tr (n+1) .empty Γ c x = .ok ⟨σ,term⟩)
    (plan : BodyExpr.ArmPlan .empty Γ c t τ n arms term) :
    ∃ r, tr (n+2) .empty Γ c (.mk (.match_ x arms) s) = .ok ⟨τ,r⟩ := by
  rcases skipMeeting skip with plain | ⟨_,eq,off⟩
  · exact plan.translate plain result recorded child
  cases plan with
  | @ordered _ _ msg absent branches =>
    obtain ⟨b,order⟩ := branches
    have finished : msg ≠ exhausted := by
      unfold Cx.ctorInfo at absent
      repeat' first | split at absent | contradiction | solve | cases absent; decide
    refine ⟨Tm.letIn (c.temp "ms") term b,?_⟩
    rw [tr,eq]
    simp only [off,Bool.false_eq_true,↓reduceIte,result,recorded,child,absent,Bind.bind,
      Except.bind,tryTranslation,finished,order.sound]
    rfl
  | @flat _ _ term names payloads aligned known covered =>
    obtain ⟨r,hit⟩ := Matching.flatArms known covered term
    refine ⟨r,?_⟩
    rw [tr,eq]
    simp only [off,result,recorded,child,names,payloads,Bind.bind,Except.bind,aligned,
      bne_self_eq_false,Bool.false_eq_true,↓reduceIte,STm.at,Tm.at?,Matching.sum,
      dite_eq_left rfl,pure,Except.pure,Tm.cast]
    erw [hit]
    rfl
  | @retry cs pts term names payloads aligned declined branches =>
    obtain ⟨b,order⟩ := branches
    have refusal : ∃ msg, msg ≠ exhausted ∧
        trArms (n+1) .empty Γ c t τ (generated "m") (generated "p") arms (cs.zip pts) term =
          .error msg := by
      rcases declined with skipped | fail
      · refine ⟨"translator: pattern requires ordered matching",by decide,?_⟩
        rw [trArms,skipped]
        rfl
      exact fail
    obtain ⟨_,finished,refused⟩ := refusal
    refine ⟨Tm.letIn (c.temp "ms") term b,?_⟩
    rw [tr,eq]
    simp only [off,result,recorded,child,names,payloads,Bind.bind,Except.bind,aligned,
      bne_self_eq_false,Bool.false_eq_true,↓reduceIte,STm.at,Tm.at?,Matching.sum,
      dite_eq_left rfl,pure,Except.pure,Tm.cast]
    erw [refused]
    simp only [tryTranslation,finished,↓reduceIte]
    erw [order.sound]


open BodyLayout.ArmPlan (ordered)
open BodyLimits (splitRun)

variable {scanDepth : Nat} {q : ScanCx} {t : Check.Ty} {τ : Ty}

/-- The path consumed by trArmsSeq. Expansion costs one step.
A later row requires an actual conditional test and translated body. -/
inductive HeadAt (Γ : TyEnv) (c : Cx) (t : Check.Ty) (σ τ : Ty)
    (p : _root_.Surface.Pattern) (e : SExpr) (k : Nat) :
    Nat → List _root_.Surface.Arm → Prop where
  | here {sp rest} : HeadAt Γ c t σ τ p e k (k+1) (.mk p e sp :: rest)
  | expand {j ps pos x sp rest} :
      HeadAt Γ c t σ τ p e k j (ps.map (_root_.Surface.Arm.mk · x sp) ++ rest) →
      HeadAt Γ c t σ τ p e k (j+1) (.mk (.mk (.or ps) pos) x sp :: rest)
  | next {j pat x sp rest} {r : PRes .empty} {b a}
      (single : ∀ ps pos, pat ≠ _root_.Surface.Pattern.mk (.or ps) pos)
      (test : matchPat .testing j c.deeper pat t σ (fun _ => varAt (c.temp "ms") σ) = .ok r)
      (body : Matching.Bound (fun Δ => trAt j .empty Δ r.cx τ x) r.lets
        (Γ.extend (c.temp "ms") σ) b)
      (cond : r.isTrue = false) (read : r.cond (Γ.extend (c.temp "ms") σ) = .ok a) :
      HeadAt Γ c t σ τ p e k j rest →
      HeadAt Γ c t σ τ p e k (j+1) (.mk pat x sp :: rest)

theorem HeadAt.route {p k} (atHead : HeadAt Γ c t σ τ p e k n arms) :
    ∃ original site, _root_.Surface.Arm.mk original e site ∈ arms ∧ Sibling.Route p k n original := by
  induction atHead with
  | here => exact ⟨_,_,List.mem_cons_self,.here⟩
  | expand _ ih =>
    obtain ⟨original,site,mem,trail⟩ := ih
    rcases List.mem_append.mp mem with hit | later
    · obtain ⟨_,inPs,eq⟩ := List.mem_map.mp hit
      cases eq
      exact ⟨_,_,List.mem_cons_self,.expand inPs trail⟩
    exact ⟨_,_,.tail _ later,.skip trail⟩
  | next _ _ _ _ _ _ ih =>
    obtain ⟨original,site,mem,trail⟩ := ih
    exact ⟨_,_,.tail _ mem,.skip trail⟩

theorem HeadAt.source {p k} (atHead : HeadAt Γ c t σ τ p e k n arms) :
    k < n ∧ BodyLayout.ArmPlan.SourceArm arms p e := by
  obtain ⟨_,_,mem,route⟩ := atHead.route
  exact ⟨route.source.1,_,_,mem,route.source.2⟩

/-- The scanner runs in the caller context. Translation keeps the
current locals, temporary depth, receiver and conversion marker. -/
def Heads (scanDepth : Nat) (q : ScanCx) (Γ : TyEnv) (c : Cx) (t : Check.Ty) (σ τ : Ty)
    (n : Nat) (arms : List _root_.Surface.Arm) : Prop :=
  ∀ {p e k}, HeadAt Γ c t σ τ p e k n arms →
    (∀ ps sp, p ≠ _root_.Surface.Pattern.mk (.or ps) sp) →
    BodyLimits.pattern q false k t p = .ok () →
    BodyLimits.Failure.expected scanDepth q k e = .ok () →
    ∃ r : PRes .empty, matchPat .testing k c.deeper p t σ (fun _ => varAt (c.temp "ms") σ) = .ok r ∧
      (∃ a, r.cond (Γ.extend (c.temp "ms") σ) = .ok a) ∧
      ∃ b, Matching.Bound (fun Δ => trAt k .empty Δ r.cx τ e) r.lets (Γ.extend (c.temp "ms") σ) b

/-- Only a reached, scanned head requests a child term.
The body sees the pattern's actual bindings and checker input. -/
def OrderedChildren (scanDepth : Nat) (q : ScanCx) (Γ : TyEnv) (c : Cx) (t : Check.Ty) (σ τ : Ty)
    (n : Nat) (arms : List _root_.Surface.Arm) (d : Nat) (a : St)
    (w : Option Check.Ty) (target : Check.Ty) : Prop :=
  ∀ {p e k}, HeadAt Γ c t σ τ p e k n arms →
    (∀ ps sp, p ≠ _root_.Surface.Pattern.mk (.or ps) sp) →
    BodyLimits.pattern q false k t p = .ok () →
    BodyLimits.Failure.expected scanDepth q k e = .ok () →
    ∀ {original site u z hint}, _root_.Surface.Arm.mk original e site ∈ arms →
      Sibling.Route p k n original →
      BodyExpr.RowAt d arms t target a w original e u z hint →
      RhsIndices z hint →
      ∀ {r : PRes .empty} {y m},
        matchPat .testing k c.deeper p t σ (fun _ => varAt (c.temp "ms") σ) = .ok r →
        BodyExpr.Frame c.st z (letEnv r.lets (Γ.extend (c.temp "ms") σ)) r.cx →
        (Check.exprAt d e hint).run z = .ok (y,m) → BodyExpr.LayoutEq y.ty target →
        ∃ b, trAt k .empty (letEnv r.lets (Γ.extend (c.temp "ms") σ)) r.cx τ e = .ok b

theorem orderedHeadsWith (same : q.toCx = scanCx { c with met := none })
    (fresh : BodyExpr.MatchScope c) (after : BodyExpr.Frame c.st a Γ c)
    (schedule : BodyExpr.ArmSchedule d arms t s a w raw m)
    (indices : RhsIndices a w) (typed : Index.Good (Index.extent a) t)
    (lookup : ∀ {leaf e k p site u z hint ip},
      _root_.Surface.Arm.mk p e site ∈ arms → Sibling.Route leaf k n p →
      BodyExpr.RowAt d arms t raw.ty a w p e u z hint → ArmIndices m t u z hint →
      (Check.patternAt d p t none).run u = .ok (ip,z) →
      Sibling.locals u = [] → u.cur = c.unit →
      BodyLimits.pattern q false k t leaf = .ok () →
      ∃ j b pat last, Sibling.header b = Sibling.header u ∧ Sibling.locals b = [] ∧
        (Check.patternAt j leaf t none).run b = .ok (pat,last) ∧
        Guard.Lookups q.toCx j b leaf t ∧ Sibling.Agrees last z)
    (layout : lay c.st layDepth t = some σ)
    (work : OrderedChildren scanDepth q Γ c t σ τ n arms d a w raw.ty) :
    Heads scanDepth q Γ c t σ τ n arms := by
  intro p e k reached single scan expected
  obtain ⟨original,site,mem,route⟩ := reached.route
  obtain ⟨u,z,hint,row,valid⟩ := checkedRow schedule indices.1 typed indices.2 (.refl m) mem
  have child := @work p e k reached single scan expected original site u z hint mem route row ⟨valid.body,valid.expected⟩
  obtain ⟨_,_,_,_,_,_,pre,_,entered⟩ := row.start
  have start := (after.transport pre.restore).entered entered
  obtain ⟨_,run⟩ := row.pattern
  have empty : Sibling.locals u = [] := by cases entered; rfl
  obtain ⟨j,b,pat,last,home,clearScope,test,look,agree⟩ :=
    lookup mem route row valid run empty start.unit scan
  obtain ⟨initial,exported⟩ := Sibling.installed run home clearScope empty
    ((Sibling.patternFrame test).1.trans (home.trans (Sibling.patternFrame run).1.symm)) agree
  let v : Open .empty σ := fun _ => varAt (c.temp "ms") σ
  obtain ⟨r,hit,ok⟩ := Guard.checked q.toCx j test look (c := c.deeper) (v := v)
    (by rw [same]; rfl) (by rw [same]; rfl) (by rw [same]; exact layout)
    (BodyExpr.msProtected c) Guard.variableRead scan
  have read : Γ.extend (c.temp "ms") σ (c.temp "ms") = some σ := by simp [TyEnv.extend]
  obtain ⟨post,_⟩ := ok.postAt (some u.body.scopes.tail)
    (initial.frame (start.matchScope (σ := σ) fresh))
    fresh.separate fresh.spare.deeper
  have out := exported.frame post
  obtain ⟨y,lastBody,run,aligned⟩ := row.body
  refine ⟨r,hit,ok.test read,BodyExpr.boundLets (ok.ready read) (child hit ?_ run aligned)⟩
  exact ⟨out.scope,ok.state.trans after.finalState,out.unit,out.owner,out.recording,
    row.mode.trans start.ordinary⟩

theorem orderedHeads (same : q.toCx = scanCx { c with met := none })
    (fresh : BodyExpr.MatchScope c) (after : BodyExpr.Frame c.st a Γ c)
    (schedule : BodyExpr.ArmSchedule d arms t s a w raw m)
    (indices : RhsIndices a w) (typed : Index.Good (Index.extent a) t)
    (later : Pass.Tables m c.st)
    (registry : Guard.Registry c.st) (unit : c.unit < c.st.units.size)
    (clear : c.st.opaqueTys = []) (depth : n ≤ d)
    (layout : lay c.st layDepth t = some σ)
    (work : OrderedChildren scanDepth q Γ c t σ τ n arms d a w raw.ty) :
    Heads scanDepth q Γ c t σ τ n arms := by
  refine orderedHeadsWith same fresh after schedule indices typed ?_ layout work
  intro leaf e k p site u z hint ip _ route _ valid run empty home scan
  exact route.checked (c := q.toCx) empty run depth valid.state valid.input
    (by rw [same]; exact home) (by rw [same]; exact valid.tables.trans later)
    (by rw [same]; exact registry) (by rw [same]; exact unit) (by rw [same]; exact clear) scan

private theorem tableAgreement (same : q.toCx = scanCx { c with met := none }) :
    match c.ctorInfo t with
    | .ok cs => Guard.rows (BodyLimits.ctors q t) = cs
    | .error _ => BodyLimits.ctors q t = [] := by
  rw [same]
  cases t <;> try rfl
  case def_ i =>
    simp only [Cx.ctorInfo,BodyLimits.ctors,scanCx,caller]
    cases c.st.types[i]? with
    | none => rfl
    | some decl =>
      obtain ⟨_,kind⟩ := decl
      cases kind <;> rfl

/-- Recursively translate the selected arm in its installed scope. -/
def FlatChildren (scanDepth : Nat) (q : ScanCx) (Γ : TyEnv) (c : Cx) (t : Check.Ty) (τ : Ty)
    (n : Nat) (arms : List _root_.Surface.Arm) (d : Nat) (a : St)
    (w : Option Check.Ty) (target : Check.Ty) : Prop :=
  ∀ {Δ} {k : Check.Ctor} {rest ts binds e}, FlatAt Γ c τ n arms (BodyLimits.ctors q t) Δ (k::rest) →
    k.fields.mapM (c.lay ·.ty) = .ok ts →
    ctorArm k.name (k.fields.map c.patternField) n arms = .ok (binds,e) →
    BodyLimits.Failure.expected scanDepth q n e = .ok () →
    ∀ {p site u z hint}, _root_.Surface.Arm.mk p e site ∈ arms →
      patBinds k.name (k.fields.map c.patternField) n p = some (.ok binds) →
      BodyExpr.RowAt d arms t target a w p e u z hint → RhsIndices z hint →
      let role := if binds.isEmpty then "ignore" else "p"
      let pair := fieldLets (Φ := .empty) c ts (generated role) binds
      let env := letEnv pair.1 (Δ.extend (generated role) (Front.tupTy ts))
      ∀ {y last}, BodyExpr.Frame c.st z env pair.2 →
        (Check.exprAt d e hint).run z = .ok (y,last) → BodyExpr.LayoutEq y.ty target →
        ∃ b, trAt n .empty env pair.2 τ e = .ok b

theorem FlatAt.member {Δ k rest cs}
    (reached : FlatAt Γ c τ n arms (BodyLimits.ctors q t) Δ (k::rest))
    (same : q.toCx = scanCx { c with met := none }) (table : c.ctorInfo t = .ok cs) :
    (k.name,k.fields) ∈ cs := by
  have rows := tableAgreement (t := t) same
  rw [table] at rows
  rw [← show Guard.rows (BodyLimits.ctors q t) = cs from rows]
  exact List.mem_map.mpr ⟨k,reached.source.2 _ List.mem_cons_self,rfl⟩

theorem FlatChildren.install {Δ k rest ts binds p loc hint target}
    (work : FlatChildren scanDepth q Γ c t τ n arms d a w target)
    (fresh : BodyExpr.MatchScope c) (after : BodyExpr.Frame c.st a Γ c)
    (reached : FlatAt Γ c τ n arms (BodyLimits.ctors q t) Δ (k::rest))
    (fields : k.fields.mapM (c.lay ·.ty) = .ok ts)
    (pick : ctorArm k.name (k.fields.map c.patternField) n arms = .ok (binds,e))
    (scan : BodyLimits.Failure.expected scanDepth q n e = .ok ())
    (mem : _root_.Surface.Arm.mk p e loc ∈ arms)
    (found : patBinds k.name (k.fields.map c.patternField) n p = some (.ok binds))
    (row : BodyExpr.RowAt d arms t target a w p e u z hint)
    (valid : RhsIndices z hint)
    (writes : BodyExpr.FieldWrites k.fields binds u m) (exported : BodyExpr.Exports m z) :
    let x := if binds.isEmpty then generated "ignore" else generated "p"
    let pair := fieldLets (Φ := .empty) c ts x binds
    ∃ b, trAt n .empty (letEnv pair.1 (Δ.extend x (Front.tupTy ts))) pair.2 τ e = .ok b := by
  obtain ⟨_,_,_,_,_,_,pre,_,entered⟩ := row.start
  have opened := (after.transport pre.restore).entered entered
  let role := if binds.isEmpty then "ignore" else "p"
  have kind : role = "ignore" ∨ role = "p" := by unfold role; split <;> simp
  have held := opened.held fresh (reached.source.1.keep fresh role kind (Front.tupTy ts))
  have read : Δ.extend (generated role) (Front.tupTy ts) (generated role) =
      some (Front.tupTy ts) := by simp [TyEnv.extend]
  obtain ⟨_,installed,same⟩ := writes.install (Φ := .empty) fields held fresh.separate read
  have post := exported.frame installed
  obtain ⟨_,_,run,layout⟩ := row.body
  dsimp only
  rw [show (if binds.isEmpty then generated "ignore" else generated "p") = generated role by
    unfold role; split <;> rfl]
  exact work reached fields pick scan mem found row valid
    ⟨post.scope,same,post.unit,post.owner,post.recording,
      row.mode.trans opened.ordinary⟩ run layout

theorem flatHeads {cs} (tags : Tags.Valid c.st) (same : q.toCx = scanCx { c with met := none })
    (table : c.ctorInfo t = .ok cs) (fresh : BodyExpr.MatchScope c) (after : BodyExpr.Frame c.st a Γ c)
    (schedule : BodyExpr.ArmSchedule d arms t s a w raw m)
    (indices : RhsIndices a w) (typed : Index.Good (Index.extent a) t)
    (later : Pass.Tables m c.st)
    (registry : Guard.Registry c.st) (unit : c.unit < c.st.units.size)
    (clear : c.st.opaqueTys = []) (depth : n+2 ≤ d) (known : flatNames c t arms = true)
    (work : FlatChildren scanDepth q Γ c t τ n arms d a w raw.ty) :
    FlatBodies scanDepth q Γ c τ n arms (BodyLimits.ctors q t) := by
  intro Δ k rest ts binds e reached fields pick scan
  obtain ⟨p,site,mem,found⟩ := BodyExpr.pickedArm pick
  obtain ⟨u,z,hint,row,valid⟩ := checkedRow schedule indices.1 typed indices.2 later mem
  obtain ⟨_,_,_,_,_,_,pre,_,entered⟩ := row.start
  have opened := (after.transport pre.restore).entered entered
  obtain ⟨_,run⟩ := row.pattern
  have flat : flatPattern c t p = true := List.all_eq_true.mp known _ mem
  have empty : Sibling.locals u = [] := by cases entered; rfl
  have member := reached.member same table
  obtain ⟨_,writes,exported⟩ := flatWrites flat found run depth empty valid.state valid.input
    opened.unit valid.tables registry unit clear (tags.names t) table member
  exact work.install fresh after reached fields pick scan mem found row ⟨valid.body,valid.expected⟩ writes exported

private theorem headScan {p : _root_.Surface.Pattern} {sp}
    (same : q.toCx = scanCx { c with met := none })
    (single : ∀ ps pos, p ≠ .mk (.or ps) pos)
    (ok : (ordered q s t (n+1) (.mk p e sp :: arms)).run scanDepth q false t = .ok ()) :
    BodyLimits.pattern q false n t p = .ok () ∧
    BodyLimits.Failure.expected scanDepth q n e = .ok () ∧
    (¬ BodyExpr.Stops c t p → (ordered q s t n arms).run scanDepth q false t = .ok ()) := by
  obtain ⟨kind,pos⟩ := p
  cases kind <;> simp only [ordered,BodyLayout.ArmPlan.run] at ok
  case or => exact False.elim (single _ _ rfl)
  all_goals
    obtain ⟨_,pat,rest⟩ := splitRun ok
    obtain ⟨_,body,tail⟩ := splitRun rest
    refine ⟨pat,body,fun more => ?_⟩
    first
    | exact tail
    | exact False.elim (more trivial)
    | split at tail
      · rename_i cover
        simp [same] at cover
        exact False.elim (more cover)
      · exact tail

theorem orderedArms (same : q.toCx = scanCx { c with met := none })
    (ok : (ordered q s t n arms).run scanDepth q false t = .ok ())
    (heads : Heads scanDepth q Γ c t σ τ n arms) : BodyExpr.OrderedArms .empty Γ c t σ τ n arms := by
  induction n generalizing arms with
  | zero => rw [ordered,BodyLayout.ArmPlan.run] at ok; contradiction
  | succ n ih =>
    cases arms with
    | nil => exact ⟨_,.empty⟩
    | cons row rest =>
      obtain ⟨p,e,sp⟩ := row
      by_cases alt : ∃ ps pos, p = .mk (.or ps) pos
      · obtain ⟨ps,pos,rfl⟩ := alt
        rw [ordered] at ok
        refine Exists.elim (ih ok ?_) (fun _ h => ⟨_,.alternatives h⟩)
        exact fun reached => heads (.expand reached)
      have single := not_exists.mp alt
      have one := fun ps => not_exists.mp (single ps)
      obtain ⟨pat,body,later⟩ := headScan same one ok
      obtain ⟨r,test,⟨_,read⟩,_,bound⟩ := heads .here one pat body
      cases cond : r.isTrue with
      | true => exact ⟨_,.stop one test bound cond⟩
      | false =>
        have more := fun stop => Bool.false_ne_true (cond.symm.trans (BodyExpr.Stops.always stop test))
        refine Exists.elim (ih (later more) ?_) (fun _ h => ⟨_,.test one test bound cond read h⟩)
        exact fun reached => heads (.next one test bound cond read reached)

private theorem flatAgreement (same : q.toCx = scanCx { c with met := none }) :
    flatNames q.toCx t arms = flatNames c t arms := by
  rw [same]
  let a := scanCx { c with met := none }
  have agrees (p : _root_.Surface.Pattern) : flatPattern a t p = flatPattern c t p := by
    induction p using flatPattern.induct (motive_2 := fun ps => flatAlts a t ps = flatAlts c t ps)
    all_goals simp_all only [flatPattern,flatAlts] <;> rfl
  unfold flatNames
  induction arms with
  | nil => rfl
  | cons arm rest ih =>
    obtain ⟨p,_,_⟩ := arm
    simp only [List.all_cons,ih]
    rw [agrees p]

/-- An independently affordable ordered scan does not establish that
translation reached it. Record the dispatch decision for this term. -/
inductive UsesOrdered (Γ : TyEnv) (c : Cx) (t : Check.Ty) (τ : Ty) (n : Nat)
    (arms : List _root_.Surface.Arm) : {σ : Ty} → Tm .empty Γ σ → Prop where
  | absent {σ : Ty} {term : Tm .empty Γ σ} {msg} (names : c.ctorInfo t = .error msg) :
      UsesOrdered Γ c t τ n arms term
  | declined {cs : List Matching.Constructor} {pts : List Ty} {term : Tm .empty Γ (Matching.sum (cs.zip pts))}
      (names : c.ctorInfo t = .ok cs) (payload : c.payloadTys t = .ok pts)
      (refusal : flatNames c t arms = false ∨ ∃ msg, msg ≠ exhausted ∧
        trArms (n+1) .empty Γ c t τ (generated "m") (generated "p") arms (cs.zip pts) term =
          .error msg) : UsesOrdered Γ c t τ n arms term

theorem UsesOrdered.excludesCovered {cs pts} {term : Tm .empty Γ σ}
    (use : UsesOrdered Γ c t τ n arms term)
    (names : c.ctorInfo t = .ok cs) (read : c.payloadTys t = .ok pts)
    (known : flatNames c t arms = true) :
    ¬ Matching.Covered .empty c τ n arms Γ (cs.zip pts) := by
  intro covered
  cases use with
  | absent miss => rw [names] at miss; contradiction
  | @declined _ _ x found payload refusal =>
    cases Except.ok.inj (found.symm.trans names)
    cases Except.ok.inj (payload.symm.trans read)
    rcases refusal with off | ⟨msg,_,error⟩
    · rw [known] at off; contradiction
    obtain ⟨_,success⟩ := Matching.flatArms known covered x
    rw [success] at error
    contradiction

/-- Ordered arms require only the scanned pattern and its scoped body.
Flat arms require the bodies at the selected payload projections. -/
def Branches (scanDepth : Nat) (q : ScanCx) (Γ : TyEnv) (c : Cx) (t : Check.Ty) (τ : Ty)
    (k : Nat) (arms : List _root_.Surface.Arm) (s : Span) (term : Tm .empty Γ σ)
    (onRetry onFlat : Prop) : Prop :=
  let retry := ordered q s t (k+1) arms
  (UsesOrdered Γ c t τ k arms term → retry.run scanDepth q false t = .ok () → onRetry) ∧
  ∀ {cs pts}, c.ctorInfo t = .ok cs → BodyExpr.Payloads c cs pts →
    flatNames c t arms = true → BodyLimits.ctors q t ≠ [] →
    (BodyLayout.ArmPlan.flat q k arms retry (BodyLimits.ctors q t)).run scanDepth q false t = .ok () →
    onFlat

/-- The scanner replays every source pattern before choosing flat
or ordered dispatch. This also covers arms after a wildcard. -/
theorem replayClear {step : Bool}
    (ok : (BodyLayout.ArmPlan.plan q s step t n arms).run scanDepth q step t = .ok ()) :
    BodyLimits.replaySite q.toCx t arms = none := by
  cases hit : BodyLimits.replaySite q.toCx t arms with
  | none => rfl
  | some z =>
    rw [BodyLayout.ArmPlan.plan,hit] at ok
    contradiction

theorem replayMember {step : Bool} {p : _root_.Surface.Pattern} {loc : Span}
    (ok : (BodyLayout.ArmPlan.plan q s step t n arms).run scanDepth q step t = .ok ())
    (mem : _root_.Surface.Arm.mk p e loc ∈ arms) :
    BodyLimits.replayPattern q.toCx checkDepth t p = none := by
  have clear := replayClear ok
  unfold BodyLimits.replaySite at clear
  exact List.findSome?_eq_none_iff.mp clear _ mem

/-- Restore the incoming frame along the checker's actual arm order.
The bare binding needs only its recording intervals and a successful
scan of this plan, even for a source arm beyond an ordered wildcard. -/
theorem replayBinding {path : _root_.Surface.Path} {pos loc : Span}
    {target : Check.Ty} {hint : Option Check.Ty}
    (same : q.toCx = scanCx { c with met := none })
    (after : BodyExpr.Frame c.st a Γ c)
    (ok : (BodyLayout.ArmPlan.plan q s false t n arms).run scanDepth q false t = .ok ())
    (mem : _root_.Surface.Arm.mk (.mk (.path path) pos) e loc ∈ arms)
    (row : BodyExpr.RowAt (d+2) arms t target a w (.mk (.path path) pos) e u z hint)
    (short : path.segments.length ≤ 1)
    (bind : (Check.patternAt (d+2) (.mk (.path path) pos) t none).run u = .ok (.bind,z))
    (before : Guard.Observed.Interval q.toCx pos (BodyEntry.recordingStart q.toCx.st) u)
    (later : Guard.Observed.Interval q.toCx pos z q.toCx.st) :
    Guard.Lookups q.toCx (d+2) u (.mk (.path path) pos) t := by
  obtain ⟨_,_,_,_,_,_,pre,_,enter⟩ := row.start
  have opened := (after.transport pre.restore).entered enter
  exact Guard.Observed.bindingOfIntervals (n := checkDepth-1) short bind opened.recording
    (by rw [same]; exact opened.unit) (by rw [same]; exact opened.owner)
    before later (replayMember ok mem)

open Guard.Observed (probes)

theorem ReplayAt.alternative {cx : Cx} {ps : List _root_.Surface.Pattern}
    {pos : Span} {p : _root_.Surface.Pattern} {level}
    (parent : ReplayAt cx u (.mk (.or ps) pos) t level)
    (mem : p ∈ ps) (start : Sibling.header b = Sibling.header u) :
    ∃ child, ReplayAt cx b p t child := by
  have sub (sp : Span) : Slots.ByRole.Room sp
      (BodyLimits.Occurrence.visit level (.pat p)) 1 .pattern := by
    have h := parent.room sp
    rw [BodyLimits.Occurrence.visit.eq_def] at h
    change Slots.ByRole.Room sp (BodyLimits.Occurrence.add .pattern pos >>= fun _ =>
      ps.forM (fun q => BodyLimits.Occurrence.visit level (.pat q))) 1 .pattern at h
    exact ((h.split Slots.ByRole.growsAdd
      (Slots.ByRole.growsList (fun _ => Slots.ByRole.growsVisit))).2.each
      (fun _ => Slots.ByRole.growsVisit) p mem)
  cases level with
  | zero =>
    obtain ⟨_,_,run,_⟩ := sub pos
    rw [BodyLimits.Occurrence.visit] at run
    contradiction
  | succ level =>
    simp only [Sibling.header,Prod.mk.injEq] at start
    exact ⟨level,sub,Guard.Observed.alternative parent.replayed mem,parent.valid,parent.clear,
      start.2.2.1.trans parent.active,start.1.trans parent.unit,start.2.1.trans parent.owner⟩

theorem Sibling.Route.replayed {cx : Cx} {p leaf : _root_.Surface.Pattern} {level k}
    (route : Sibling.Route leaf k n p) (parent : ReplayAt cx u p t level)
    (start : Sibling.header b = Sibling.header u) :
    ∃ child, ReplayAt cx b leaf t child := by
  induction route generalizing level u with
  | here =>
    simp only [Sibling.header,Prod.mk.injEq] at start
    exact ⟨level,parent.room,parent.replayed,parent.valid,parent.clear,
      start.2.2.1.trans parent.active,start.1.trans parent.unit,start.2.1.trans parent.owner⟩
  | skip _ ih => exact ih parent start
  | expand mem _ ih =>
    obtain ⟨_,site⟩ := parent.alternative mem start
    exact ih site rfl

private theorem rowFacts {rs : BodyLimits.RequestRoots st} {act dep xs tail fuel endState} {planSpan : Span} {base : Cx}
    {p : _root_.Surface.Pattern} {loc : Span} {target hint}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs act dep b xs tail fuel Γ base)
    (context : c.st = base.st ∧ c.unit = base.unit)
    (slot : SlotInSuffix (.mk (.match_ x arms) s) endState (if act then rs.state else .bool)
      tail act dep b xs)
    (same : q.toCx = scanCx { c with met := none })
    (after : BodyExpr.Frame c.st a Γ c)
    (ok : (BodyLayout.ArmPlan.plan q planSpan false t n arms).run scanDepth q false t = .ok ())
    (mem : _root_.Surface.Arm.mk p e loc ∈ arms)
    (row : BodyExpr.RowAt d arms t target a w p e u z hint) :
    ReplayAt q.toCx u p t (checkDepth-4) := by
  obtain ⟨_,_,hc⟩ := here.checked
  obtain ⟨history⟩ := checkedHistory hc
  have bound := (here.path.matchBounds history selected).1
  obtain ⟨_,_,_,_,_,_,pre,_,enter⟩ := row.start
  have opened := (after.transport pre.restore).entered enter
  have clear : c.st.opaqueTys = [] := by rw [context.1,here.finalState]; exact Pass.noOpaque history
  exact ⟨Guard.Observed.selectedArmRoom selected here slot mem,replayMember ok mem,
    by rw [same]; change c.unit < c.st.units.size; rw [context.1,context.2]; exact bound,by rw [same]; exact clear,opened.recording,by rw [same]; exact opened.unit,
    by rw [same]; exact opened.owner⟩

/-- At a committed arm only the scrutinee declaration is needed.
The table suffix starts after the checked pattern. -/
theorem ArmIndices.scrutinee {hint} {p : _root_.Surface.Pattern} {target}
    (valid : ArmIndices st t u z hint)
    (row : BodyExpr.RowAt d arms t target a w p e u z hint) :
    Index.Good (Index.extent u) t ∧
    ∀ id, t = .def_ id → st.types[id]? = u.types[id]? := by
  refine ⟨valid.input,?_⟩
  obtain ⟨_,run⟩ := row.pattern
  have tables := (((Pass.step d).patternAt _ _ _).tables run).trans valid.tables
  rintro id rfl
  exact tables.rows id (Index.Good.allocated valid.input)

theorem replayPath {level ip} {path : _root_.Surface.Path} {pos : Span}
    (same : q.toCx = scanCx { c with met := none })
    (facts : ReplayAt q.toCx u (.mk (.path path) pos) t level)
    (run : (Check.patternAt (d+2) (.mk (.path path) pos) t none).run u = .ok (ip,z))
    (scrutinee : Index.Good (Index.extent u) t ∧
      ∀ id, t = .def_ id → c.st.types[id]? = u.types[id]?)
    (before : ∀ result r, (Guard.bare (d+1) path t).run u = .ok (result,r) →
      Guard.Observed.Interval q.toCx pos (BodyEntry.recordingStart q.toCx.st) r)
    (later : Guard.Observed.Interval q.toCx pos z q.toCx.st) :
    Guard.Lookups q.toCx (d+2) u (.mk (.path path) pos) t := by
  obtain ⟨_,replayed,_,clear,active,unit,owner⟩ := facts
  apply Guard.Observed.pathOfIntervals (n := level+3) run active unit owner before later
    replayed clear
  intro _ _ hit _ _ found
  exact Guard.resolvedFields scrutinee.1 (by rw [same]; exact scrutinee.2) hit found

theorem replayPositional {level ip} {path : _root_.Surface.Path} {ps : List _root_.Surface.Pattern} {pos : Span}
    {i r v depth binds} {qs : List (_root_.Surface.Pattern × Check.Ty)}
    (same : q.toCx = scanCx { c with met := none })
    (facts : ReplayAt q.toCx u (.mk (.positional path ps) pos) t level)
    (run : (Check.patternAt (d+3) (.mk (.positional path ps) pos) t none).run u = .ok (ip,z))
    (empty : Sibling.locals u = [])
    (site : Guard.Observed.PositionalVisit (d+2) u path ps pos t i r v z)
    (scrutinee : Index.Good (Index.extent u) t ∧
      ∀ id, t = .def_ id → c.st.types[id]? = u.types[id]?)
    {cs} {k : Check.Ctor}
    (names : ConstructorNames c.st t) (table : c.ctorInfo t = .ok cs)
    (member : (k.name,k.fields) ∈ cs) (known : c.flatCtor t path = true)
    (chosen : patBinds k.name (k.fields.map c.patternField)
      (depth+1) (.mk (.positional path ps) pos) = some (.ok binds))
    (order : ps.zip ((Guard.Observed.selectedFields r t i).map (·.ty)) = qs)
    (before : ∀ sp ∈ pos :: probes qs,
      Guard.Observed.Interval q.toCx sp (BodyEntry.recordingStart q.toCx.st) r)
    (later : ∀ sp ∈ pos :: probes qs, Guard.Observed.Interval q.toCx sp z q.toCx.st) :
    Guard.Lookups q.toCx (d+3) u (.mk (.positional path ps) pos) t ∧
    ∃ s, Sibling.locals s = [] ∧ BodyExpr.FieldWrites k.fields binds s z := by
  obtain ⟨room,replayed,valid,opaqueFree,active,unit,owner⟩ := facts
  subst qs
  obtain ⟨apart,distinct⟩ := List.nodup_cons.mp
    (Guard.Observed.positionalDistinct (us := (Guard.Observed.selectedFields r t i).map (·.ty)) room)
  have decl : ∀ id, t = .def_ id → q.toCx.st.types[id]? = u.types[id]? := by
    rw [same]; exact scrutinee.2
  have payload := fun label fs => Guard.resolvedFields (name := label) (fs := fs)
    scrutinee.1 decl site.hit
  have scanTable : q.toCx.ctorInfo t = .ok cs := by rw [same]; exact table
  have scanNames : ConstructorNames q.toCx.st t := by rw [same]; exact names
  have scanKnown : q.toCx.flatCtor t path = true := by rw [same]; exact known
  have pick : patBinds k.name (k.fields.map q.toCx.patternField)
      (depth+1) (.mk (.positional path ps) pos) = some (.ok binds) := by rw [same]; exact chosen
  obtain ⟨_,checks⟩ := site.checks
  have seen := Guard.Observed.parentRead run checks site.write
    (Guard.Observed.positionalShape valid pick) apart active unit owner
    (before pos (.head _)) (later pos (.head _))
  obtain ⟨_,_,found,_,children⟩ := Guard.Observed.positional (n := level+3)
    replayed seen opaqueFree
  have tested : (path.segments.getLast?.map (·.text) == some k.name) = true := by
    rw [patBinds] at chosen
    dsimp only at chosen
    split at chosen
    · contradiction
    · rename_i passed; simpa using passed
  have eq := Guard.Observed.pickedFields (k := k) scanNames scanTable member scanKnown
    tested payload found
  rw [eq] at pick ⊢
  rw [payload _ _ found] at children
  have sites := Guard.Observed.positionalPick valid distinct pick
  refine ⟨Guard.Observed.positionalBindings (n := level+2) run site replayed
    opaqueFree payload active unit owner rfl sites apart before later,?_⟩
  refine Guard.Observed.observedExports (n := level+2) run site.hit checks site.write
    empty sites apart active unit owner before later ?_ ?_
  · exact fun _ => children
  · intro windows replay
    exact Guard.Observed.Window.positionalWrites valid checks windows replay pick

theorem replayNamed {level ip} {path : _root_.Surface.Path} {fields : Guard.Named} {rest : Bool} {pos : Span}
    {i r v depth binds} {qs : List (_root_.Surface.Pattern × Check.Ty)}
    (same : q.toCx = scanCx { c with met := none })
    (facts : ReplayAt q.toCx u (.mk (.named path fields rest) pos) t level)
    (run : (Check.patternAt (d+3) (.mk (.named path fields rest) pos) t none).run u = .ok (ip,z))
    (empty : Sibling.locals u = [])
    (site : Guard.Observed.NamedVisit (d+2) u path fields pos t i r v z)
    (scrutinee : Index.Good (Index.extent u) t ∧
      ∀ id, t = .def_ id → c.st.types[id]? = u.types[id]?)
    {cs} {k : Check.Ctor}
    (names : ConstructorNames c.st t) (table : c.ctorInfo t = .ok cs)
    (member : (k.name,k.fields) ∈ cs) (known : c.flatCtor t path = true)
    (chosen : patBinds k.name (k.fields.map c.patternField)
      (depth+1) (.mk (.named path fields rest) pos) = some (.ok binds))
    (order : Guard.namedSites (Guard.Observed.selectedFields r t i) fields = qs)
    (before : ∀ sp ∈ pos :: probes qs,
      Guard.Observed.Interval q.toCx sp (BodyEntry.recordingStart q.toCx.st) r)
    (later : ∀ sp ∈ pos :: probes qs, Guard.Observed.Interval q.toCx sp z q.toCx.st) :
    Guard.Lookups q.toCx (d+3) u (.mk (.named path fields rest) pos) t ∧
    ∃ s, Sibling.locals s = [] ∧ BodyExpr.FieldWrites k.fields binds s z := by
  obtain ⟨room,replayed,valid,opaqueFree,active,unit,owner⟩ := facts
  subst qs
  obtain ⟨apart,distinct⟩ := List.nodup_cons.mp
    (Guard.Observed.namedDistinct (fs := Guard.Observed.selectedFields r t i) room)
  have decl : ∀ id, t = .def_ id → q.toCx.st.types[id]? = u.types[id]? := by
    rw [same]; exact scrutinee.2
  have payload := fun label fs => Guard.resolvedFields (name := label) (fs := fs)
    scrutinee.1 decl site.hit
  have scanTable : q.toCx.ctorInfo t = .ok cs := by rw [same]; exact table
  have scanNames : ConstructorNames q.toCx.st t := by rw [same]; exact names
  have scanKnown : q.toCx.flatCtor t path = true := by rw [same]; exact known
  have pick : patBinds k.name (k.fields.map q.toCx.patternField)
      (depth+1) (.mk (.named path fields rest) pos) = some (.ok binds) := by rw [same]; exact chosen
  obtain ⟨_,checks⟩ := site.checks
  have seen := Guard.Observed.parentRead run checks site.write
    (Guard.Observed.namedShape pick) apart active unit owner
    (before pos (.head _)) (later pos (.head _))
  obtain ⟨miss,variant⟩ := Guard.namedMisses scrutinee.1 decl scanTable
  obtain ⟨_,_,found,_,children⟩ := Guard.Observed.named (n := level+3)
    replayed seen opaqueFree variant
  have tested : (path.segments.getLast?.map (·.text) == some k.name) = true := by
    rw [patBinds] at chosen
    dsimp only at chosen
    split at chosen
    · contradiction
    · rename_i passed; simpa using passed
  have eq := Guard.Observed.pickedFields (k := k) scanNames scanTable member scanKnown
    tested payload found
  rw [eq] at pick ⊢
  rw [payload _ _ found] at children
  have sites := Guard.Observed.namedPick valid distinct pick
  refine ⟨Guard.Observed.namedBindings (n := level+2) run miss site replayed
    opaqueFree variant payload active unit owner rfl sites apart before later,?_⟩
  refine Guard.Observed.observedExports (n := level+2) run site.hit checks site.write
    empty sites apart active unit owner before later ?_ ?_
  · exact fun _ => children
  · intro windows replay
    exact Guard.Observed.Window.namedWrites valid checks windows replay pick

theorem replayTuple {rs : BodyLimits.RequestRoots st} {act dep xs tail fuel endState} {planSpan : Span}
    {ps : List _root_.Surface.Pattern} {us : List Check.Ty} {pos loc : Span} {target hint}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs act dep b xs tail fuel Γ c)
    (slot : SlotInSuffix (.mk (.match_ x arms) s) endState (if act then rs.state else .bool)
      tail act dep b xs)
    (same : q.toCx = scanCx { c with met := none })
    (after : BodyExpr.Frame c.st a Γ c)
    (ok : (BodyLayout.ArmPlan.plan q planSpan false (.tuple us) n arms).run
      scanDepth q false (.tuple us) = .ok ())
    (mem : _root_.Surface.Arm.mk (.mk (.tuple ps) pos) e loc ∈ arms)
    (row : BodyExpr.RowAt (d+3) arms (.tuple us) target a w (.mk (.tuple ps) pos) e u z hint)
    (simple : ∀ r ∈ ps.zip us, Guard.Observed.Simple r.1)
    (miss : ∀ p sp ty, (_root_.Surface.Pattern.mk (.path p) sp,ty) ∈ ps.zip us →
      q.toCx.lookupCtor ty p = none)
    (before : ∀ sp ∈ probes (ps.zip us),
      Guard.Observed.Interval q.toCx sp (BodyEntry.recordingStart q.toCx.st) u)
    (later : ∀ sp ∈ probes (ps.zip us), Guard.Observed.Interval q.toCx sp z q.toCx.st) :
    Guard.Lookups q.toCx (d+3) u (.mk (.tuple ps) pos) (.tuple us) := by
  obtain ⟨room,replayed,_,_,active,unit,owner⟩ := rowFacts selected here ⟨rfl,rfl⟩ slot same after ok mem row
  obtain ⟨_,run⟩ := row.pattern
  exact Guard.Observed.tupleBindings (n := checkDepth-2) run replayed
    ⟨simple,Guard.Observed.tupleDistinct room,miss⟩ active unit owner before later

/-- The outside intervals needed at an immediate flat arm. The checker
itself fixes the resolver output and the list of child probes. -/
def LeafIntervals (cx : Cx) (d : Nat) (u z : St) (t : Check.Ty)
    (p : _root_.Surface.Pattern) : Prop :=
  let window := fun r (sites : List Span) =>
    (∀ sp ∈ sites, Guard.Observed.Interval cx sp (BodyEntry.recordingStart cx.st) r) ∧
    (∀ sp ∈ sites, Guard.Observed.Interval cx sp z cx.st)
  match p with
  | .mk (.path path) pos =>
    (∀ result r, (Guard.bare (d+2) path t).run u = .ok (result,r) →
      Guard.Observed.Interval cx pos (BodyEntry.recordingStart cx.st) r) ∧
    Guard.Observed.Interval cx pos z cx.st
  | .mk (.positional path ps) pos =>
    ∀ i r v, Guard.Observed.PositionalVisit (d+2) u path ps pos t i r v z →
      window r (pos :: probes (ps.zip ((Guard.Observed.selectedFields r t i).map (·.ty))))
  | .mk (.named path fields _) pos =>
    ∀ i r v, Guard.Observed.NamedVisit (d+2) u path fields pos t i r v z →
      window r (pos :: probes (Guard.namedSites (Guard.Observed.selectedFields r t i) fields))
  | _ => True

theorem leafWrites {level ip} {p : _root_.Surface.Pattern} {depth binds cs} {k : Check.Ctor}
    (same : q.toCx = scanCx { c with met := none })
    (facts : ReplayAt q.toCx u p t level)
    (run : (Check.patternAt (d+3) p t none).run u = .ok (ip,z))
    (empty : Sibling.locals u = [])
    (scrutinee : Index.Good (Index.extent u) t ∧
      ∀ id, t = .def_ id → c.st.types[id]? = u.types[id]?)
    (names : ConstructorNames c.st t) (table : c.ctorInfo t = .ok cs)
    (member : (k.name,k.fields) ∈ cs) (flat : flatPattern c t p = true)
    (single : ∀ ps sp, p ≠ _root_.Surface.Pattern.mk (.or ps) sp)
    (chosen : patBinds k.name (k.fields.map c.patternField) (depth+1) p = some (.ok binds))
    (intervals : LeafIntervals q.toCx d u z t p) :
    ∃ s, Sibling.locals s = [] ∧ BodyExpr.FieldWrites k.fields binds s z := by
  obtain ⟨kind,pos⟩ := p
  cases kind
  case positional =>
    obtain ⟨_,_,_,site⟩ := Guard.Observed.positionalVisit run
    obtain ⟨before,later⟩ := intervals _ _ _ site
    rw [flatPattern] at flat
    exact (replayPositional (k := k) same facts run empty site
      scrutinee names table member flat chosen rfl before later).2
  case named =>
    obtain ⟨miss,_⟩ := Guard.namedMisses scrutinee.1 scrutinee.2 table
    obtain ⟨_,_,_,site⟩ := Guard.Observed.namedVisit run miss
    obtain ⟨before,later⟩ := intervals _ _ _ site
    rw [flatPattern] at flat
    exact (replayNamed (k := k) same facts run empty site
      scrutinee names table member flat chosen rfl before later).2
  case or => exact False.elim (single _ _ rfl)
  case wild =>
    rw [patBinds] at chosen
    cases chosen
    rw [Check.patternAt.eq_def] at run
    cases run
    exact ⟨_,empty,.nil⟩
  case path path =>
    have look := replayPath (d := d+1) same facts run
      scrutinee intervals.1 intervals.2
    rw [patBinds] at chosen
    dsimp only at chosen
    split at chosen <;> try contradiction
    cases chosen
    have known : q.toCx.flatCtor t path = true := by
      rw [flatPattern] at flat
      rw [same]; exact flat
    exact ⟨z,(noBinding known run look).trans empty,.nil⟩
  all_goals rw [patBinds.eq_def] at chosen; cases chosen

/-- Outside intervals only at leaves reached through an actual
checker descent and selected by the flat probe. -/
def RouteIntervals (cx : Cx) (d : Nat) (u z : St) (t : Check.Ty)
    (p : _root_.Surface.Pattern) (k : Check.Ctor) (binds : List (Nat × String)) : Prop :=
  ∀ {leaf j a v fuel}, Sibling.Descent t leaf (j+3) a v d p u z →
    (∀ ps sp, leaf ≠ _root_.Surface.Pattern.mk (.or ps) sp) →
    patBinds k.name (k.fields.map cx.patternField) (fuel+1) leaf = some (.ok binds) →
    LeafIntervals cx j a v t leaf

open Guard.Observed RecordingFrame in
/-- The observation interval outside the match is common to every arm.
Use the actual schedule to cut it at this row's pattern. -/
theorem ArmIntervals.ofSchedule {cx : Cx} {f : Slots.Focus} {p : _root_.Surface.Pattern}
    {y : V} {hint target} {level : Nat}
    (first : (Check.exprAt d x none).run b = .ok (y,a))
    (schedule : BodyExpr.ArmSchedule d arms y.ty s a w raw m)
    (row : BodyExpr.RowAt d arms y.ty target a w p e u z hint)
    (room : ∀ sp, Slots.ByRole.Room sp
      (BodyLimits.Occurrence.visit (level+2) (.expr (.mk (.match_ x arms) s))) 1 .pattern)
    (start : Guard.Observed.Ready cx f b)
    (children : ∀ sp, Charged sp p → ArmCalls cx sp f d level arms ∧
      (Slots.ByRole.Apart sp (BodyLimits.Occurrence.visit (level+1) (.expr x)) .pattern →
        Intrinsic cx sp f d x none))
    (outside : ∀ sp, Charged sp p →
      Interval cx sp (BodyEntry.recordingStart cx.st) b ∧ Interval cx sp m cx.st) :
    ArmIntervals cx d u z p := by
  have root := children p.sp (fun _ => Guard.Observed.patternCost p)
  have sides (sp) (cost : Charged sp p) :=
    (children sp cost).1.around (children sp cost).2 first schedule row cost (room sp)
  refine ⟨?_,f,((sides p.sp (fun _ => Guard.Observed.patternCost p)).1 start).1,
    fun sp cost => (children sp cost).1.resolve⟩
  intro sp cost
  obtain ⟨before,after⟩ := outside sp cost
  obtain ⟨left,right⟩ := sides sp cost
  obtain ⟨opened,l⟩ := left start
  obtain ⟨_,run⟩ := row.pattern
  have checked := selectedActive root.1.resolve run opened
  exact ⟨.seq before l,.seq (right checked).2 after⟩

open Guard.Observed RecordingFrame in
/-- Keep every charged role at a selected leaf, including nested
payload sites that an ordered pattern can test recursively. -/
theorem ArmIntervals.descend {cx : Cx} {p leaf : _root_.Surface.Pattern} {level j}
    (outer : ArmIntervals cx d u z p) (facts : ReplayAt cx u p t level)
    (descent : Sibling.Descent t leaf j a m d p u z) :
    ArmIntervals cx j a m leaf := by
  obtain ⟨f,start,walks⟩ := outer.active
  have sides (sp) (cost : Charged sp leaf) :=
    descentIntervals (walks sp (descentCharge descent cost)) descent
      (facts.room sp) cost start
  refine ⟨?_,f,(sides leaf.sp (fun _ => Guard.Observed.patternCost leaf)).1,?_⟩
  · intro sp cost
    obtain ⟨first,last⟩ := outer.outside sp (descentCharge descent cost)
    obtain ⟨_,l,r⟩ := sides sp cost
    exact ⟨.seq first l,.seq r last⟩
  · intro sp cost i lt
    exact walks sp (descentCharge descent cost) i (Nat.lt_of_lt_of_le lt (descentDepth descent))

open Guard.Observed RecordingFrame in
theorem ArmIntervals.leaf {cx : Cx} {leaf : _root_.Surface.Pattern} {j}
    (outer : ArmIntervals cx (j+3) a m leaf) :
    LeafIntervals cx j a m t leaf := by
  obtain ⟨f,start,walks⟩ := outer.active
  have frame (sp : Span) (cost : Charged sp leaf) :
      Interval cx sp (BodyEntry.recordingStart cx.st) a ∧ Interval cx sp m cx.st ∧
      ∀ path, Walks (scopedRole cx sp) f (Check.resolveCtorAt (j+2) path (some t)) :=
    ⟨(outer.outside sp cost).1,(outer.outside sp cost).2,
      fun path => walks sp cost (j+2) (Nat.lt_succ_self _) path _⟩
  obtain ⟨kind,pos⟩ := leaf
  cases kind <;> try exact True.intro
  case path => exact outer.path
  case positional path ps =>
    intro i r v atSite
    constructor
    · intro sp mem
      obtain ⟨before,_,resolve⟩ := frame sp (positionalCharge mem)
      exact .seq before (Guard.Observed.atSite (resolve path) atSite.hit start).2
    · intro sp mem
      exact (frame sp (positionalCharge mem)).2.1
  case named path xs other =>
    intro i r v atSite
    constructor
    · intro sp mem
      obtain ⟨before,_,resolve⟩ := frame sp (namedCharge mem)
      exact .seq before (Guard.Observed.atSite (resolve path) atSite.hit start).2
    · intro sp mem
      exact (frame sp (namedCharge mem)).2.1

open Guard.Observed RecordingFrame in
theorem ArmIntervals.route {cx : Cx} {p : _root_.Surface.Pattern} {level k binds}
    (outer : ArmIntervals cx d u z p) (facts : ReplayAt cx u p t level) :
    RouteIntervals cx d u z t p k binds := by
  intro leaf j a v fuel descent _single _pick
  exact (outer.descend facts descent).leaf

private theorem retainedAtLeaf {p : _root_.Surface.Pattern} {ip}
    (run : (Check.patternAt d p t none).run a = .ok (ip,m))
    (later : Pass.Tables m z) (good : Index.Good (Index.extent a) t)
    (retained : ∀ id, t = .def_ id → st.types[id]? = z.types[id]?) :
    ∀ id, t = .def_ id → st.types[id]? = a.types[id]? := by
  have rows := (((Pass.step d).patternAt _ _ _).tables run).trans later
  rintro id rfl
  exact (retained id rfl).trans (rows.rows id (Index.Good.allocated good))

/-- The selected leaf gets one more checker step than its successful
scan requires. Its suffix within the arm transports only type rows. -/
theorem orderedRoute {cx : Cx} {level ip k} {p leaf : _root_.Surface.Pattern}
    (facts : ReplayAt cx u p t level)
    (route : Sibling.Route leaf k n p)
    (run : (Check.patternAt d p t none).run u = .ok (ip,z))
    (empty : Sibling.locals u = []) (room : n ≤ d)
    (state : Index.State (Index.extent u) u) (input : Index.Good (Index.extent u) t)
    (retained : TypeRows cx z) (outer : ArmIntervals cx d u z p)
    (scan : BodyLimits.pattern cx false k t leaf = .ok ()) :
    ∃ j a v m, Sibling.header a = Sibling.header u ∧ Sibling.locals a = [] ∧
      (Check.patternAt j leaf t none).run a = .ok (v,m) ∧
      Guard.Lookups cx j a leaf t ∧ Sibling.Agrees m z := by
  obtain ⟨j,a,v,m,depth,home,free,check,valid,good,later,agree,descent⟩ :=
    route.visitAt (extra := 0) empty run room state input (.refl z)
  obtain ⟨_,site⟩ := route.replayed facts home
  have window := outer.descend facts descent
  exact ⟨_,_,_,_,home,free,check,
    scannedLookup cx j check valid good (retained.before later) depth scan site window,agree⟩

theorem routeWrites {level ip} {p : _root_.Surface.Pattern} {binds cs} {k : Check.Ctor}
    (same : q.toCx = scanCx { c with met := none })
    (facts : ReplayAt q.toCx u p t level)
    (run : (Check.patternAt d p t none).run u = .ok (ip,z))
    (empty : Sibling.locals u = []) (room : n+2 ≤ d)
    (state : Index.State (Index.extent u) u) (input : Index.Good (Index.extent u) t)
    (retained : ∀ id, t = .def_ id → c.st.types[id]? = z.types[id]?)
    (names : ConstructorNames c.st t) (table : c.ctorInfo t = .ok cs)
    (member : (k.name,k.fields) ∈ cs) (flat : flatPattern c t p = true)
    (found : patBinds k.name (k.fields.map c.patternField) n p = some (.ok binds))
    (intervals : RouteIntervals q.toCx d u z t p k binds) :
    ∃ m, BodyExpr.FieldWrites k.fields binds u m ∧ BodyExpr.Exports m z := by
  obtain ⟨leaf,i,route,single,known,pick⟩ := flatRoute flat found
  obtain ⟨j,a,pat,v,depth,start,free,check,_,good,later,agree,atLeaf⟩ :=
    route.visitAt empty run room state input (.refl z)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ j by omega)
  rw [Nat.add_comm 3] at check atLeaf
  obtain ⟨_,site⟩ := route.replayed facts start
  have chosen : patBinds k.name (k.fields.map q.toCx.patternField) (i+1) leaf =
      some (.ok binds) := by rw [same]; exact pick
  have decl := retainedAtLeaf check later good retained
  obtain ⟨_,blank,writes⟩ := leafWrites (k := k) same site check free ⟨good,decl⟩
    names table member known single pick (intervals atLeaf single chosen)
  exact payloadExports run empty blank writes agree

/-- Translate a reached flat arm under the bindings from role
replay. The body induction hypothesis is used only after installation. -/
theorem leafBody {rs : BodyLimits.RequestRoots st} {act dep xs tail fuel endState} {planSpan : Span} {base : Cx}
    {Δ k rest ts binds p loc hint target cs}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs act dep b xs tail fuel Γ base)
    (context : c.st = base.st ∧ c.unit = base.unit)
    (slot : SlotInSuffix (.mk (.match_ x arms) s) endState (if act then rs.state else .bool)
      tail act dep b xs)
    (tags : Tags.Valid c.st) (same : q.toCx = scanCx { c with met := none })
    (table : c.ctorInfo t = .ok cs) (fresh : BodyExpr.MatchScope c) (after : BodyExpr.Frame c.st a Γ c)
    (ok : (BodyLayout.ArmPlan.plan q planSpan false t (n+1) arms).run scanDepth q false t = .ok ())
    (known : flatNames c t arms = true)
    (work : FlatChildren scanDepth q Γ c t τ n arms d a w target)
    (reached : FlatAt Γ c τ n arms (BodyLimits.ctors q t) Δ (k::rest))
    (fields : k.fields.mapM (c.lay ·.ty) = .ok ts)
    (pick : ctorArm k.name (k.fields.map c.patternField) n arms = .ok (binds,e))
    (scan : BodyLimits.Failure.expected scanDepth q n e = .ok ())
    (mem : _root_.Surface.Arm.mk p e loc ∈ arms)
    (found : patBinds k.name (k.fields.map c.patternField) n p = some (.ok binds))
    (row : BodyExpr.RowAt d arms t target a w p e u z hint)
    (valid : ArmIndices m t u z hint)
    (declaration : ∀ id, t = .def_ id → c.st.types[id]? = m.types[id]?)
    (room : n+2 ≤ d)
    (intervals : ArmIntervals q.toCx d u z p) :
    let x := if binds.isEmpty then generated "ignore" else generated "p"
    let pair := fieldLets (Φ := .empty) c ts x binds
    ∃ b, trAt n .empty (letEnv pair.1 (Δ.extend x (Front.tupTy ts))) pair.2 τ e = .ok b := by
  have flat : flatPattern c t p = true := List.all_eq_true.mp known _ mem
  have member := reached.member same table
  have facts := rowFacts selected here context slot same after ok mem row
  obtain ⟨_,run⟩ := row.pattern
  obtain ⟨_,_,_,_,_,_,_,_,enter⟩ := row.start
  have empty : Sibling.locals u = [] := by cases enter; rfl
  have retained : ∀ id, t = .def_ id → c.st.types[id]? = z.types[id]? := by
    have progress := ((Pass.step d).patternAt _ _ _).tables run
    rintro id rfl
    exact ((declaration id rfl).trans ((valid.scrutinee row).2 id rfl)).trans
      (progress.rows id (Index.Good.allocated valid.input)).symm
  obtain ⟨_,writes,exported⟩ := routeWrites (k := k) same facts run empty room
    valid.state valid.input retained (tags.names t) table member flat found (intervals.route facts)
  exact work.install fresh after reached fields pick scan mem found row ⟨valid.body,valid.expected⟩ writes exported

open Guard.Observed RecordingFrame in
/-- Remaining recording obligations at the boundaries of the match.
All source arms run in the checker, even those skipped by dispatch. -/
structure MatchSteps (cx : Cx) (b m : St) (arms : List _root_.Surface.Arm) : Prop where
  calls : ∀ p e loc, _root_.Surface.Arm.mk p e loc ∈ arms →
    ∀ sp, Charged sp p →
      Slots.Tables (site cx sp) cx.st ∧
      Interval cx sp (BodyEntry.recordingStart cx.st) b ∧ Interval cx sp m cx.st

def MatchIntervals (cx : Cx) (d : Nat) (b m : St) (x : SExpr)
    (arms : List _root_.Surface.Arm) : Prop :=
  d ≤ checkDepth ∧ ∃ f : Slots.Focus, RecordingFrame.Active f b ∧
    Slots.Good f (_root_.Surface.ExprKind.match_ x arms) ∧
    Guard.Observed.Backed cx b ∧ MatchSteps cx b m arms

theorem MatchIntervals.row {rs : BodyLimits.RequestRoots st} {act dep xs tail fuel endState}
    {base : Cx} {y result : V} {start : St}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs act dep b xs tail fuel Γ base)
    (slot : SlotInSuffix (.mk (.match_ x arms) s) endState (if act then rs.state else .bool)
      tail act dep b xs)
    (first : (Check.exprAt d x none).run start = .ok (y,a))
    (schedule : BodyExpr.ArmSchedule d arms y.ty s a w raw m)
    (trace : BodyExpr.Trace (d+1) start (.mk (.match_ x arms) s) w raw m result endState)
    {cx : Cx} {p : _root_.Surface.Pattern} {loc : Span} {hint}
    (intervals : MatchIntervals cx d start endState x arms)
    (mem : _root_.Surface.Arm.mk p e loc ∈ arms)
    (row : BodyExpr.RowAt d arms y.ty raw.ty a w p e u z hint) :
    ArmIntervals cx d u z p := by
  obtain ⟨limit,f,active,src,backed,steps⟩ := intervals
  have calls := steps.calls p e loc mem
  obtain ⟨_,inner,meet,_⟩ := trace.continuation
  exact ArmIntervals.ofSchedule (level := checkDepth-3) first schedule row
    (Guard.Observed.selectedSlotRoom selected here slot) ⟨active,backed⟩
    (fun sp cost => Guard.Observed.Alias.supportedCalls (n := checkDepth-4) (calls sp cost).1 src limit)
    (fun sp cost => by
      obtain ⟨left,right⟩ := (calls sp cost).2
      exact ⟨left,.seq (.finish trace inner meet trivial) right⟩)

/-- Ordered fallback reads the committed roles of just the reached
pattern, using the checked schedule for both the row and its body. -/
theorem replayOrderedHeads {rs : BodyLimits.RequestRoots st} {act dep xs tail fuel endState}
    {base : Cx} {y result : V} {start : St}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs act dep b xs tail fuel Γ base)
    (context : c.st = base.st ∧ c.unit = base.unit)
    (slot : SlotInSuffix (.mk (.match_ x arms) s) endState (if act then rs.state else .bool)
      tail act dep b xs)
    (same : q.toCx = scanCx { c with met := none })
    (fresh : BodyExpr.MatchScope c) (after : BodyExpr.Frame c.st a Γ c)
    (first : (Check.exprAt d x none).run start = .ok (y,a))
    (schedule : BodyExpr.ArmSchedule d arms y.ty s a w raw m)
    (trace : BodyExpr.Trace (d+1) start (.mk (.match_ x arms) s) w raw m result endState)
    (plan : (BodyLayout.ArmPlan.plan q x.sp false y.ty (n+1) arms).run scanDepth q false y.ty = .ok ())
    (indices : RhsIndices a w) (typed : Index.Good (Index.extent a) y.ty)
    (rows : TypeRows q.toCx m) (depth : n+1 ≤ d)
    (layout : lay c.st layDepth y.ty = some σ)
    (intervals : MatchIntervals q.toCx d start endState x arms)
    (work : OrderedChildren scanDepth q Γ c y.ty σ τ (n+1) arms d a w raw.ty) :
    Heads scanDepth q Γ c y.ty σ τ (n+1) arms := by
  refine orderedHeadsWith same fresh after schedule indices typed ?_ layout work
  intro leaf e k p loc u z hint ip mem route row valid run empty _ scan
  have facts := rowFacts selected here context slot same after plan mem row
  have window := intervals.row selected here slot first schedule trace mem row
  exact orderedRoute facts route run empty depth valid.state valid.input
    (rows.before valid.tables) window scan

/-- Project flat bodies from the checked schedule and the scanner plan
at the scrutinee span. All table comparisons between arm visits stop
at the end of this schedule. Only one declaration is read beyond it. -/
theorem replayFlatHeads {rs : BodyLimits.RequestRoots st} {act dep xs tail fuel endState}
    {base : Cx} {cs} {y result : V} {start : St}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs act dep b xs tail fuel Γ base)
    (context : c.st = base.st ∧ c.unit = base.unit)
    (slot : SlotInSuffix (.mk (.match_ x arms) s) endState (if act then rs.state else .bool)
      tail act dep b xs)
    (tags : Tags.Valid c.st) (same : q.toCx = scanCx { c with met := none })
    (table : c.ctorInfo y.ty = .ok cs) (fresh : BodyExpr.MatchScope c)
    (after : BodyExpr.Frame c.st a Γ c)
    (first : (Check.exprAt d x none).run start = .ok (y,a))
    (schedule : BodyExpr.ArmSchedule d arms y.ty s a w raw m)
    (trace : BodyExpr.Trace (d+1) start (.mk (.match_ x arms) s) w raw m result endState)
    (plan : (BodyLayout.ArmPlan.plan q x.sp false y.ty (n+1) arms).run scanDepth q false y.ty = .ok ())
    (indices : RhsIndices a w) (typed : Index.Good (Index.extent a) y.ty)
    (declaration : ∀ id, y.ty = .def_ id → c.st.types[id]? = m.types[id]?)
    (depth : n+2 ≤ d) (known : flatNames c y.ty arms = true)
    (intervals : MatchIntervals q.toCx d start endState x arms)
    (work : FlatChildren scanDepth q Γ c y.ty τ n arms d a w raw.ty) :
    FlatBodies scanDepth q Γ c τ n arms (BodyLimits.ctors q y.ty) := by
  intro Δ k rest ts binds e reached fields pick scan
  obtain ⟨p,site,mem,found⟩ := BodyExpr.pickedArm pick
  obtain ⟨u,z,hint,row,valid⟩ := checkedRow schedule indices.1 typed indices.2 (.refl m) mem
  have window := intervals.row selected here slot first schedule trace mem row
  exact leafBody selected here context slot tags same table fresh after plan known work
    reached fields pick scan mem found row valid declaration depth window

theorem dispatch {term : Tm .empty Γ σ}
    (same : q.toCx = scanCx { c with met := none })
    (visible : c.st.opaqueTys = [])
    (layout : lay c.st layDepth t = some σ)
    (ok : (BodyLayout.ArmPlan.plan q s false t (n+1) arms).run scanDepth q false t = .ok ())
    (branches : Branches scanDepth q Γ c t τ n arms s term (Heads scanDepth q Γ c t σ τ (n+1) arms)
      (FlatBodies scanDepth q Γ c τ n arms (BodyLimits.ctors q t))) :
    BodyExpr.ArmPlan .empty Γ c t τ n arms term := by
  have table := tableAgreement (t := t) same
  have replay := replayClear ok
  simp only [BodyLayout.ArmPlan.plan,replay,flatAgreement same] at ok
  cases names : c.ctorInfo t with
  | error msg =>
    rw [names] at table
    simp only [table,List.isEmpty_nil,Bool.true_or,↓reduceIte] at ok
    exact .ordered names (orderedArms same ok (branches.1 (.absent names) ok))
  | ok cs =>
    obtain ⟨pts,read,fields,rfl⟩ := BodyExpr.matchPayloads names (by simp [visible]) layout
    have align := fields.aligned.1
    cases known : flatNames c t arms with
    | false =>
      simp only [known,Bool.not_false,Bool.or_true,↓reduceIte] at ok
      exact .retry names read align (.inl known)
        (orderedArms same ok (branches.1 (.declined names read (.inl known)) ok))
    | true =>
      cases ct : BodyLimits.ctors q t with
      | nil =>
        rw [names,ct] at table
        change [] = cs at table
        subst cs
        simp only [ct,List.isEmpty_nil,Bool.true_or,↓reduceIte] at ok
        have failed : ∃ msg, msg ≠ exhausted ∧
            trArms (n+1) .empty Γ c t τ (generated "m") (generated "p") arms
              ([].zip pts) term = .error msg := by
          refine ⟨"translator: a match on a type without constructors",by decide,?_⟩
          rw [trArms,known]
          rfl
        exact .retry names read align (.inr failed)
          (orderedArms same ok (branches.1 (.declined names read (.inr failed)) ok))
      | cons h rest =>
        simp only [known,ct,List.isEmpty_cons,Bool.not_true,Bool.false_or,Bool.false_eq_true,
          ↓reduceIte,Nat.add_sub_cancel] at ok
        rw [names] at table
        change Guard.rows (BodyLimits.ctors q t) = cs at table
        subst cs
        have someCtors : BodyLimits.ctors q t ≠ [] := by simp [ct]
        rw [← ct] at ok
        have bodies : FlatBodies scanDepth q Γ c τ n arms (BodyLimits.ctors q t) :=
          branches.2 names fields known someCtors ok
        rcases flatChain same known ok fields someCtors .root bodies term with
          covered | ⟨retry,failed⟩
        · exact .flat names read align known covered
        exact .retry names read align (.inr failed)
          (orderedArms same retry (branches.1 (.declined names read (.inr failed)) retry))

/-- The checker can visit a later arm first for inference. Follow its
actual order from the end of the scrutinee through exhaustiveness. -/
theorem subjectSuffix {y : V}
    (body : (Check.exprBodyAt (d+1) (.mk (.match_ x arms) s) w).run b = .ok (raw,m))
    (first : (Check.exprAt d x none).run b = .ok (y,a))
    (schedule : BodyExpr.ArmSchedule d arms y.ty s a w raw m)
    (post : RhsSuffix c m) : RhsSuffix c a := by
  refine post.before (BodyLayout.MatchSlot.valueAfter body first) ?_
  obtain ⟨order,rows,last,_,steps,done,_⟩ := schedule
  have progress {fromState toState order hint rows} (tail :
      BodyExpr.ArmSteps d arms y.ty raw.ty fromState order hint toState rows) :
      Log.Progress true fromState toState := by
    induction tail with
    | nil => exact .refl _
    | cons enter pat check leave _ _ ih =>
      exact (Log.Safe.enter.run enter).trans ((((Log.step d).patternAt _ _ _).run pat).trans
        ((((Log.step d).exprAt _ _).run check).trans ((Log.Safe.leave.run leave).trans ih)))
  exact (progress steps).trans ((Log.Safe.exhaustive _ _ _).run done)

/-- Charge the expression's conversion separately from the name step.
A successful path scan checks the resolution clash at the inner span. -/
theorem subjectPath {k : ExprKind} {pos : Span} {y : V}
    (form : BodyLayout.PathVisit.Form k pos)
    (frame : BodyExpr.Frame st b Γ c)
    (first : (Check.exprAt d (.mk k s) none).run b = .ok (y,a))
    (same : q.toCx = scanCx c)
    (subject : visit scanDepth q n (.value (.mk k s)) = .ok ())
    (slot : TypeWrite.Survives c a s)
    (target : ∀ dst, c.wantAtRec c.unit s = some dst → lay c.st layDepth dst = some σ)
    (rawPath : ∀ {j inner}, n-charge c s-2 ≤ j → inner = valueMarker c s mark →
      (c.wantAtRec c.unit s = none ∨ inner = some (c.unit,s.lo,s.hi)) →
      BodyLimits.Failure.resolutionClash c pos = false →
      ∃ term, tr (j+2) .empty Γ { c with met := inner } (.mk k s) = .ok ⟨σ,term⟩) :
    ∃ term, tr n .empty Γ { c with met := mark } (.mk k s) = .ok ⟨σ,term⟩ := by
  obtain ⟨_,read,_⟩ := TypeWrite.agreement first frame.recording slot
  refine visitedValue same subject read target ?_
  intro j inner enough marker skip
  cases scanDepth with
  | zero => contradiction
  | succ i =>
    obtain ⟨room,clean⟩ := Paths.visited form subject
    rw [same] at room clean
    change 1 < n - charge c s at room
    change n - charge c s ≤ j at enough
    rw [show j = j-2+2 by omega]
    exact rawPath (by omega) marker skip clean

/-- Local names are decided before the first arm. A plain constructor
cannot take the constant branch. Generic members resolve through the
actual instance, with no recursive value to translate. -/
inductive SubjectLeaf (start : St) (c : Cx) : SExpr → Prop where
  | literal {e : SExpr} : RhsLeaf e → SubjectLeaf start c e
  | path {p : _root_.Surface.Path} {s : Span} :
      BodyRecords.LocalPath start p → SubjectLeaf start c (.mk (.path p) s)
  | plain {p : _root_.Surface.Path} {s : Span} :
      (∀ key, c.resAtRec c.unit p.span ≠ some (.const key)) →
      SubjectLeaf start c (.mk (.path p) s)
  | generic {p ts name} {s : Span} :
      SubjectLeaf start c (.mk (.genericPath p ts (some name)) s)

theorem subjectLocal {p : _root_.Surface.Path} {y : V}
    (path : BodyRecords.LocalPath b p)
    (frame : BodyExpr.Frame st b Γ c) (post : RhsSuffix c a)
    (first : (Check.exprAt d (.mk (.path p) s) none).run b = .ok (y,a))
    (same : q.toCx = scanCx c)
    (subject : visit scanDepth q n (.value (.mk (.path p) s)) = .ok ())
    (slot : TypeWrite.Survives c a s)
    (layout : lay c.st layDepth y.ty = some σ)
    (target : ∀ dst, c.wantAtRec c.unit s = some dst → lay c.st layDepth dst = some σ) :
    ∃ term, tr n .empty Γ { c with met := mark } (.mk (.path p) s) = .ok ⟨σ,term⟩ := by
  exact subjectPath .plain frame first same subject slot target fun _ _ skip clean =>
    Paths.localTerm path skip (by rw [frame.finalState]; exact frame) post first clean layout

/-- The path itself is discharged at this visit. Only a constant's
definition can need a recursive translation under a different unit. -/
def SubjectWork (depth : Nat) (c : Cx) (Γ : TyEnv) (mark : Option (Nat × Nat × Nat))
    (n : Nat) (start : St) (x : SExpr) (σ : Ty) : Prop :=
  ¬ SubjectLeaf start c x →
    match x.k with
    | .path p => Paths.DefinitionWork (depth-1) c Γ (valueMarker c x.sp mark)
        (n-charge c x.sp-2) p x.sp σ
    | _ => ∃ term, tr n .empty Γ { c with met := mark } x = .ok ⟨σ,term⟩

/-- A selected match-let keeps the first checked operand's address,
even when later arms also read the subject. At a converted leaf the
two effective reads have a common layout, including in instance mode. -/
theorem subjectTerm {rs : BodyLimits.RequestRoots st} {act p ann xs tail fuel pos}
    {y : V} {start : St}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs act (if act then (d+3)+1 else d+3) b
      (.let_ p ann (.mk (.match_ x arms) s) pos :: xs) tail fuel Γ c)
    (beginRhs : BeforeRhs (p := p) act (d+3) b ann (.mk (.match_ x arms) s) w start)
    (run : (Check.exprAt (d+3) (.mk (.match_ x arms) s) w).run start = .ok (v,z))
    (frame : BodyExpr.Frame st start Γ c)
    (first : (Check.exprAt d x none).run start = .ok (y,a))
    (same : q.toCx = scanCx c)
    (subject : visit scanDepth q n (.value x) = .ok ())
    (layout : lay c.st layDepth y.ty = some σ) (tables : RhsTables c start a)
    (work : SubjectWork scanDepth c Γ mark n start x σ) :
    ∃ term, tr n .empty Γ { c with met := mark } x = .ok ⟨σ,term⟩ := by
  have full : ValueRun (d+1) start (.mk (.match_ x arms) s) w z := ⟨v,.inl run⟩
  obtain ⟨slot,q',saved,unit,key⟩ := here.rhsAddress selected beginRhs run trivial
    (InsideValue.scrutinee full first (.here first))
  suffices target : ∀ dst, c.wantAtRec c.unit x.sp = some dst → lay c.st layDepth dst = some σ by
    by_cases leaf : SubjectLeaf start c x
    case neg =>
      specialize work leaf
      obtain ⟨k,sp⟩ := x
      simp only [Expr.k,Expr.sp] at work
      split at work
      · cases scanDepth with
        | zero => contradiction
        | succ depth =>
          refine subjectPath .plain frame first same subject slot target ?_
          intro j inner enough marker skip clean
          subst inner
          have ly : lay st layDepth y.ty = some σ := by rw [← frame.finalState]; exact layout
          exact Paths.plainTerm skip first frame tables clean ly fun hit cached =>
            Paths.constantVisit hit cached same subject enough (rhsNumericRead first frame slot ly)
              (Paths.definitionChild selected here work)
      · exact work
    cases leaf with
    | literal lit =>
      exact lit.visitedTerm same subject first frame slot (by rw [← frame.finalState]; exact layout) target
    | path localPath =>
      exact subjectLocal localPath frame tables.toRhsSuffix first same subject slot layout target
    | plain other =>
      refine subjectPath .plain frame first same subject slot target ?_
      intro j inner _ _ skip clean
      exact Paths.plainTerm skip first frame tables clean (by rw [← frame.finalState]; exact layout)
        fun hit _ => (other _ hit).elim
    | generic =>
      refine subjectPath .generic frame first same subject slot target ?_
      intro j inner _ _ skip clean
      exact Paths.genericTerm skip first frame tables clean (by rw [← frame.finalState]; exact layout)
  intro dst want
  obtain ⟨_,_,hc⟩ := here.checked
  obtain ⟨history⟩ := checkedHistory hc
  rw [here.finalState] at saved
  obtain ⟨_,read,_,agree⟩ := TypeWrite.agreement first frame.recording slot
  rw [agree rfl] at read
  have typed : (scanCx c).checkTy x.sp = .ok y.ty := by
    change c.checkTy x.sp = _
    rw [Cx.checkTy,read]; rfl
  have site : BodyLimits.site (scanCx c) x.sp = .ok () := by
    cases scanDepth with
    | zero => contradiction
    | succ i => rw [← same]; exact (BodyLimits.Failure.valueSite subject).1
  have pair := saved.conversion history selected (c := scanCx c) here.finalState unit key site typed want
  rw [← BodyExpr.compatibleLayout pair.compatible]
  exact layout

/-- The recursive calls use the checked scrutinee's intrinsic layout.
The arm translation can use both the actual schedule and the recorded
windows in source order, even for a context-dependent first arm.
The caller chooses the recursive work at that layout. The arm proof
receives the actual translated term on either path. -/
def Inputs (scanDepth : Nat) (c : Cx) (Γ : TyEnv) (n d : Nat) (b : St) (x : SExpr)
    (arms : List _root_.Surface.Arm) (s : Span) (w : Option Check.Ty) (τ : Ty)
    (work : Ty → Prop) : Prop :=
  ∀ {q : ScanCx} {y a r m σ v z},
    (Check.exprAt (d+3) (.mk (.match_ x arms) s) w).run b = .ok (v,z) →
    RhsIndices b w → RhsSlots c b z (.mk (.match_ x arms) s) →
    BodyExpr.MatchScope c → BodyExpr.Frame c.st b Γ c →
    BodyExpr.Frame c.st a Γ c →
    (Check.exprAt d x none).run b = .ok (y,a) →
    BodyExpr.ArmSchedule d arms y.ty s a w r m →
    q.toCx = scanCx { c with met := none } →
    visit scanDepth q (n-1) (.value x) = .ok () →
    lay c.st layDepth y.ty = some σ →
    ArmVisits c b m x s arms →
    (BodyLayout.ArmPlan.plan q x.sp false y.ty (n-1) arms).run scanDepth q false y.ty = .ok () →
    work σ ∧
    ∀ term, tr (n-1) .empty Γ c x = .ok ⟨σ,term⟩ →
      Branches scanDepth q Γ c y.ty τ (n-2) arms x.sp term
        (OrderedChildren scanDepth q Γ c y.ty σ τ (n-2+1) arms d a w r.ty)
        (FlatChildren scanDepth q Γ c y.ty τ (n-2) arms d a w r.ty)

/-- Both dispatch paths consume their scoped recursive translations
at the checked visits. The result exposes the translated heads and
bodies needed by dispatch. -/
theorem Inputs.replay {rs : BodyLimits.RequestRoots st} {act dep xs tail fuel}
    {base : Cx} {y : V} {start : St}
    {work : Ty → Prop}
    (children : Inputs scanDepth c Γ (n+2) d start x arms s w τ work)
    (provided : work σ → ∃ term, tr (n+1) .empty Γ c x = .ok ⟨σ,term⟩)
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs act dep b xs tail fuel Γ base)
    (context : c.st = base.st ∧ c.unit = base.unit)
    (slot : SlotInSuffix (.mk (.match_ x arms) s) z (if act then rs.state else .bool)
      tail act dep b xs)
    (trace : BodyExpr.Trace (d+1) start (.mk (.match_ x arms) s) w raw m v z)
    (valid : RhsIndices start w) (slots : RhsSlots c start z (.mk (.match_ x arms) s))
    (tags : Tags.Valid c.st) (fresh : BodyExpr.MatchScope c) (frame : BodyExpr.Frame c.st start Γ c)
    (first : (Check.exprAt d x none).run start = .ok (y,a))
    (schedule : BodyExpr.ArmSchedule d arms y.ty s a w raw m)
    (same : q.toCx = scanCx { c with met := none })
    (subject : visit scanDepth q (n+1) (.value x) = .ok ())
    (layout : lay c.st layDepth y.ty = some σ)
    (all : ArmVisits c start m x s arms)
    (plan : (BodyLayout.ArmPlan.plan q x.sp false y.ty (n+1) arms).run scanDepth q false y.ty = .ok ())
    (rows : TypeRows q.toCx m)
    (depth : n+2 ≤ d) (intervals : MatchIntervals q.toCx d start z x arms) :
    ∃ term, tr (n+1) .empty Γ c x = .ok ⟨σ,term⟩ ∧
      Branches scanDepth q Γ c y.ty τ n arms x.sp term
        (Heads scanDepth q Γ c y.ty σ τ (n+1) arms)
        (FlatBodies scanDepth q Γ c τ n arms (BodyLimits.ctors q y.ty)) := by
  obtain ⟨_,_,_,run⟩ := trace.continuation
  have after := frame.transport (BodyExpr.exprPreserves first)
  obtain ⟨recurse,branches⟩ :=
    children run valid slots fresh frame after first schedule same subject layout all plan
  obtain ⟨term,child⟩ := provided recurse
  have work := branches term child
  obtain ⟨le,state,val⟩ :=
    (Index.step d).exprAt _ none Index.Good.none (Index.Extent.refl _) valid.1 first
  refine ⟨term,child,?_,?_⟩
  · intro use retry
    exact replayOrderedHeads selected here context slot same fresh after first schedule
      trace plan ⟨state,Index.Bound.more le valid.2⟩ (Index.Good.val val) rows
      (by omega) layout intervals (work.1 use retry)
  intro cs pts table fields known ctors scanned
  have declaration : ∀ id, y.ty = .def_ id → c.st.types[id]? = m.types[id]? := by
    intro id hit
    have good := Index.Good.val val
    rw [hit] at good
    rw [same] at rows
    exact rows id (Nat.lt_of_lt_of_le (Index.Good.allocated good) (scheduleSize schedule))
  intro Δ k rest ts binds e reached checked pick scan
  exact replayFlatHeads selected here context slot tags same table fresh after first schedule
    trace plan ⟨state,Index.Bound.more le valid.2⟩ (Index.Good.val val) declaration depth
    known intervals (work.2 table fields known ctors scanned) reached checked pick scan

/-- At a let initializer the selected slot fixes the end of the
expression trace. In an action it also fixes the negative action probe.
The declaration row used by replay comes from this same checker run. -/
theorem Inputs.replayLet {rs : BodyLimits.RequestRoots st} {act p ann xs tail fuel pos}
    {y : V} {start : St}
    (children : Inputs scanDepth { c with met := mark } Γ (n+2) d start x arms s w τ
      (SubjectWork scanDepth c Γ mark (n+1) start x))
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs act (if act then (d+3)+1 else d+3) b
      (.let_ p ann (.mk (.match_ x arms) s) pos :: xs) tail fuel Γ c)
    (beginRhs : BeforeRhs (p := p) act (d+3) b ann (.mk (.match_ x arms) s) w start)
    (trace : BodyExpr.Trace (d+1) start (.mk (.match_ x arms) s) w raw m v z)
    (frame : BodyExpr.Frame st start Γ c)
    (first : (Check.exprAt d x none).run start = .ok (y,a))
    (schedule : BodyExpr.ArmSchedule d arms y.ty s a w raw m)
    (same : q.toCx = scanCx { c with met := none })
    (subject : visit scanDepth q (n+1) (.value x) = .ok ())
    (layout : lay c.st layDepth y.ty = some σ)
    (plan : (BodyLayout.ArmPlan.plan q x.sp false y.ty (n+1) arms).run scanDepth q false y.ty = .ok ())
    (budget : n+2 ≤ fuel) (intervals : MatchIntervals q.toCx d start z x arms) :
    let marked := { c with met := mark }
    ∃ term, tr (n+1) .empty Γ marked x = .ok ⟨σ,term⟩ ∧
      Branches scanDepth q Γ marked y.ty τ n arms x.sp term
        (Heads scanDepth q Γ marked y.ty σ τ (n+1) arms)
        (FlatBodies scanDepth q Γ marked τ n arms (BodyLimits.ctors q y.ty)) := by
  obtain ⟨_,_,_,run⟩ := trace.continuation
  have slot : SlotInSuffix (.mk (.match_ x arms) s) z (if act then rs.state else .bool)
      tail act (if act then (d+3)+1 else d+3) b (.let_ p ann (.mk (.match_ x arms) s) pos :: xs) := by
    cases act with
    | false => exact .value beginRhs run
    | true =>
      obtain ⟨_,_,read,probe⟩ := beginRhs
      exact .step (by intros; contradiction) read probe run
  obtain ⟨_,_,hc⟩ := here.checked
  obtain ⟨history⟩ := checkedHistory hc
  obtain ⟨unit,depth⟩ := here.path.matchBounds history selected
  have tags : Tags.Valid c.st := by rw [here.finalState]; exact Tags.checked hc
  have scope := (here.matchScope tags unit).scope
  have eq : q.toCx = scanCx c := by
    rw [same,← BodyRecords.ValueScan.unmarkedStatements here.path]
  have valid := here.rhsIndices selected beginRhs
  have slots := here.rhsSlots selected beginRhs run
  have tables := (here.rhsTables selected beginRhs run).body run trace.body
  have all : ArmVisits c start m x s arms := visits eq run trace.body frame tables valid slots
  have rows : TypeRows q.toCx m := by rw [eq]; exact tables.during.rows
  have post := subjectSuffix trace.body first schedule tables.toRhsSuffix
  have provided := subjectTerm (mark := mark) selected here beginRhs run frame first eq subject layout
    { tables with toRhsSuffix := post }
  exact children.replay provided selected here ⟨rfl,rfl⟩ slot trace valid slots tags
    ⟨scope.active,scope.separate,scope.spare,scope.self,scope.locals,scope.flat⟩
    ⟨⟨frame.scope.receiver,frame.scope.visible⟩,rfl,frame.unit,frame.owner,frame.recording,frame.ordinary⟩
    first schedule same subject layout all plan rows (by split at depth <;> omega) intervals

/-- Match the scanner's scrutinee slot to the checked operand before
selecting either translation proof. The arm plan uses the operand span. -/
private theorem scannedSubject {y : V} (mark : Option (Nat × Nat × Nat))
    (fresh : c.met = none) (frame : BodyExpr.Frame st b Γ c)
    (seen : Scanned (scanDepth+2) (scanCx c) n (.value (.mk (.match_ x arms) s)))
    (run : (Check.exprAt (d+3) (.mk (.match_ x arms) s) w).run b = .ok (v,z))
    (first : (Check.exprAt d x none).run b = .ok (y,a))
    (slots : RhsSlots c b z (.mk (.match_ x arms) s)) :
    BodyExpr.Frame c.st b Γ { c with met := mark } ∧
    ∃ (q : ScanCx) (ρ : Ty), q.toCx = scanCx { c with met := none } ∧ q.toCx = scanCx c ∧
      2 ≤ n-charge c s ∧ c.checkTy x.sp = .ok y.ty ∧ lay c.st layDepth y.ty = some ρ ∧
      visit (scanDepth+1) q (n-charge c s-1) (.value x) = .ok () ∧
      (BodyLayout.ArmPlan.plan q x.sp false y.ty (n-charge c s-1) arms).run
        (scanDepth+1) q false y.ty = .ok () := by
  obtain ⟨caller,_,q,scanner,budget,ok⟩ := operandScan mark fresh frame seen
  have eq : q.toCx = scanCx c := by
    have clear : ({ c with met := none } : Cx) = c := by simp [← fresh]
    rw [scanner]; exact congrArg scanCx clear
  have paid := BodyLimits.Failure.valueSite (d := scanDepth+1) ok
  rw [BodyLayout.ValueBranch.matching.run (s := s) paid.1 paid.2,BodyLayout.branchRun] at ok
  obtain ⟨pass,t,typed,plan⟩ := BodyLayout.ArmPlan.passed (d := scanDepth+1) ok
  rw [budget] at pass plan
  obtain ⟨site,room⟩ := BodyLimits.Failure.valueSite (d := scanDepth) pass
  have fuel : 2 ≤ n-charge c s := by omega
  have full : ValueRun (d+1) b (.mk (.match_ x arms) s) w z := ⟨v,.inl run⟩
  have keep := slots trivial (InsideValue.scrutinee full first (.here first))
  obtain ⟨_,read,_,same⟩ := TypeWrite.agreement first frame.recording keep
  rw [same rfl] at read
  unfold BodyLimits.typed at typed
  rw [eq] at typed site
  have agree : t = y.ty := Option.some.inj (typed.symm.trans read)
  subst t
  obtain ⟨ρ,layout⟩ := BodyExpr.siteLayout site typed
  have checked : c.checkTy x.sp = .ok y.ty := by rw [Cx.checkTy,read]; rfl
  exact ⟨caller,q,ρ,scanner,eq,fuel,checked,layout,pass,plan⟩

/-- Selected match initializers in both block modes. Derive the
subject scan, dispatch plan and matching scope from the reached let. -/
theorem Inputs.translateLet {rs : BodyLimits.RequestRoots st} {act p ann xs tail fuel pos}
    {start : St}
    (children : Inputs (scanDepth+1) { c with met := mark } Γ (n-charge c s) d start x arms s w τ
      (SubjectWork (scanDepth+1) c Γ mark (n-charge c s-1) start x))
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs act (if act then (d+3)+1 else d+3) b
      (.let_ p ann (.mk (.match_ x arms) s) pos :: xs) tail fuel Γ c)
    (beginRhs : BeforeRhs (p := p) act (d+3) b ann (.mk (.match_ x arms) s) w start)
    (run : (Check.exprAt (d+3) (.mk (.match_ x arms) s) w).run start = .ok (v,z))
    (frame : BodyExpr.Frame st start Γ c)
    (seen : Scanned (scanDepth+2) (scanCx c) n (.value (.mk (.match_ x arms) s)))
    (budget : n-charge c s ≤ fuel)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (output : lay st layDepth v.ty = some τ) :
    ∃ term, tr (n-charge c s) .empty Γ { c with met := mark }
      (.mk (.match_ x arms) s) = .ok ⟨τ,term⟩ := by
  obtain ⟨i,r,m,depth,trace⟩ := BodyExpr.traceExpr run
  have eq : i = d+1 := by omega
  subst i
  obtain ⟨y,a,first,schedule⟩ := BodyExpr.matchRun trace.body
  have outside : Guard.Observed.PhaseInputs (scanCx c) :=
    Guard.Observed.Registration.phases (scanCx c)
  have steps : MatchSteps (scanCx c) start z arms :=
    ⟨fun _ _ _ mem _ cost => Guard.Observed.matchIntervals selected here beginRhs run outside mem cost⟩
  have fresh := BodyRecords.ValueScan.unmarkedStatements here.path
  obtain ⟨_,q,ρ,scanner,same,paid,checked,layout,subject,plan⟩ :=
    scannedSubject mark fresh frame seen run first (here.rhsSlots selected beginRhs run)
  rw [show n-charge c s-1 = n-charge c s-2+1 by omega] at subject plan
  rw [show n-charge c s = n-charge c s-2+2 by omega] at children ⊢
  obtain ⟨term,child,branches⟩ := children.replayLet selected here beginRhs trace frame first
    schedule scanner subject layout plan (by omega) (by
      rw [same]
      have depth := here.path.checkerDepth
      refine ⟨by split at depth <;> omega,_,Want.activeAt selected here beginRhs run,?_,
        Guard.Observed.backedAtRhs selected here beginRhs,steps⟩
      have sep := Want.separated selected here beginRhs run
      let key : Slots.Focus := ⟨BodyQuant.wantAddress c s none,Slots.Mode.ofState start⟩
      have child {a : SExpr} (h : Slots.Good (RecordingFrame.localFocus s) a) :
          Slots.Good key a := h.imp_right fun apart _ => apart ⟨rfl,rfl⟩
      obtain ⟨subj,rows⟩ := Slots.Good.takeExprKind_match_ sep
      refine ⟨child subj,?_⟩
      rintro ⟨p,body,loc⟩ mem
      exact child (rows _ mem))
  have result := rhsNumericRead run frame (here.rhsSlot selected beginRhs run) output
  have clear := (here.rhsTables selected beginRhs run).visible
  have armsOk := dispatch (c := { c with met := mark }) (term := term) scanner clear layout plan branches
  exact translate (c := { c with met := mark }) skip
    (BodyExpr.collectionRead (cx := c) result) checked child armsOk

theorem rhsMatch (tags : Tags.Valid c.st) (fresh : c.met = none) (scope : BodyExpr.MatchScope c)
    (bounds : c.unit < c.st.units.size ∧ n+3 ≤ d)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.match_ x arms) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c) (tables : RhsTables c b z)
    (valid : RhsIndices b w) (slots : RhsSlots c b z (.mk (.match_ x arms) s))
    (seen : Scanned (scanDepth+2) (scanCx c) n (.value (.mk (.match_ x arms) s)))
    (result : BodyExpr.NumericRead c s σ)
    (children : Inputs (scanDepth+1) { c with met := mark } Γ (n-charge c s) (d-3) b x arms s w σ
      (fun ρ => ∃ term, tr (n-charge c s-1) .empty Γ { c with met := mark } x = .ok ⟨ρ,term⟩)) :
    ∃ t, tr (n-charge c s) .empty Γ { c with met := mark }
      (.mk (.match_ x arms) s) = .ok ⟨σ,t⟩ := by
  obtain ⟨i,r,m,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    obtain ⟨y,a,first,schedule⟩ := BodyExpr.matchRun body
    obtain ⟨caller,q,ρ,scanner,eq,fuel,checked,layout,pass,plan⟩ :=
      scannedSubject mark fresh frame seen run first slots
    have all : ArmVisits c b m x s arms := visits eq run body frame (tables.body run body) valid slots
    have marked : BodyExpr.MatchScope { c with met := mark } :=
      ⟨scope.active,scope.separate,scope.spare,scope.self,scope.locals,scope.flat⟩
    have after := caller.transport (BodyExpr.exprPreserves first)
    obtain ⟨recurse,branches⟩ :=
      children run valid slots marked caller after first schedule scanner pass layout all plan
    obtain ⟨term,child⟩ := recurse
    have work := branches term child
    rw [show n-charge c s-1 = n-charge c s-2+1 by omega] at child plan
    obtain ⟨le,state,val⟩ :=
      (Index.step i).exprAt _ none Index.Good.none (Index.Extent.refl _) valid.1 first
    have armsOk := dispatch (c := { c with met := mark }) (term := term) scanner tables.visible layout plan
      ⟨fun use retry => orderedHeads (c := { c with met := mark }) scanner marked after schedule
        ⟨state,Index.Bound.more le valid.2⟩ (Index.Good.val val)
        (tables.body run body).during.toTables tables.registry bounds.1 tables.visible
        (by omega) layout (work.1 use retry),
       fun names fields known ctors scanned =>
         flatHeads (c := { c with met := mark }) tags scanner names marked after schedule
         ⟨state,Index.Bound.more le valid.2⟩ (Index.Good.val val)
         (tables.body run body).during.toTables tables.registry bounds.1 tables.visible
         (by omega) known (work.2 names fields known ctors scanned)⟩
    rw [show n-charge c s = n-charge c s-2+2 by omega]
    exact translate (c := { c with met := mark }) skip
      (BodyExpr.collectionRead (cx := c) result) checked child armsOk

end MatchRhs
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
