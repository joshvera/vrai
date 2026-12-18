import Pipeline.Surface.Tr.Whole.Records.BodyEndpointDispatch

/-! F0019, #440. Carry a resolution that the checker did not write
through either endpoint of a range and the surrounding annotation. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence
open BodyLimits (ScanCx roots RequestRoots)

variable {b a t z : St} {d : Nat} {x lo hi : Expr} {sp s loc : Span}
  {inc dec : Bool} {l r key : String} {te : TypeExpr} {v : V} {pat : Pattern}

local notation "walk" => BodyLimits.Occurrence.visit

abbrev boundStart (b : St) : St := {b with body := Check.freshBody (.const false)}

/-- Keep the exact checker exit before restoring the enclosing body.
A reused key still runs its expression before recording the bound. -/
theorem boundVisit (run : (Check.boundConstAt (d+1) x dec).run b = .ok (key,z)) :
    ∃ v a, (Check.exprAt d x (some .int)).run (boundStart b) = .ok (v,a) ∧
      (∃ name, Check.recordBound {a with body := b.body} (Check.boundPayload x a.cur dec) name = .ok (key,z)) ∧
      Pass.During a z ∧
      ∀ {k : FocusAt true}, State k a → State k z := by
  obtain ⟨v,post,name,checked,write⟩ := endpointWrite run
  obtain ⟨a,expr⟩ := withBodyRun checked
  refine ⟨v,a,expr,?_⟩
  have original := checked
  unfold Check.withBody at checked
  simp only [StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,StateT.run_pure] at checked
  obtain ⟨⟨_,_⟩,good,last⟩ := bindResult checked
  change tryCatch ((Check.exprAt d x (some .int)).run (boundStart b)) _ = _ at good
  rw [expr] at good
  cases good
  cases last
  have restore : Pass.During a {a with body := b.body} :=
    ⟨.same rfl rfl rfl rfl rfl rfl rfl,rfl,.same rfl rfl,.same rfl rfl rfl,rfl,
      .same rfl rfl,.same rfl,.same rfl rfl,.same rfl rfl rfl⟩
  refine ⟨⟨name,write⟩,restore.trans (Pass.boundWrite run original rfl write).during,?_⟩
  intro k h
  unfold Check.recordBound at write
  dsimp only at write
  repeat' first | split at write | contradiction |
    (cases write; apply State.plain h <;> rfl)

structure VacantType (te : TypeExpr) (pos : Span) (b z : St) : Prop where
  cost : ∀ n, ByRole.Cost pos (walk n (.ty te)) 1 .resolution
  keep : ∀ {k : FocusAt true} {n}, k.key.span = pos →
    ByRole.Room pos (walk n (.ty te)) 1 .resolution → State k b → State k z

theorem Vacant.lower
    (site : Vacant lo sp (boundStart b) a)
    (expr : (Check.exprAt d lo (some .int)).run (boundStart b) = .ok (v,a))
    (run : (Check.tyAt (d+2) (.mk (.range lo hi inc) s)).run b = .ok (.range l r,z)) :
    VacantType (.mk (.range lo hi inc) s) sp b z := by
  obtain ⟨mid,left,right⟩ := intervalWrites run
  obtain ⟨_,_,hit,_,_,finish⟩ := boundVisit left
  rw [expr] at hit
  cases hit
  constructor
  · rintro (_|n)
    · intro _ _ bad; contradiction
    rw [BodyLimits.Occurrence.visit]
    exact ByRole.Cost.seq (site.cost n) ByRole.growsVisit
  rintro k (_|n) eq room h
  · obtain ⟨_,_,fail,_⟩ := room; contradiction
  rw [BodyLimits.Occurrence.visit] at room
  obtain ⟨low,high⟩ := room.split (site.cost n) ByRole.growsVisit
  rw [← eq] at high
  have away : Good k hi := child.expr fun _ => high.none ByRole.growsVisit
  have entry : State k (boundStart b) := by apply State.plain h <;> rfl
  exact ((Slots.step _).boundConstAt _ _ away (finish (site.keep eq low entry)) right).1

theorem Vacant.upper {mid}
    (site : Vacant hi sp (boundStart mid) a)
    (expr : (Check.exprAt d hi (some .int)).run (boundStart mid) = .ok (v,a))
    (left : (Check.boundConstAt (d+1) lo false).run b = .ok (l,mid))
    (right : (Check.boundConstAt (d+1) hi (!inc)).run mid = .ok (r,z)) :
    VacantType (.mk (.range lo hi inc) s) sp b z := by
  obtain ⟨_,_,hit,_,_,finish⟩ := boundVisit right
  rw [expr] at hit
  cases hit
  constructor
  · rintro (_|n)
    · intro _ _ bad; contradiction
    rw [BodyLimits.Occurrence.visit]
    exact ByRole.Cost.seq ByRole.growsVisit (site.cost n)
  rintro k (_|n) eq room h
  · obtain ⟨_,_,fail,_⟩ := room; contradiction
  rw [BodyLimits.Occurrence.visit] at room
  obtain ⟨low,high⟩ := room.split ByRole.growsVisit (site.cost n)
  rw [← eq] at low
  have away : Good k lo := child.expr fun _ => low.none ByRole.growsVisit
  have pre := ((Slots.step _).boundConstAt _ _ away h left).1
  exact finish (site.keep eq high (by apply State.plain pre <;> rfl))

theorem VacantType.annotation
    (site : VacantType te sp b a)
    (post : ∀ {k : FocusAt true}, Good k x → State k a → State k t) :
    VacantHead (.let_ pat (some te) x loc) sp b t := by
  constructor
  · intro n
    rw [statements]
    exact ByRole.Cost.seq ByRole.growsVisit ((site.cost n).seq ByRole.growsVisit)
  intro k n eq room h
  rw [statements] at room
  obtain ⟨ann,rhs⟩ := (room.split ByRole.growsVisit
    ((site.cost n).seq ByRole.growsVisit)).2.split (site.cost n) ByRole.growsVisit
  rw [← eq] at rhs
  have away : Good k x := child.expr fun _ => rhs.none ByRole.growsVisit
  exact post away (site.keep eq ann h)

set_option maxHeartbeats 2200000 in
private theorem actionRest {w} {k : FocusAt true}
    (run : (Check.stepStmtAt (d+1) (.let_ pat (some te) x loc)).run b = .ok ((),t))
    (read : ((some te).mapM (Check.tyAt d)).run b = .ok (w,a))
    (clear : Good k x) (old : State k a) : State k t := by
  rw [Check.stepStmtAt.eq_def] at run
  dsimp only at run
  rw [StateT.run_bind,read,okBind] at run
  have _ih := Slots.step d
  have applyRest {work : Check.M Unit} (hit : work.run a = .ok ((),t)) (safe : Slots.Safe k work) :
      State k t := (safe old hit).1
  apply applyRest run
  checker_slots

variable {c : ScanCx} {g : Graph} {m : String} {rs : RequestRoots c.st}
  {f : FnItem} {act : Bool} {before after : List SStmt} {tail : Expr}

theorem prefixOwner (pre : TailSlot.Prefix d act a b before) :
    Pass.Effect true b a ∧ PathVisit.owner a = PathVisit.owner b := by
  induction pre with
  | here => exact ⟨.refl _,rfl⟩
  | @next stmt t b _ run _ ih =>
    refine ⟨(BodyStmt.headEffect run).trans ih.1,ih.2.trans ?_⟩
    apply PathVisit.inactiveOwner
    intro k off h
    have clear (e : Expr) : Good k e := .inr (fun l => (off l).elim)
    have good : Good k stmt := by
      cases stmt with
      | require x _ | requireLet _ x _ => exact clear x
      | let_ _ _ x _ => exact ⟨fun _ _ => AllowedAt.source (fun l => (off l).elim),clear x⟩
    exact (afterHead good h run).1

set_option maxHeartbeats 2200000 in
private theorem actionAfter {w}
    (run : (Check.stepStmtAt (d+1) (.let_ pat (some te) x loc)).run b = .ok ((),t))
    (read : ((some te).mapM (Check.tyAt d)).run b = .ok (w,a)) : Pass.During a t := by
  rw [Check.stepStmtAt.eq_def] at run
  dsimp only at run
  rw [StateT.run_bind,read,okBind] at run
  have _ih := Pass.step d
  have applyRest {work : Check.M Unit} (hit : work.run a = .ok ((),t)) (safe : Pass.Safe work) :
      Pass.During a t := (safe.progress (b := true) hit).during
  apply applyRest run
  checker_effect

theorem annotationVisit
    (evidence : RecordedSuffix g m c f act (before ++ .let_ pat (some te) x loc :: after) tail)
    (selected : roots c.st = .ok rs)
    (body : f.body = .mk (before ++ .let_ pat (some te) x loc :: after) tail s) :
    ∃ b a ty, (Check.tyAt (if act then checkDepth-2 else checkDepth-1) te).run b = .ok (ty,a) ∧
      Index.State (Index.extent b) b ∧ ProbeScope c b ∧ b.cur = c.unit ∧ Pass.During a c.st ∧
      ∀ {pos}, VacantType te pos b a → BodyLimits.resolved c pos = none := by
  obtain ⟨_,_,_,_,loop,entry,result,loc,tables,base,_,frame⟩ := interval evidence selected body
  obtain ⟨b,t,pre,head,actual,more⟩ := StatementSlot.splitAt loop
  have scope := (base.scope selected).move (prefixOwner pre).1 (prefixOwner pre).2
  obtain ⟨valid,_,unit⟩ := pre.indices entry result
  have home := unit.trans loc
  have later := (StatementSlot.during more).trans tables
  have keep := fun {pos} (site : VacantHead _ pos b t) => frame ((site.suffix more).prefix pre)
  cases head with
  | value read expr pattern _ _ =>
    rw [Option.mapM_some,← bind_pure_comp] at read
    obtain ⟨_,_,ty,ret⟩ := bindRun read
    cases ret
    have e := ((Pass.step _).exprAt _ _).progress (b := true) expr
    have p := ((Pass.step _).letPatternAt _ _ _).progress (b := true) pattern
    refine ⟨_,_,_,ty,valid,scope,home,(e.trans p).during.trans later,fun site => keep (site.annotation ?_)⟩
    intro k clear h
    exact ((Slots.step _).letPatternAt _ _ _
      ((Slots.step _).exprAt _ _ clear h expr).1 pattern).1
  | step read _ _ =>
    have orig := read
    rw [Option.mapM_some,← bind_pure_comp] at read
    obtain ⟨_,_,ty,ret⟩ := bindRun read
    cases ret
    exact ⟨_,_,_,ty,valid,scope,home,(actionAfter actual orig).trans later,
      fun site => keep (site.annotation (fun clear h => actionRest actual orig clear h))⟩

/-- An endpoint can use its enclosing specialization or the ordinary
table. In the latter case no specialization can shadow the empty key. -/
theorem absentAt {target : ScanCx}
    (evidence : RecordedSuffix g m c f act before tail)
    (empty : BodyLimits.resolved c sp = none)
    (st : target.st = c.st) (unit : target.unit = c.unit)
    (owner : target.key = c.key ∨ target.key = "") :
    BodyLimits.resolved target sp = none := by
  rw [BodyLimits.resolved,Cx.resAtRec,st,unit]
  rcases owner with eq | eq
  · rw [eq]; exact empty
  obtain ⟨w,_⟩ := evidence
  rw [eq,(Slots.emptyKey w c.unit sp).2.owner (c.unit,sp.lo,sp.hi)]
  rw [BodyLimits.resolved,Cx.resAtRec] at empty
  cases row : c.st.monoRes.get? (c.key,c.unit,sp.lo,sp.hi) <;> rw [row] at empty
  · exact empty
  contradiction

/-- Check freshness after the expression exits. A nested bound may have
claimed the same key during this very visit. -/
def PriorEndpoint (c : ScanCx) (key : String) (a : St) : Prop :=
  ∃ old, a.boundExprs.get? key = some old ∧ c.st.boundExprs.get? key = some old ∧
    c.st.boundNames.get? key = a.boundNames.get? key

def BoundOrigin (c : ScanCx) (key : String) (dec : Bool) (x : Expr) (b a : St) : Prop :=
  PriorEndpoint c key a ∨
    (a.boundExprs.get? key = none ∧
      c.st.boundExprs.get? key = some (Check.boundPayload x c.unit dec) ∧
      (endpoint c key c.unit).key = (if b.inMono || b.synthetic then c.key else ""))

theorem boundOrigin {name}
    (expr : (Check.exprAt d x (some .int)).run (boundStart b) = .ok (v,a))
    (write : Check.recordBound {a with body := b.body} (Check.boundPayload x a.cur dec) name = .ok (key,z))
    (withinKey : (b.inMono || b.synthetic) = true → b.within = some c.key)
    (home : b.cur = c.unit)
    (post : Pass.During a z) (later : Pass.During z c.st) :
    BoundOrigin c key dec x (boundStart b) a := by
  cases old : a.boundExprs.get? key with
  | some prior => exact .inl ⟨prior,old,(post.trans later).bounds _ _ old⟩
  | none =>
    obtain ⟨final,owners⟩ := later.bounds _ _ (Index.firstPayload write old)
    have info := owners.trans ((BodyLimits.recordBound_preserves write).2.2 old)
    have unit : a.cur = c.unit :=
      (((Pass.step d).exprAt _ _).progress (b := true) expr).cur.trans home
    refine .inr ⟨old,?_,?_⟩
    · rw [unit] at final; exact final
    have same := Prod.mk.inj (PathVisit.exprOwner expr)
    change c.st.boundOwner key = _
    rw [Check.St.boundOwner,info]
    change (if a.inMono || a.synthetic then a.within.getD "" else "") = _
    rw [same.1,same.2]
    change (if (boundStart b).inMono || (boundStart b).synthetic then b.within.getD "" else "") = _
    split
    · rename_i on; rw [withinKey on]; rfl
    rfl

/-- The absence conclusion is about the very same expression visit,
including the caller's later statements and the whole checker suffix. -/
structure ClearEndpoint (c : ScanCx) (key : String) (dec : Bool) (x : Expr)
    (d : Nat) (b a : St) : Prop where
  visit : ∃ v, (Check.exprAt d x (some .int)).run b = .ok (v,a)
  active : b.record = true
  withinKey : (b.inMono || b.synthetic) = true → b.within = some c.key
  home : b.cur = c.unit
  later : Pass.During a c.st
  origin : BoundOrigin c key dec x b a
  empty : ∀ {pos}, Vacant x pos b a → ∀ {target : ScanCx}, target.st = c.st → target.unit = c.unit →
    (target.key = c.key ∨ target.key = "") → BodyLimits.resolved target pos = none

/-- The first writer reads the actual saved scope, independently of
which caller later scans this key. -/
theorem ClearEndpoint.absent {reader : ScanCx}
    (seen : ClearEndpoint c key dec x d b a) (fresh : a.boundExprs.get? key = none)
    (site : Vacant x sp b a) (st : reader.st = c.st) :
    BodyLimits.resolved (endpoint reader key c.unit) sp = none := by
  rcases seen.origin with ⟨_,prior,_⟩ | ⟨_,_,owner⟩
  · exact nomatch fresh.symm.trans prior
  apply seen.empty (target := endpoint reader key c.unit) site st rfl
  change reader.st.boundOwner key = _ ∨ reader.st.boundOwner key = _
  rw [st,show c.st.boundOwner key = _ from owner]
  split <;> simp

theorem ClearEndpoint.reused {old}
    (seen : ClearEndpoint c key dec x d b a) (hit : b.boundExprs.get? key = some old) :
    PriorEndpoint c key a := by
  obtain ⟨_,expr⟩ := seen.visit
  have prior := (((Pass.step _).exprAt _ _).progress (b := true) expr).bounds _ _ hit
  exact ⟨_,prior.1,seen.later.bounds _ _ prior.1⟩

/-- Use one ordered traversal for callable annotations and ownerless
declaration checks. The latter need no artificial enclosing callable. -/
theorem checkedBounds {ty}
    (run : (Check.tyAt (d+2) (.mk (.range lo hi inc) s)).run b = .ok (ty,z))
    (active : b.record = true)
    (withinKey : (b.inMono || b.synthetic) = true → b.within = some c.key)
    (home : b.cur = c.unit) (later : Pass.During z c.st)
    (frame : ∀ {pos}, VacantType (.mk (.range lo hi inc) s) pos b z →
      ∀ {target : ScanCx}, target.st = c.st → target.unit = c.unit →
        (target.key = c.key ∨ target.key = "") → BodyLimits.resolved target pos = none) :
    ∃ mid l r lowExit highExit,
      (Check.tyAt (d+2) (.mk (.range lo hi inc) s)).run b = .ok (.range l r,z) ∧
      (Check.boundConstAt (d+1) lo false).run b = .ok (l,mid) ∧
      (Check.boundConstAt (d+1) hi (!inc)).run mid = .ok (r,z) ∧
      ClearEndpoint c l false lo d (boundStart b) lowExit ∧
      ClearEndpoint c r (!inc) hi d (boundStart mid) highExit := by
  have pair := run
  rw [Check.tyAt.eq_def] at pair
  dsimp only at pair
  obtain ⟨l,mid,left,rest⟩ := bindRun pair
  obtain ⟨r,_,right,last⟩ := bindRun rest
  cases last
  obtain ⟨_,_,low,⟨_,wl⟩,postL,_⟩ := boundVisit left
  obtain ⟨_,_,high,⟨_,wh⟩,postH,_⟩ := boundVisit right
  have pre := ((Pass.step _).boundConstAt _ _).progress (b := true) left
  have post := ((Pass.step _).boundConstAt _ _).progress (b := true) right
  have same : PathVisit.owner mid = PathVisit.owner b :=
    PathVisit.inactiveOwner fun {_} off h =>
      ((Slots.step _).boundConstAt _ _ (Or.inr (fun l => (off l).elim)) h left).1
  have next : (mid.inMono || mid.synthetic) = true → mid.within = some c.key :=
    fun on => (Prod.mk.inj same).1.trans (withinKey ((Prod.mk.inj same).2.symm.trans on))
  exact ⟨_,_,_,_,_,run,left,right,
    ⟨⟨_,low⟩,active,withinKey,home,postL.trans (post.during.trans later),
      boundOrigin low wl withinKey home postL (post.during.trans later),
      fun site => frame (site.lower low run)⟩,
    ⟨⟨_,high⟩,pre.record.trans active,next,pre.cur.trans home,postH.trans later,
      boundOrigin high wh next (pre.cur.trans home) postH later,
      fun site => frame (site.upper high left right)⟩⟩

theorem annotationBounds {outer}
    (evidence : RecordedSuffix g m c f act
      (before ++ .let_ pat (some (.mk (.range lo hi inc) s)) x loc :: after) tail)
    (selected : roots c.st = .ok rs)
    (body : f.body = .mk
      (before ++ .let_ pat (some (.mk (.range lo hi inc) s)) x loc :: after) tail outer) :
    ∃ d b mid z l r lowExit highExit, (Check.tyAt (d+2) (.mk (.range lo hi inc) s)).run b = .ok (.range l r,z) ∧
      (Check.boundConstAt (d+1) lo false).run b = .ok (l,mid) ∧
      (Check.boundConstAt (d+1) hi (!inc)).run mid = .ok (r,z) ∧
      ClearEndpoint c l false lo d (boundStart b) lowExit ∧
      ClearEndpoint c r (!inc) hi d (boundStart mid) highExit := by
  obtain ⟨b,z,ty,run,_,scope,home,later,frame⟩ := annotationVisit evidence selected body
  let depth := if act then checkDepth-4 else checkDepth-3
  have depthEq : (if act then checkDepth-2 else checkDepth-1) = depth + 2 := by
    cases act <;> rfl
  rw [depthEq] at run
  obtain ⟨_,_,_,_,_,ty,rest⟩ := checkedBounds (c := c) run scope.active
    (fun _ => scope.within) home later (fun site => absentAt evidence (frame site))
  exact ⟨_,_,_,_,_,_,_,_,ty,rest⟩

/-- At the effective owner of this annotation visit, a missing callable
would require either a stale write or an inherited name. The scope and
suffix exclude the former, and the occurrence proof excludes the latter. -/
theorem ClearEndpoint.noDispatch {pos : Span}
    (seen : ClearEndpoint c key dec x d b z) (hc : Check.checkModel g m true = .ok c.st)
    (selected : roots c.st = .ok rs)
    (classify : ∀ {d b a z v} {target : ScanCx}, target.st = c.st →
      ValueRun d b x (some .int) z →
      (Check.exprBodyAt d x (some .int)).run b = .ok (v,a) →
      Pass.During a c.st → DispatchWrite target pos a ∨ Vacant x pos b z) :
    ∀ {target : ScanCx}, target.st = c.st → target.unit = c.unit →
        target.key = (if b.inMono || b.synthetic then c.key else "") →
        BodyLimits.Failure.resolutionClash target pos = false →
        ∀ {whereAt}, ¬ Requirements.CallGap target pos whereAt := by
  obtain ⟨⟨_,expr⟩,active,withinKey,home,later,_,empty⟩ := seen
  obtain ⟨_,run⟩ := ValueRun.full expr
  intro target state unit key clean whereAt gap
  obtain ⟨v,a,body,after⟩ := run.body
  rcases classify state run body (after.trans later) with ⟨_,_,note,hit⟩ | vacant
  · have keep : Pass.ResFrame z target.st := by rw [state]; exact later.resolutions
    have same := (Prod.mk.inj run.progressOwner.2).2
    have read := run.resolvedWrite (c := target) body (home.trans unit.symm) keep (run.progressOwner.1.record.trans active)
      (fun on => by
        rw [key,← same,on]
        exact (Prod.mk.inj run.progressOwner.2).1.trans (withinKey (same.symm.trans on)))
      (fun off p _ => by
        obtain ⟨hist⟩ := checkedHistory hc
        rw [key,← same,off,state]
        exact (Slots.emptyKey hist p.1 ⟨p.2.1,p.2.2⟩).2.owner p) clean note
    obtain ⟨_,chosen⟩ : ∃ rs, roots target.st = .ok rs := by rw [state]; exact ⟨_,selected⟩
    exact hit.excludes (g := g) (m := m) read (by rw [state]; exact hc) chosen gap
  have absent := empty vacant state unit (by rw [key]; split <;> simp)
  cases gap with
  | invoke read | ctor read => rw [absent] at read; contradiction

inductive MemberSite : ExprKind → Span → Prop where
  | method {x : Expr} {f : Ident} : MemberSite (.method x f args) f.span
  | field {x : Expr} {f : Ident} : MemberSite (.field x f) f.span

theorem ClearEndpoint.noMember {kind pos}
    (seen : ClearEndpoint c key dec (.mk kind s) d b z) (hc : Check.checkModel g m true = .ok c.st)
    (selected : roots c.st = .ok rs) (member : MemberSite kind pos) :
    ∀ {target : ScanCx}, target.st = c.st → target.unit = c.unit →
        target.key = (if b.inMono || b.synthetic then c.key else "") →
        ∀ {fuel whereAt}, ¬ (Requirements.forValue target fuel s kind).issue whereAt .missingRecord := by
  have choice := seen.noDispatch (pos := pos) hc selected
  have classify : ∀ {d b a z v} {target : ScanCx}, target.st = c.st →
      ValueRun d b (.mk kind s) (some .int) z →
      (Check.exprBodyAt d (.mk kind s) (some .int)).run b = .ok (v,a) →
      Pass.During a c.st → DispatchWrite target pos a ∨ Vacant (.mk kind s) pos b z := by
    intro d b a z v target state run body later
    cases member with
    | method =>
      obtain ⟨_,chosen⟩ : ∃ rs, roots target.st = .ok rs := by rw [state]; exact ⟨_,selected⟩
      exact run.methodName (c := target) (by rw [state]; exact later.calls) chosen body
    | field =>
      rcases fieldName run body with vacant | ⟨u,owner,key,t,row,note⟩
      · exact .inr vacant
      have keep := ((Pass.Safe.noteRes _ _).progress (b := true) note).during.trans later
      obtain ⟨hist⟩ := checkedHistory hc
      obtain ⟨ps,found⟩ := keep.getter hist (BodyLimits.roots_distinctDeclarations selected) row
      exact .inl ⟨_,_,note,.function (ps := ps) (t := t) (by rw [state]; exact found)⟩
  intro target state unit key fuel whereAt bad
  cases member with
  | method => exact choice classify (target := target) state unit key (Requirements.methodReady bad).1 (Requirements.methodGap bad)
  | field => exact choice classify (target := target) state unit key (Requirements.fieldReady bad).1 (Requirements.fieldGap bad)

/-- A field or method lookup at a shared key can fail only if this
annotation was a borrower. In that case retain the earlier entry. -/
theorem ClearEndpoint.memberAtWriter {kind pos} {reader : ScanCx}
    (seen : ClearEndpoint c key dec (.mk kind s) d b z)
    (hc : Check.checkModel g m true = .ok c.st)
    (selected : roots c.st = .ok rs) (member : MemberSite kind pos)
    (st : reader.st = c.st) :
    PriorEndpoint c key z ∨
      (c.st.boundExprs.get? key = some (Check.boundPayload (.mk kind s) c.unit dec) ∧
        ∀ {fuel whereAt}, ¬ (Requirements.forValue (endpoint reader key c.unit) fuel s kind).issue
          whereAt .missingRecord) := by
  rcases seen.origin with prior | ⟨_,hit,owner⟩
  · exact .inl prior
  refine .inr ⟨hit,seen.noMember (target := endpoint reader key c.unit) hc selected member st rfl ?_⟩
  change reader.st.boundOwner key = _
  rw [st]
  exact owner

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
