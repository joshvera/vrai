import Pipeline.Surface.Tr.Whole.Records.BodyImplicitCall
import Pipeline.Surface.Tr.Whole.Records.BodyRecordNameSite

/-! F0019, #440. An inferred Some has a callee path but no resolution
write. Spend its resolution occurrence before entering the payload.
The argument may itself contain arbitrary calls. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits.Occurrence

variable {p : _root_.Surface.Path} {sp s : Span} {args : List Arg} {b a z : St}
  {k : FocusAt true} {n d : Nat}

local notation "walk" => BodyLimits.Occurrence.visit
/-- An occurrence can be plugged into a surrounding checker visit by
splitting the source budget and composing the actual state transitions. -/
structure Vacant (e : SExpr) (pos : Span) (b z : St) : Prop where
  cost : ∀ n, ByRole.Cost pos (walk n (.expr e)) 1 .resolution
  keep : ∀ {k : FocusAt true} {n}, k.key.span = pos →
    ByRole.Room pos (walk n (.expr e)) 1 .resolution → State k b → State k z

set_option maxHeartbeats 1400000 in
private theorem finish {e : SExpr} {v w}
    (run : ValueRun d b e w z) (body : (Check.exprBodyAt d e w).run b = .ok (v,a))
    (h : State k a) : State k z := by
  have inner {y t} (hit : (Check.exprInnerAt (d+1) e w).run b = .ok (y,t)) : State k t := by
    rw [Check.exprInnerAt,StateT.run_bind,body,BodyHistory.okBind] at hit
    clear body
    repeat' first
      | simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
          pure_bind,Check.unit] at hit
      | split at hit
      | cases hit
    all_goals exact ⟨⟨h.names,h.consts,h.structs,h.types,h.impls,h.builtin,h.model,h.specs,
      h.calls,h.files⟩,h.mode,h.protectedSite,h.outside,h.vacant⟩
  obtain ⟨_,full | raw⟩ := run
  · rw [Check.exprAt] at full
    obtain ⟨_,_,first,meet⟩ := bindRun full
    exact (Slots.Safe.expectedV _ _ _ (by trivial) (inner first) meet).1
  exact inner raw

/-- Use the same path charge as the records lane's directArguments.
Here the call may be nested, with no preceding action probe. -/
theorem Inferred.vacant (seen : Inferred p sp args s b z) :
    Vacant (.mk (.call (.mk (.path p) sp) args) s) p.span b z := by
  obtain ⟨d,x,w,y,a,v,rfl,_,payload,run,body⟩ := seen.payload
  let args : List Arg := [.mk none x]
  have growth (m : Nat) : ByRole.Grows p.span
      (args.forM fun (.mk _ e) => walk m (.expr e)) .resolution :=
    ByRole.growsList (by rintro ⟨_,_⟩; exact ByRole.growsVisit)
  have path := fun m => PathVisit.Form.resolutionCost (s := sp) m (.plain (p := p))
  constructor
  · intro n
    cases n with
    | zero => intro _ _ bad; contradiction
    | succ m =>
      rw [BodyLimits.Occurrence.visit]
      exact ByRole.Cost.seq (i := 0) ByRole.growsAdd ((path m).seq (growth m))
  intro k n eq room h
  cases n with
  | zero => obtain ⟨_,_,fail,_⟩ := room; contradiction
  | succ m =>
    rw [BodyLimits.Occurrence.visit] at room
    have tail := (room.split ByRole.growsAdd ((path m).seq (growth m))).2
    have apart : child k (args.forM fun (.mk _ e) => walk m (.expr e)) := by
      intro _
      rw [eq]
      exact (tail.split (path m) (growth m)).2.none (growth m)
    have childOK : Good k x :=
      (apart.each (by rintro ⟨_,_⟩; exact ByRole.growsVisit) (.mk none x) List.mem_cons_self).expr
    exact finish run body (((Slots.step d).exprAt _ _ childOK h payload).1)

open BodyStmt (Suffixes binding)
open BodyLimits (ScanCx roots RequestRoots)

variable {xs : List SStmt} {tail : SExpr} {r : Check.Ty} {act : Bool} {v : Option V}
  {g : Graph} {model : String} {c : ScanCx} {rs : RequestRoots c.st}

theorem Vacant.prefixCost (site : Vacant tail sp a z) :
    ByRole.Cost sp (suffixSites n xs tail) 1 .resolution :=
  ByRole.Cost.seq (ByRole.growsList fun _ => ByRole.growsStmt) (site.cost n)

/-- A checked statement ahead of the occurrence cannot touch its
resolution, in either the pure loop or the action loop. -/
private theorem prefixStep {stmt : SStmt} (good : Good k stmt) (h : State k b)
    (run : (if act then Check.stepStmtAt d stmt else binding d stmt).run b = .ok ((),a)) :
    State k a := by
  cases act with
  | true => exact ((Slots.step d).stepStmtAt _ good h run).1
  | false =>
    cases stmt with
    | require | requireLet => contradiction
    | let_ _ _ _ loc =>
      obtain ⟨_,_,⟨_,_,_,ann,expr,_,pat⟩⟩ := BodyStmt.rhsRun (sp := loc) run
      have start := (optMap good.1 (fun te ok => (Slots.step d).tyAt te ok) h ann).1
      have mid := ((Slots.step d).exprAt _ _ good.2 start expr).1
      exact ((Slots.step d).letPatternAt _ _ _ mid pat).1

theorem Vacant.prefix (site : Vacant tail k.key.span a z)
    (pre : TailSlot.Prefix d act a b xs) (h : State k b)
    (room : ByRole.Room k.key.span (suffixSites n xs tail) 1 .resolution) : State k z := by
  induction pre with
  | here =>
    rw [suffixNil] at room
    exact site.keep rfl room h
  | next head _ ih =>
    rw [suffixCons] at room
    obtain ⟨front,rest⟩ := room.split ByRole.growsStmt site.prefixCost
    exact ih (prefixStep (child.stmt (d := n) fun _ => front.none ByRole.growsStmt) h head) rest

private theorem sameExit {u out} (run : Suffixes d r tail z act v b xs)
    (other : Suffixes d r tail u act out b xs) : z = u := by
  induction run with
  | value last =>
    cases other with
    | value check => rw [last] at check; cases check; rfl
  | action last =>
    cases other with
    | action check => rw [last] at check; cases check; rfl
  | cons first _ _ ih =>
    cases other with
    | cons check _ rest =>
      rw [first] at check
      cases check
      exact ih rest

/-- Apply the records history argument to a returned value, including
a nested occurrence protected over the return expression. -/
theorem Vacant.absent {w : History g model c.st} {i q outer}
    (site : Vacant tail sp a z) (selected : roots c.st = .ok rs) (pos : At w i q)
    (key : q.key = c.key) (unit : q.start.cur = c.unit) (ordinary : OrdinaryLoop q)
    (body : q.item.body = .mk xs tail outer) (enter : Check.enter.run q.start = .ok ((),b))
    (pre : TailSlot.Prefix (checkDepth-1) q.sig.action a b xs)
    (trace : Suffixes (checkDepth-1) q.sig.result tail z q.sig.action v b xs) :
    BodyLimits.resolved c sp = none := by
  have cost : ByRole.Cost sp (bodySites q.item) 1 .resolution := by
    rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites]
    exact site.prefixCost
  have keep : BodyRecords.KeepsName q sp := by
    intro k addr t run h
    have same : k.key.span = sp := by rcases addr with eq|eq <;> rw [eq] <;> rfl
    obtain ⟨row,idx,hit⟩ := Option.bind_eq_some_iff.mp pos.position
    obtain ⟨ph⟩ := phases w
    have line := lines ph (Pass.unique (BodyLimits.roots_distinctDeclarations selected))
      (List.mem_of_getElem? idx)
    have room : ByRole.Room sp (bodySites q.item) 1 .resolution := by
      rw [(line.block _ hit).2.1]
      obtain ⟨item,mem,src⟩ := List.mem_flatMap.mp line.source
      have file := ByRole.fileRoom (role := .resolution)
        (BodyLimits.roots_spanInjective selected) line.unit sp
      exact ByRole.itemRoom (file.each (fun _ => ByRole.growsItem) item mem) _ src
    rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites] at room
    obtain ⟨_,_,loop,left⟩ := ordinarySuffixRun (BodyStmt.plainAt pos) ordinary body enter run
    rw [← sameExit trace loop] at left
    rw [← same] at site room
    exact (Slots.Safe.leave (site.prefix pre (Slots.Safe.enter h enter).1 room) left).1
  obtain ⟨mono,plain⟩ := BodyRecords.recordedAbsent selected pos cost keep
  rw [BodyLimits.resolved,Cx.resAtRec,← key,← unit,mono]
  exact plain

/-- Rule out a dispatch failure on the very visit that discharges
the name occurrence. The scanner accepts neither a missing function
signature nor an invalid constructor index through the fallback. -/
theorem noGap {w err} (hc : Check.checkModel g model true = .ok c.st)
    (selected : roots c.st = .ok rs)
    (lookup : CompoundLookup c n (.call (.mk (.path p) sp) args) s err)
    (ok : BodyLimits.site c s = .ok ())
    (run : ValueRun d b (.mk (.call (.mk (.path p) sp) args) s) w z)
    (valid : Index.State (Index.extent b) b) (want : Index.Good (Index.extent b) w)
    (home : b.cur = c.unit) (later : Pass.During z c.st) (saved : Saved c z s)
    (frame : Vacant (.mk (.call (.mk (.path p) sp) args) s) p.span b z →
      BodyLimits.resolved c p.span = none) : False := by
  obtain ⟨loc,_,issue⟩ := lookup.missing
  obtain ⟨clean,plain,gap⟩ := Requirements.callReady (p := p)
    (x := .mk (.path p) sp) (.inl ⟨_,rfl⟩) issue
  obtain ⟨v,a,body,after⟩ := run.body
  have none : ¬ DispatchWrite c p.span a := by
    intro write
    obtain ⟨_,read,target⟩ := run.dispatch body home later saved clean write
    exact target.excludes read hc selected gap
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ d =>
    rw [Check.exprBodyAt.eq_def] at body
    dsimp only [Expr.k] at body
    cases d with
    | zero => rw [Check.callExprAt] at body; contradiction
    | succ d =>
      have branch := (classify body valid want (after.trans later)
        lookup.root.registry selected plain).resolve_right none
      have empty := frame (branch.inferredAt ok run saved body).vacant
      rcases gap.unresolved hc selected with ⟨_,read,_⟩ | ⟨_,_,read,_⟩ <;>
        rw [empty] at read <;> contradiction

open BodyStmt (Suffixes)

/-- Keep type writes and absent names on the same suffix. Each uses
its own occurrence role, even when their spans coincide. -/
theorem returned {f : FnItem} {outer}
    (evidence : RecordedSuffix g model c f act xs tail)
    (selected : roots c.st = .ok rs) (body : f.body = .mk xs tail outer) :
    ∃ a r z out, Suffixes (checkDepth-1) r tail z act out a [] ∧
      Index.State (Index.extent a) a ∧ Index.Good (Index.extent a) r ∧ a.cur = c.unit ∧
      Pass.During z c.st ∧
      (∀ {x u}, TailSlot.Inside (checkDepth-1) r act a tail x u → Saved c u x.sp) ∧
      ∀ {pos}, Vacant tail pos a z → BodyLimits.resolved c pos = none := by
  obtain ⟨w,j,q,b,_,_,_,visit,key,item,unit,action,ordinary,enter,_,_⟩ := evidence
  subst act
  have eq := (congrArg (·.body) item).trans body
  obtain ⟨row,hit,pos⟩ := Option.bind_eq_some_iff.mp visit.position
  have mem := List.mem_of_getElem? hit
  obtain ⟨ph⟩ := phases w
  have after := ((Pass.intervals ph).cut _ mem).2
  obtain ⟨_,_,block,finish⟩ := callableInterval (w.completed _ mem) pos
  obtain ⟨endState,_,loop,leave⟩ :=
    ordinarySuffixRun (BodyStmt.plainAt visit) ordinary eq enter block
  have tables : Pass.During endState c.st := by
    apply Pass.During.trans _ (finish.trans after)
    cases leave
    exact ⟨.same rfl rfl rfl rfl rfl rfl rfl,rfl,.same rfl rfl,.same rfl rfl rfl,rfl,.same rfl rfl,.same rfl⟩
  obtain ⟨start,result⟩ := Index.signatureAt visit
  obtain ⟨le,entry,_⟩ := Index.Safe.enter (Index.Extent.refl _) start enter
  have loc : b.cur = c.unit := by cases enter; exact unit
  obtain ⟨a,pre,last⟩ := TailSlot.prefixOf loop
  obtain ⟨valid,ret,home⟩ := pre.indices entry (Index.Bound.more le result)
  refine ⟨a,_,_,_,last,valid,ret,home.trans loc,tables,?_,
    fun site => site.absent selected visit key unit ordinary eq enter pre loop⟩
  intro x u site
  obtain ⟨cost,localRun⟩ := fromOrdinarySuffix (u := u) (e := x) (BodyStmt.plainAt visit)
    ordinary eq enter site.costSuffix fun _ h active room {_ _} trace =>
      pre.keep site h active room trace
  have keep := committed selected visit cost localRun
  refine ⟨keep.typed.active,keep.survives rfl (keep.unit.trans unit).symm key.symm,?_⟩
  intro off name _
  rw [← key]
  exact keep.noShadow off name

/-- A missing-name frontier cannot be the direct result of a pure
callable, regardless of its prefix or specialization. -/
theorem noReturn {f : FnItem} {outer err i}
    (evidence : RecordedSuffix g model c f false xs (.mk (.call (.mk (.path p) sp) args) s))
    (hc : Check.checkModel g model true = .ok c.st) (selected : roots c.st = .ok rs)
    (body : f.body = .mk xs (.mk (.call (.mk (.path p) sp) args) s) outer)
    (lookup : CompoundLookup c n (.call (.mk (.path p) sp) args) s err)
    (gap : Frontier err i (.job c n (.value (.mk (.call (.mk (.path p) sp) args) s))))
    (bad : Child.run i (.job c n (.value (.mk (.call (.mk (.path p) sp) args) s))) = .error err) :
    False := by
  cases i with
  | zero => cases gap
  | succ i =>
    rcases valueFailure hc (d := i) (n := n)
        (e := .mk (.call (.mk (.path p) sp) args) s) bad with ⟨_,_,tag,_⟩ | clean
    · rw [gap.missingRecord] at tag; contradiction
    obtain ⟨_,_,_,_,trace,valid,ret,home,tables,save,frame⟩ := returned evidence selected body
    obtain ⟨site,_,_,expr⟩ := TailSlot.result (d := checkDepth-2) (by simp) trace
    obtain ⟨_,run⟩ := ValueRun.full expr
    exact noGap hc selected lookup clean.clean run valid (Index.Good.some ret) home tables
      (save site) frame

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
