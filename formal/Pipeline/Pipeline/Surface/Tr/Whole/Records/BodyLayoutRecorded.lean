import Pipeline.Surface.Tr.Whole.Records.BodyLayoutDiagnosis
import Pipeline.Surface.Tr.Whole.Records.BodyLayoutRetention

/-! F0019, #440. Nominal references in a checked layout are allocated.
Use the actual recording after both pending queues have run. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyHistory.Index (Good recorded extent)
open BodyLimits (RequestRoots Problem stateScope scanRoot Result roots scan boundVisit bounds)

variable {st : Check.St} {t : Check.Ty} {k : BodyLimits.Kind}
  {g : Graph} {m : String} {rs : RequestRoots st}

/-- Every field of a recorded nominal type has the same allocation
bound as its parent, even across recursive declarations. -/
theorem Fault.allocated {widths n seen} (fault : Fault st widths n seen t k)
    (rows : Good (extent st) st.types) (root : Good (extent st) t) :
    k ≠ .missingRecord := by
  induction fault <;> try (intro same; contradiction)
  case absent missing =>
    have hit := Array.getElem?_eq_getElem (Good.allocated root) (xs := st.types)
    rw [missing] at hit
    contradiction
  case field decl member _ ih =>
    have row := Good.unsome (Good.rewrite decl (Good.arrayIndex rows))
    exact ih (Good.field (Good.records (Good.kind row) _ member))
  case payload decl ctor member _ ih =>
    have row := Good.unsome (Good.rewrite decl (Good.arrayIndex rows))
    have a := Good.variants (Good.kind row) _ ctor
    exact ih (Good.field (Good.fields a _ member))
  case tuple member _ ih => exact ih (Good.tupleTy root _ member)
  case option _ ih => exact ih (Good.optTy root)
  case set _ ih => exact ih (Good.setTy root)
  case seq _ ih => exact ih (Good.seqTy root)
  case key _ ih => exact ih (Good.mapTy root).1
  case value _ ih => exact ih (Good.mapTy root).2

/-- Use the checked result of the selected initializer to establish the
root allocation. No target layout or scanner outcome is required. -/
theorem Diagnosis.checked {limits key}
    (why : Diagnosis st t k limits) (hc : Check.checkModel g m true = .ok st)
    (initial : st.callables.get? key = some (.action [] t)) : k ≠ .missingRecord := by
  obtain ⟨history⟩ := BodyHistory.checkedHistory hc
  have inv := recorded history
  have result := (Good.action (Good.unsome (Good.rewrite initial (inv.callables key)))).2
  rcases why with h | ⟨rfl,_⟩
  · exact h.allocated inv.types result
  · exact nofun

/-- Follow the actual checked fields. A nominal edge uses the final row,
including fields filled after reserving a recursive or generic type. -/
theorem FieldOf.good {c : BodyLimits.ScanCx} {u}
    (edge : FieldOf c t u) (rows : Good (extent c.st) c.st.types)
    (parent : Good (extent c.st) t) : Good (extent c.st) u := by
  cases edge with
  | set => exact Good.setTy parent
  | seq => exact Good.seqTy parent
  | option => exact Good.optTy parent
  | key => exact (Good.mapTy parent).1
  | value => exact (Good.mapTy parent).2
  | tuple item => exact Good.tupleTy parent _ item
  | field _ decl _ item =>
    have row := Good.unsome (Good.rewrite decl (Good.arrayIndex rows))
    exact Good.field (Good.records (Good.kind row) _ item)
  | payload _ decl ctor item =>
    have row := Good.unsome (Good.rewrite decl (Good.arrayIndex rows))
    have a := Good.variants (Good.kind row) _ ctor
    exact Good.field (Good.fields a _ item)

/-- Start at the checked initializer signature. No assumption about
success of the layout scan or of target translation is needed. -/
theorem Path.origin {c : BodyLimits.ScanCx} {depth n key l h}
    (path : Path c depth t n (.range l h))
    (hc : Check.checkModel g m true = .ok c.st)
    (initial : c.st.callables.get? key = some (.action [] t)) :
    BodyHistory.Index.Origin (extent c.st) l h := by
  obtain ⟨history⟩ := BodyHistory.checkedHistory hc
  have inv := recorded history
  have walk : ∀ {i u}, Path c depth t i u → Good (extent c.st) u := by
    intro i u p
    induction p with
    | here => exact (Good.action (Good.unsome (Good.rewrite initial (inv.callables key)))).2
    | child _ _ edge ih => exact edge.good inv.types ih
  cases (show BodyHistory.Index.Nominal _ _ from walk path) with
  | range src => exact src
  | scalar bad => contradiction

theorem Path.recorded {c : BodyLimits.ScanCx} {depth n key l h k}
    (path : Path c depth t n (.range l h))
    (hc : Check.checkModel g m true = .ok c.st)
    (initial : c.st.callables.get? key = some (.action [] t))
    (side : k ∈ [l,h]) : c.st.boundExprs.get? k ≠ none := by
  obtain ⟨_,_,_,_,_,_,_,run,rest⟩ := path.origin hc initial
  exact intervalRecorded run rest side

/-- Only an exclusive literal strictly above the minimum integer can
change between the expression check and the payload stored by the checker.
Even in that case the scanner visits the original span. -/
inductive PayloadOf : Expr → Bool → Expr → Bool → Prop where
  | same : PayloadOf e dec e dec
  | fold (inBounds : (-(2^63 : Int) < i && i < 2^63) = true) :
      PayloadOf (.mk (.int i) sp) true (.mk (.int (i-1)) sp) false

private theorem payloadOf {original e u unit dec adjust}
    (eq : Check.boundPayload original unit dec = (e,u,adjust)) :
    unit = u ∧ PayloadOf original dec e adjust := by
  unfold Check.boundPayload at eq
  split at eq
  · split at eq
    · cases eq; exact ⟨rfl,.fold (by assumption)⟩
    · cases eq; exact ⟨rfl,.same⟩
  · cases eq; exact ⟨rfl,.same⟩

/-- The visitor reads the first writer, which can differ from the
range occurrence recovered by Path.origin. The saved owner and annotation
context are the ones at that write. -/
def EndpointSource (st : Check.St) (k : String) (e : Expr) (u : Nat) (adjust : Bool) : Prop :=
  ∃ d original dec s v z post name out,
    BodyHistory.Stable s st ∧ BodyHistory.Pass.modeBits st = BodyHistory.Pass.modeBits s ∧
    (Check.boundConstAt (d+1) original dec).run s = .ok (k,out) ∧
    (Check.exprAt d original (some .int)).run
      {s with body := Check.freshBody (.const false)} = .ok (v,z) ∧
    post = {z with body := s.body} ∧ s.cur = u ∧ post.cur = u ∧
    Check.boundPayload original u dec = (e,u,adjust) ∧ PayloadOf original dec e adjust ∧
    post.boundExprs.get? k = none ∧
    Check.recordBound post (e,u,adjust) name = .ok (k,out) ∧
    st.boundNames.get? k = some (post.boundInfo name)

private theorem scopedEndpoint {d original s v post}
    (check : (Check.withBody (Check.freshBody (.const false))
      (Check.exprAt d original (some .int))).run s = .ok (v,post)) :
    ∃ z, (Check.exprAt d original (some .int)).run
      {s with body := Check.freshBody (.const false)} = .ok (v,z) ∧
      post = {z with body := s.body} := by
  obtain ⟨z,expr⟩ := BodyHistory.withBodyRun check
  have restored : post = {z with body := s.body} := by
    unfold Check.withBody at check
    simp only [StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,StateT.run_pure] at check
    obtain ⟨⟨a,b⟩,good,last⟩ := BodyHistory.bindResult check
    change tryCatch ((Check.exprAt d original (some .int)).run
      {s with body := Check.freshBody (.const false)}) _ = _ at good
    rw [expr] at good
    cases good; cases last; rfl
  exact ⟨z,expr,restored⟩

/-- Extract both histories from a single indexed writer, including at
the cut immediately before an enclosing signature is installed. -/
theorem firstExit {e u adjust key info}
    (source : BodyHistory.Index.FirstWrite st key (e,u,adjust) info) :
    ∃ d original dec s v z post name out,
      BodyHistory.Index.State (extent s) s ∧ BodyHistory.Index.ExitTrail z st ∧
      BodyHistory.Index.KeepsSlots z (BodyHistory.Index.occupied st) ∧
      BodyHistory.Index.PreservesTypes (BodyHistory.Index.cells z) (BodyHistory.Index.cells st) ∧
      BodyHistory.Pass.ResFrame z st ∧ BodyHistory.Index.KeepsConstants s.consts st.consts ∧
      BodyHistory.Stable s st ∧ BodyHistory.Pass.modeBits st = BodyHistory.Pass.modeBits s ∧
      (Check.boundConstAt (d+1) original dec).run s = .ok (key,out) ∧
      (Check.exprAt d original (some .int)).run
        {s with body := Check.freshBody (.const false)} = .ok (v,z) ∧
      post = {z with body := s.body} ∧ s.cur = u ∧ post.cur = u ∧
      Check.boundPayload original u dec = (e,u,adjust) ∧ PayloadOf original dec e adjust ∧
      post.boundExprs.get? key = none ∧
      Check.recordBound post (e,u,adjust) name = .ok (key,out) ∧
      info = some (post.boundInfo name) := by
  obtain ⟨input,flags,run,check,absent,payload,write,scope,valid,prior,saved,types,resolutions,constants,calls⟩ := source
  rename_i d original dec s v post name out
  obtain ⟨z,expr,restored⟩ := scopedEndpoint check
  obtain ⟨unit,stored⟩ := payloadOf payload
  have effect : BodyHistory.Pass.Progress true s post :=
    BodyHistory.Pass.Safe.progress (fun _ _ =>
      BodyHistory.Pass.Safe.withBody ((BodyHistory.Pass.step d).exprAt _ _ _ _)) check
  rw [restored] at saved types resolutions calls
  exact ⟨d,original,dec,s,v,z,post,name,out,valid.withEntries prior,calls,saved,types,resolutions,constants,input,flags,
    run,expr,restored,effect.cur.symm.trans unit,unit,
    by rw [unit] at payload; exact payload,
    stored,absent,write,scope⟩

theorem endpointSnapshot {e u adjust key}
    (hc : Check.checkModel g m true = .ok st)
    (hit : st.boundExprs.get? key = some (e,u,adjust)) :
    ∃ d original dec s v z post name out,
      BodyHistory.Index.State (extent s) s ∧ s.record = true ∧
      BodyHistory.Index.KeepsSlots z (BodyHistory.Index.occupied st) ∧
      BodyHistory.Index.PreservesTypes (BodyHistory.Index.cells z) (BodyHistory.Index.cells st) ∧
      BodyHistory.Pass.ResFrame z st ∧ BodyHistory.Index.KeepsConstants s.consts st.consts ∧
      (∀ {rs}, roots st = .ok rs → BodyHistory.Pass.CallFrame z st) ∧
      BodyHistory.Pass.Published z.ctors st.ctors ∧ BodyHistory.Index.PopulatedRows st.units z.types st.types ∧
      BodyHistory.Index.PatternSlots z st ∧
      BodyHistory.Stable s st ∧ BodyHistory.Pass.modeBits st = BodyHistory.Pass.modeBits s ∧
      (Check.boundConstAt (d+1) original dec).run s = .ok (key,out) ∧
      (Check.exprAt d original (some .int)).run
        {s with body := Check.freshBody (.const false)} = .ok (v,z) ∧
      post = {z with body := s.body} ∧ s.cur = u ∧ post.cur = u ∧
      Check.boundPayload original u dec = (e,u,adjust) ∧ PayloadOf original dec e adjust ∧
      post.boundExprs.get? key = none ∧
      Check.recordBound post (e,u,adjust) name = .ok (key,out) ∧
      st.boundNames.get? key = some (post.boundInfo name) := by
  obtain ⟨history⟩ := BodyHistory.checkedHistory hc
  obtain ⟨d,original,dec,s,v,z,post,name,out,valid,calls,saved,types,resolutions,constants,input,flags,rest⟩ :=
    firstExit ((recorded history).entries _ _ hit)
  have active : s.record = true := by
    have modes := flags.symm.trans (BodyHistory.Pass.historyModes history).1
    rw [BodyHistory.recordingStartOfStable (w := history)
      (BodyHistory.resolvedInputStability history)] at modes
    exact congrArg Prod.fst modes
  refine ⟨d,original,dec,s,v,z,post,name,out,valid,active,saved,types,resolutions,constants,?_,calls.2.1,calls.2.2.1,calls.2.2.2,input,flags,rest⟩
  intro rs selected
  exact calls.1.frame ((BodyHistory.Index.headerEnv history).log
    (BodyHistory.Pass.unique (BodyLimits.roots_distinctDeclarations selected)))

open BodyHistory in
/-- Use the same first write for the resolution, signature and owner.
The lookup occurs in the expression exit state, before restoration of
the surrounding body and insertion of this endpoint. -/
theorem endpointCallSnapshot {e u adjust key}
    (hc : Check.checkModel g m true = .ok st) (selected : roots st = .ok rs)
    (hit : st.boundExprs.get? key = some (e,u,adjust))
    (computed : ∀ i sp, e ≠ .mk (.int i) sp) :
    ∃ d, ∃ s : Check.St, ∃ v z name,
      (Check.exprAt d e (some .int)).run {s with body := Check.freshBody (.const false)} =
        .ok (v,z) ∧
      z.boundExprs.get? key = none ∧ st.boundNames.get? key = some (z.boundInfo name) ∧
      s.record = true ∧ s.cur = u ∧ Pass.ResFrame z st ∧ Pass.CallFrame z st := by
  obtain ⟨d,original,dec,s,v,z,post,name,out,_,active,_,_,res,_,calls,_,_,_,_,_,_,expr,rfl,
    home,_,_,stored,fresh,_,scope⟩ := endpointSnapshot hc hit
  cases stored with
  | fold => exact False.elim (computed _ _ rfl)
  | same => exact ⟨d,s,v,z,name,expr,fresh,scope,active,home,res,calls selected⟩

theorem endpointSource {e u adjust key}
    (hc : Check.checkModel g m true = .ok st)
    (hit : st.boundExprs.get? key = some (e,u,adjust)) :
    EndpointSource st key e u adjust := by
  obtain ⟨d,original,dec,s,v,z,post,name,out,_,_,_,_,_,_,_,_,_,_,source⟩ := endpointSnapshot hc hit
  exact ⟨d,original,dec,s,v,z,post,name,out,source⟩

/-- Nonliteral endpoints are checked exactly as scanned. In particular,
a shared computed key uses the unit and specialization of its writer. -/
theorem EndpointSource.computed {key e u adjust}
    (src : EndpointSource st key e u adjust)
    (nonliteral : ∀ i sp, e ≠ .mk (.int i) sp) :
    ∃ d s v z name, BodyHistory.Stable s st ∧ s.cur = u ∧
      BodyHistory.Pass.modeBits st = BodyHistory.Pass.modeBits s ∧
      (Check.exprAt d e (some .int)).run
        {s with body := Check.freshBody (.const false)} = .ok (v,z) ∧
      st.boundNames.get? key = some (z.boundInfo name) := by
  obtain ⟨d,original,dec,s,v,z,post,name,out,input,flags,_,expr,rfl,unit,_,_,stored,_,_,scope⟩ := src
  cases stored with
  | same => exact ⟨d,s,v,z,name,input,unit,flags,expr,scope⟩
  | fold => exact False.elim (nonliteral _ _ rfl)

/-- Look up the first failure by position. Earlier equal predicates are
still distinct occurrences of the request. -/
def FirstFailure {α : Type} (xs : List α) (visit : α → Result) (p : Problem) : Prop :=
  ∃ before x after, xs = before ++ x :: after ∧
    (∀ y ∈ before, visit y = .ok ()) ∧ visit x = .error p

variable {p : Problem}

private theorem firstFailure {α : Type} {xs : List α} {visit : α → Result}
    (h : forIn xs PUnit.unit (fun x _ => do visit x; pure (.yield PUnit.unit)) = .error p) :
    FirstFailure xs visit p := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    rcases failedBind h with head | ⟨_,head,tail⟩
    · rcases failedBind head with bad | ⟨_,_,bad⟩
      · exact ⟨[],x,xs,rfl,by simp,bad⟩
      contradiction
    obtain ⟨_,ok,step⟩ := BodyLimits.splitRun head
    cases step
    obtain ⟨ys,a,zs,rfl,prior,bad⟩ := ih tail
    exact ⟨x :: ys,a,zs,rfl,List.forall_mem_cons.mpr ⟨ok,prior⟩,bad⟩

theorem FirstFailure.position {α : Type} {xs : List α} {visit : α → Result}
    (h : FirstFailure xs visit p) :
    ∃ i : Nat, ∃ x, xs[i]? = some x ∧ visit x = .error p ∧
      ∀ j < i, ∀ y, xs[j]? = some y → visit y = .ok () := by
  obtain ⟨before,x,after,rfl,prior,bad⟩ := h
  refine ⟨before.length,x,by simp,bad,?_⟩
  intro j lt y atIndex
  rw [List.getElem?_append_left lt] at atIndex
  exact prior _ (List.mem_of_getElem? atIndex)

inductive RootFailure (rs : RequestRoots st) (p : Problem) : Prop where
  | initial (bad : scanRoot st true rs.initial = .error p)
  | next (init : scanRoot st true rs.initial = .ok ())
      (bad : scanRoot st true rs.next = .error p)
  | predicate (init : scanRoot st true rs.initial = .ok ())
      (step : scanRoot st true rs.next = .ok ())
      (first : FirstFailure rs.tests (fun q => scanRoot st false q.val) p)

theorem rootFailure (selected : roots st = .ok rs) (bad : scan st = .error p)
    (shape : ∃ S, Front.lay st Front.layDepth rs.state = some S)
    (seen : bounds boundVisit (stateScope st rs.initial.unit) rs.initial.site 400 rs.state = .ok ()) :
    RootFailure rs p := by
  obtain ⟨S,lay⟩ := shape
  have ok : BodyLimits.layout (stateScope st rs.initial.unit) rs.initial.site rs.state = .ok () := by
    simp only [BodyLimits.layout,stateScope,lay,Option.isNone_some,Bool.false_eq_true,↓reduceIte]
    rfl
  unfold scan at bad
  rw [selected] at bad
  rcases failedBind bad with impossible | ⟨_,eq,rest⟩
  · contradiction
  cases eq
  rcases failedBind rest with impossible | ⟨_,_,rest⟩
  · exact nomatch (ok.symm.trans impossible)
  rcases failedBind rest with impossible | ⟨_,_,rest⟩
  · exact nomatch (seen.symm.trans impossible)
  rcases failedBind rest with init | ⟨_,init,rest⟩
  · exact .initial init
  rcases failedBind rest with step | ⟨_,step,rest⟩
  · exact .next init step
  rcases failedBind rest with loop | ⟨_,_,last⟩
  · exact .predicate init step (firstFailure loop)
  contradiction

/-- Reduction for the error side of casesOfScan. After state
limits only a failed endpoint expression or the first failing body
remains. Both kinds of missing recording contradict the checker run. -/
theorem checkedFailure {key} {goal : Prop}
    (hc : Check.checkModel g m true = .ok st)
    (initial : st.callables.get? key = some (.action [] rs.state))
    (selected : roots st = .ok rs) (bad : scan st = .error p)
    (limit : ∀ tag, Located (stateScope st rs.initial.unit) rs.initial.site p →
      p.kind = .limit tag → StateLimit (stateScope st rs.initial.unit) rs.state {} tag → goal)
    (expression : ∀ {n lo hi k e u adjust},
      Path (stateScope st rs.initial.unit) 400 rs.state (n+1) (.range lo hi) →
      k ∈ [lo,hi] → st.boundExprs.get? k = some (e,u,adjust) →
      EndpointSource st k e u adjust →
      boundVisit (endpoint (stateScope st rs.initial.unit) k u) (1000-2) e = .error p → goal)
    (body : ∀ S, Front.lay st Front.layDepth rs.state = some S →
      bounds boundVisit (stateScope st rs.initial.unit) rs.initial.site 400 rs.state = .ok () →
      RootFailure rs p → goal) : goal := by
  rcases classify selected bad with ⟨loc,tag,eq,witness⟩ | pending
  · exact limit tag loc eq witness
  cases pending with
  | declaration _ _ why => exact False.elim (why.checked hc initial rfl)
  | bound _ _ path side missing => exact False.elim (path.recorded hc initial side missing)
  | expression path side hit failed => exact expression path side hit (endpointSource hc hit) failed
  | bodies shape seen =>
    have first := rootFailure selected bad shape seen
    obtain ⟨S,lay⟩ := shape
    exact body S lay seen first

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
