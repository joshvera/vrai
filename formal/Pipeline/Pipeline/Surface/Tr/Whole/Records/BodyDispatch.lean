import Pipeline.Surface.Tr.Whole.Records.BodyReached

/-! F0019, #440. Connect the frozen recording history to selected calls.
Use the public schedule laws as parameters until their proofs land.
No import of the admitted drafts in CheckerLemmas. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodySound
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyLimits (Root RequestRoots roots)
open BodyHistory (History At signature Declaration)
open BodyEntry (Requested CommittedEntry)

variable {g : Graph} {m : String} {st : St} {rs : RequestRoots st}
  {w : History g m st} {r : Root} {step : Bool} {c : Cx}

/-- The three checker results, specialized to one selected recording run. -/
structure Schedule (w : History g m st) : Prop where
  coverage : ∀ {k a}, signature (st.callables.get? k) = some a →
    ∃ i p, At w i p ∧ p.key = k
  declarations : ∀ {i p}, At w i p → Declaration st p.key p.item p.start.cur p.sig
  stable : BodyHistory.Stable w.source w.final

/-- A frame supplies the declaration at each selected occurrence. -/
def Tables (rs : RequestRoots st) : Prop :=
  ∀ {step r c}, Requested rs step r c → st.fnDefs.get? r.key = some (r.fn,r.unit)

/-- A position from coverage has a real dispatch and a committed visit.
The latter can have a different index. We must use its start state when
constructing the initial statement frame. -/
theorem dispatch {i p} (pos : At w i p) :
    (∃ v ∈ w.visits, BodyHistory.dispatched p.key v = true) ∧
    ∃ j q, At w j q ∧ q.key = p.key ∧ CommittedEntry st p.key q.start (.graph g m) ∧
      BodyStmt.BlockTrace q := by
  obtain ⟨u,all⟩ := checkedReached w.checked
  have lists := (Prod.mk.inj (Except.ok.inj (w.trace.symm.trans u.trace))).1
  have here := pos.position
  cases seen : w.visits[i]? with
  | none => rw [seen] at here; contradiction
  | some v =>
    obtain ⟨_,k,sig,z,read,visit⟩ := (all i v).mp (lists ▸ seen)
    cases sig with
    | none =>
      rw [seen,Option.bind_some,visit] at here
      contradiction
    | some sig =>
      obtain ⟨⟨a,atPos,key,_⟩,j,q,found,eq,entry,trace⟩ := visit
      have same := (congrArg BodyHistory.Block.key (BodyHistory.atUnique pos atPos)).trans key
      rw [same]
      exact ⟨⟨v,List.mem_of_getElem? seen,by simp [BodyHistory.dispatched,read]⟩,
        j,q,⟨by rw [lists]; exact found.position,found.owner,found.checked⟩,eq,entry,trace⟩

private theorem requestedArity (req : Requested rs step r c) :
    ∃ a, signature (st.callables.get? r.key) = some a ∧ a.params.length ≤ 1 := by
  cases step with
  | true =>
    rcases req with ⟨_,init,_⟩ | ⟨_,next,_⟩
    · rw [init]; exact ⟨_,rfl,by simp⟩
    · rw [next]; exact ⟨_,rfl,by simp⟩
  | false =>
    obtain ⟨⟨_,test,_,rfl⟩,_⟩ := req
    have hit := test.property
    unfold BodyLimits.BooleanAt at hit
    rw [hit]; exact ⟨_,rfl,by simp⟩

private theorem arguments {f : FnItem} {ps : List Check.Ty}
    (short : ps.length ≤ 1)
    (arity : ps.length = f.params.length + f.selfParam.toList.length) :
    BodyStmt.rootArguments f ps ps = true := by
  unfold BodyStmt.rootArguments
  simp only [beq_self_eq_true,Bool.true_and]
  cases ps with
  | nil =>
    cases recv : f.selfParam <;> cases args : f.params <;>
      simp [recv,args] at arity ⊢
  | cons t ts =>
    have empty : ts = [] := by simpa using short
    subst ts
    cases recv : f.selfParam <;> cases args : f.params <;>
      simp [recv,args] at arity ⊢
    rename_i rest
    cases rest <;> simp_all

/-- The arity from the checker rules out truncated parameter zips.
The table lookup also fixes the item and its home, even for repeated keys. -/
theorem rootLookup (laws : Schedule w) (selected : roots st = .ok rs)
    (tables : Tables rs) : BodyStmt.RootLookup w := by
  intro other step r c sig root req call
  obtain rfl := Except.ok.inj (root.symm.trans selected)
  have table := tables req
  obtain ⟨i,p,atPos,key⟩ := laws.coverage call
  refine ⟨table,key ▸ (dispatch atPos).1,?_⟩
  intro j q atOther same
  have decl := laws.declarations atOther
  rw [same] at decl
  obtain ⟨item,unit⟩ := Prod.mk.inj (Option.some.inj (decl.item.symm.trans table))
  obtain rfl := Option.some.inj (decl.callable.symm.trans call)
  obtain ⟨a,observed,short⟩ := requestedArity req
  obtain rfl := Option.some.inj (call.symm.trans observed)
  exact ⟨item,unit,decl.kind,rfl,rfl,arguments short decl.arity⟩

/-- The checker and scanner lemmas still needed by the statement family.
Each ranges over runs, before any layout or target term is chosen. -/
structure Laws : Prop where
  schedule : ∀ {g m st} {rs : RequestRoots st} (w : History g m st),
    roots st = .ok rs → Schedule w
  recording : ∀ {g m st} {w : History g m st} {i p}, At w i p → p.start.record = true
  budget : ∀ {st} {rs : RequestRoots st} {step r c xs e sp},
    roots st = .ok rs → BodyLimits.scan st = .ok () → Requested rs step r c →
    r.fn.body = .mk xs e sp → xs.length < (if step then 999 else 998)

private theorem context (req : Requested rs step r c) :
    c.st = st ∧ c.unit = r.unit ∧ c.key = r.key ∧ c.active = [c.key] := by
  have bound :
      c = (Cx.forCall st r.unit r.key r.fn.name.text).bindState r.fn →
      c.st = st ∧ c.unit = r.unit ∧ c.key = r.key ∧ c.active = [c.key] := by
    rintro rfl
    unfold Cx.bindState
    split <;> exact ⟨rfl,rfl,rfl,rfl⟩
  cases step with
  | false => exact bound req.2
  | true =>
    rcases req with ⟨_,_,rfl⟩ | ⟨_,_,ctx⟩
    · exact ⟨rfl,rfl,rfl,rfl⟩
    · exact bound ctx

/-- Replay the canonical entry and recover the exact initial lexical scope.
In particular, a later visit cannot supply the recording flag of an earlier one. -/
theorem start (laws : Laws) (hc : Check.checkModel g m true = .ok st)
    (selected : roots st = .ok rs) (tables : Tables rs)
    (req : Requested rs step r c) (Γ : TyEnv) (state : BodyStmt.StateBinding rs r c Γ) :
    ∃ b, BodyEntry.Entry rs step r b c ∧ BodyStmt.Frame b Γ c := by
  obtain ⟨w,entries⟩ := BodyStmt.checkedRoot hc selected
  have sched := laws.schedule w selected
  obtain ⟨b,graph,replay,scope⟩ := entries (rootLookup sched selected tables) req
  refine ⟨b,replay (BodyHistory.recordingStartOfStable sched.stable),?_⟩
  obtain ⟨s,_,entry,unit,within,_,_,entered,_⟩ := graph.block
  obtain ⟨a,call,_⟩ := requestedArity req
  obtain ⟨i,p,visit,key⟩ := sched.coverage call
  obtain ⟨j,q,found,_,committed,_⟩ := (dispatch visit).2
  rw [key] at committed
  have recFlag : s.record = true := by
    rw [BodyEntry.entryUnique entry committed]
    exact laws.recording found
  obtain ⟨_,home,owner,active⟩ := context req
  cases entered
  exact ⟨unit.trans home.symm,by rw [owner]; exact within,active,recFlag,scope Γ state⟩

/-- The first suffix uses the real checker depth and the wrapper cost
of the corresponding translator. -/
theorem site (laws : Laws) (hc : Check.checkModel g m true = .ok st)
    (selected : roots st = .ok rs) (scan : BodyLimits.scan st = .ok ())
    (tables : Tables rs) (req : Requested rs step r c)
    (Γ : TyEnv) (state : BodyStmt.StateBinding rs r c Γ)
    {xs e sp} (body : r.fn.body = .mk xs e sp) :
    ∃ b, BodyEntry.Entry rs step r b c ∧
      BodyStmt.StmtReached rs step (checkDepth-1) b xs e (if step then 999 else 998) Γ c := by
  obtain ⟨b,entry,frame⟩ := start laws hc selected tables req Γ state
  exact ⟨b,entry,⟨g,m,hc⟩,scan,.root entry body,(context req).1,frame,
    laws.budget selected scan req body⟩

open BodyStmt (ActionReached ValueReached)
open BodyHistory (scopeRun bindRun)

variable {xs : List SStmt} {e : SExpr} {sp : Span} {S : Ty}

/-- Init and next install the same top continuation at the checked state
type. Only next needs a state variable in the target environment. -/
theorem actionStart (laws : Laws) (hc : Check.checkModel g m true = .ok st)
    (selected : roots st = .ok rs) (scan : BodyLimits.scan st = .ok ())
    (tables : Tables rs) (req : Requested rs true r c)
    (Γ : TyEnv) (state : BodyStmt.StateBinding rs r c Γ)
    (layout : Front.lay st Front.layDepth rs.state = some S)
    (body : r.fn.body = .mk xs e sp) :
    ∃ b z, ActionReached rs (checkDepth-1) rs.state b xs e z 999 Γ c
      (Alg.act .empty S) (Out.top S) := by
  obtain ⟨b,entry,here⟩ := site laws hc selected scan tables req Γ state body
  obtain ⟨s,z,_,_,_,_,_,entered,run⟩ := entry.block
  change (Check.stepBlock r.fn.body rs.state).run s = .ok ((),z) at run
  rw [body,Check.stepBlock,show checkDepth = (checkDepth-1)+1 from rfl,
    BodyStmt.stepBlockRun] at run
  obtain ⟨_,_,first,loop,_⟩ := scopeRun run
  obtain rfl := (Prod.mk.inj (Except.ok.inj (entered.symm.trans first))).2
  exact ⟨_,_,here,loop,rfl,S,layout,.top⟩

/-- A predicate preserves the result type of the last expression whether
or not the block clears its literal information. -/
theorem valueStart (laws : Laws) (hc : Check.checkModel g m true = .ok st)
    (selected : roots st = .ok rs) (scan : BodyLimits.scan st = .ok ())
    (tables : Tables rs) (req : Requested rs false r c)
    (Γ : TyEnv) (state : BodyStmt.StateBinding rs r c Γ)
    (body : r.fn.body = .mk xs e sp) :
    ∃ b v z, ValueReached rs (checkDepth-1) (some .bool) b xs e v z 998 Γ c .bool := by
  obtain ⟨b,entry,here⟩ := site laws hc selected scan tables req Γ state body
  obtain ⟨s,z,_,_,_,_,_,entered,done⟩ := entry.block
  obtain ⟨result,run,ty⟩ : ∃ v, (Check.block r.fn.body (some .bool)).run s = .ok (v,z) ∧
      v.ty = .bool := done
  rw [body,Check.block,show checkDepth = (checkDepth-1)+1 from rfl,BodyStmt.blockRun] at run
  obtain ⟨_,_,first,inside,_⟩ := scopeRun run
  obtain rfl := (Prod.mk.inj (Except.ok.inj (entered.symm.trans first))).2
  obtain ⟨v,_,loop,last⟩ := bindRun inside
  cases last
  have bool : v.ty = .bool := by split at ty <;> exact ty
  refine ⟨_,v,_,here,loop,rfl,by rw [bool]; rfl,?_⟩
  intro t eq
  cases eq
  rfl

/-- The callable count also discharges the translator's predicate arity test. -/
theorem predicateArity (laws : Laws) (hc : Check.checkModel g m true = .ok st)
    (selected : roots st = .ok rs) (tables : Tables rs) (req : Requested rs false r c) :
    r.fn.selfParam.toList.length + r.fn.params.length = 1 := by
  obtain ⟨w⟩ := BodyHistory.checkedHistory hc
  have sched := laws.schedule w selected
  have table := tables req
  obtain ⟨⟨_,test,_,rfl⟩,_⟩ := req
  have sig : signature (st.callables.get? test.val.key) = some ⟨[rs.state],false,.bool⟩ := by
    have hit := test.property
    unfold BodyLimits.BooleanAt at hit
    rw [hit]; rfl
  obtain ⟨_,p,visit,key⟩ := sched.coverage sig
  have decl := sched.declarations visit
  rw [key] at decl
  have item := (Prod.mk.inj (Option.some.inj (decl.item.symm.trans table))).1
  have typed := Option.some.inj (decl.callable.symm.trans sig)
  have arity := decl.arity
  rw [item,typed,Nat.add_comm] at arity
  exact arity.symm

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodySound
