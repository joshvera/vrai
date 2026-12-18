import Pipeline.Surface.Tr.Whole.Records.BodyExprNested
import Pipeline.Surface.Tr.Whole.Records.BodyStmtOccurrence

/-! F0019, #440. Keep a type slot from a reached suffix through the rest
of the block and the remaining visits of the selected recording. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence
open BodyStmt (Suffixes)

variable {b u : St} {d n : Nat} {xs : List SStmt} {x tail : SExpr} {sp : Span}

/-- The selected expression costs one occurrence. Its recorded type
survives the remaining statements and the tail in the same block. -/
private def SavedSuffix (n d : Nat) (act : Bool) (ret : Check.Ty) (x : SExpr) (u b : St)
    (xs : List SStmt) (tail : SExpr) : Prop :=
  Cost x.sp (suffixSites n xs tail) 1 ∧
  ∀ {mode : Mode} {z out},
    Suffixes d ret tail z act out b xs →
    State (focus mode x.sp) b → b.record = true →
    Room x.sp (suffixSites n xs tail) 1 →
    State (save (focus mode x.sp) u) z ∧ Snapshot (focus mode x.sp) u

private theorem saveGuard {ret e} (p : Nested d b e (some .bool) x u) :
    SavedSuffix n (d+1) true ret x u b (.require e sp :: xs) tail := by
  constructor
  · rw [suffixCons,statements]
    exact Cost.seq (p.cost n) growsSuffix
  intro mode z out trace h active room
  rw [suffixCons,statements] at room
  obtain ⟨node,rest⟩ := room.split (p.cost n) growsSuffix
  cases trace with
  | cons _ head more =>
    cases head with
    | guard test =>
      obtain ⟨after,saved⟩ := p.keep h active node test
      exact ⟨afterSuffix more (rest.none growsSuffix) after,saved⟩

/-- A missed action call resumes ordinary value checking at the probe output. -/
theorem returnedValue {a ret z} (ordinary : Ordinary x)
    (miss : (Check.actionCallAt d x).run b = .ok (none,a))
    (finish : (Check.stepAt (d+1) x ret).run b = .ok ((),z)) :
    ∃ y, (Check.exprAt d x (some ret)).run a = .ok (y,z) := by
  rcases stepValue finish ordinary with ⟨_,_,hit⟩ | ⟨_,_,test,_,_,_,rfl,checked⟩
  · rw [miss] at hit; cases hit
  rw [miss] at test
  cases test
  obtain ⟨_,_,_,rhs⟩ := checked.continuation
  exact ⟨_,rhs⟩

/-- The selected occurrence can be below the returned expression.
A receiver probe may change the state before the actual value check. -/
private theorem saveReturn {a ret e} (ordinary : Ordinary e)
    (miss : (Check.actionCallAt d e).run b = .ok (none,a))
    (p : Nested d a e (some ret) x u) :
    SavedSuffix n (d+1) true ret x u b [] e := by
  constructor
  · rw [suffixNil]; exact p.cost n
  intro mode z out trace h active room
  rw [suffixNil] at room
  have prior := p.probe room h miss
  have flag := (((Pass.step d).actionCallAt e).run (b := true) miss).record.trans active
  cases trace with
  | action finish =>
    obtain ⟨_,rhs⟩ := returnedValue ordinary miss finish
    exact p.keep prior flag room rhs

private theorem saveMatching {ret e pat} (p : Nested d b e none x u) :
    SavedSuffix n (d+1) true ret x u b (.requireLet pat e sp :: xs) tail := by
  constructor
  · rw [suffixCons,statements]
    exact Cost.seq (Cost.seq growsVisit (p.cost n)) growsSuffix
  intro mode z out trace h active room
  rw [suffixCons,statements] at room
  obtain ⟨head,rest⟩ := room.split (Cost.seq growsVisit (p.cost n)) growsSuffix
  cases trace with
  | cons _ hd more =>
    cases hd with
    | matching run pat missing =>
      obtain ⟨saved,recorded⟩ := p.keep h active (head.split growsVisit (p.cost n)).2 run
      have next := ((Slots.step d).patternAt _ _ _ saved pat).1
      exact ⟨afterSuffix more (rest.none growsSuffix) (Safe.missing _ _ next missing).1,recorded⟩

private theorem saveLet {ret e pat} (p : Nested d b e none x u) :
    SavedSuffix n d false ret x u b (.let_ pat none e sp :: xs) tail := by
  have empty := growsOpt (sp := x.sp) (o := (none : BodyStmt.Ann))
    (f := fun x => BodyLimits.Occurrence.visit n (.ty x)) fun _ => growsVisit
  have cost := Cost.seq empty (p.cost n)
  constructor
  · rw [suffixCons,statements]
    exact Cost.seq (Cost.seq growsVisit cost) growsSuffix
  intro mode z out trace h active room
  rw [suffixCons,statements] at room
  obtain ⟨head,rest⟩ := room.split (Cost.seq growsVisit cost) growsSuffix
  have expr := ((head.split growsVisit cost).2.split empty (p.cost n)).2
  cases trace with
  | cons _ hd more =>
    cases hd with
    | value ann run pat _ _ =>
      cases ann
      obtain ⟨saved,recorded⟩ := p.keep h active expr run
      exact ⟨afterSuffix more (rest.none growsSuffix) ((Slots.step d).letPatternAt _ _ _ saved pat).1,
        recorded⟩

private theorem savePredicate (p : Nested d b tail (some .bool) x u) :
    SavedSuffix n d false .bool x u b [] tail := by
  refine ⟨by rw [suffixNil]; exact p.cost n,?_⟩
  intro mode z out trace h active room
  rw [suffixNil] at room
  cases trace with
  | value run => exact p.keep h active room run

private theorem beforeHead {act : Bool} {stmt a} {k : Focus}
    (head : (if act then Check.stepStmtAt d stmt else BodyStmt.binding d stmt).run b = .ok ((),a))
    (good : Good k stmt) (h : State k b) : State k a := by
  cases act with
  | true => exact ((Slots.step d).stepStmtAt _ good h head).1
  | false =>
    cases stmt with
    | require | requireLet => contradiction
    | let_ _ _ _ span =>
      obtain ⟨_,_,⟨_,_,_,ann,expr,_,pat⟩⟩ := BodyStmt.rhsRun (sp := span) head
      have prior := (optMap good.1 (fun t ht => (Slots.step d).tyAt t ht) h ann).1
      have last := ((Slots.step d).exprAt _ _ good.2 prior expr).1
      exact ((Slots.step d).letPatternAt _ _ _ last pat).1

private theorem savePrefix {act : Bool} {stmt a ret}
    (head : (if act then Check.stepStmtAt d stmt else BodyStmt.binding d stmt).run b = .ok ((),a))
    (later : SavedSuffix n d act ret x u a xs tail) :
    SavedSuffix n d act ret x u b (stmt :: xs) tail := by
  constructor
  · rw [suffixCons]; exact Cost.seq growsStmt later.1
  intro mode z out trace h active room
  rw [suffixCons] at room
  obtain ⟨first,rest⟩ := room.split growsStmt later.1
  have prior := beforeHead head (child.stmt fun _ => first.none growsStmt) h
  have flag := (BodyStmt.headEffect head).record.trans active
  cases trace with
  | cons run _ more =>
    rw [head] at run
    cases run
    exact later.2 more prior flag rest

variable {st : St} {rs : BodyLimits.RequestRoots st} {g : Graph} {model : String}
  {c : Cx} {Γ : TyEnv} {fuel : Nat}

private theorem saveBlock {q : BodyHistory.Block} {ss start site}
    (result : q.sig.action = false → q.sig.result = .bool) (plain : q.start.structLets = false)
    (body : q.item.body = .mk ss tail site)
    (entered : Check.enter.run q.start = .ok ((),start))
    (saved : SavedSuffix (checkDepth-1) (checkDepth-1) q.sig.action q.sig.result x u start ss tail) :
    Cost x.sp (bodySites q.item) 1 ∧ SavedInBlock q x u := by
  constructor
  · rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites]
    exact saved.1
  intro mode k h active room z run
  rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites] at room
  have initial := (Safe.enter h entered).1
  have flag : start.record = true := by cases entered; exact active
  have off : start.structLets = false := by cases entered; exact plain
  unfold checkBlock at run
  rw [body] at run
  cases act : q.sig.action with
  | true =>
    rw [act,ite_eq_left rfl,Check.stepBlock,show checkDepth = (checkDepth-1)+1 from rfl,
      BodyStmt.stepBlockRun] at run
    obtain ⟨_,_,enter,loop,left⟩ := scopeRun run
    rw [entered] at enter
    cases enter
    rw [act] at saved
    obtain ⟨final,recorded⟩ := saved.2 (BodyStmt.actionSuffixes off loop) initial flag room
    exact ⟨(Safe.leave final left).1,recorded⟩
  | false =>
    rw [act,ite_eq_right (by decide)] at run
    obtain ⟨_,_,block,last⟩ := bindRun run
    cases last
    have ordinary : Check.fnBlock (.mk ss tail site) q.sig.result =
        Check.block (.mk ss tail site) (some q.sig.result) := by rw [result act]; rfl
    rw [ordinary,Check.block,show checkDepth = (checkDepth-1)+1 from rfl,BodyStmt.blockRun] at block
    obtain ⟨_,_,enter,loop,left⟩ := scopeRun block
    rw [entered] at enter
    cases enter
    obtain ⟨_,_,values,last⟩ := bindRun loop
    cases last
    rw [act] at saved
    obtain ⟨final,recorded⟩ := saved.2 (BodyStmt.valueSuffixes off values) initial flag room
    exact ⟨(Safe.leave final left).1,recorded⟩

/-- The committed declaration fixes the return type for the entire
suffix, including every prefix of a predicate or action. -/
private theorem commitSuffix (w : History g model st) (selected : BodyLimits.roots st = .ok rs)
    {act} (path : BodyStmt.StmtPath rs tail act d b xs fuel Γ c)
    (saved : SavedSuffix (checkDepth-1) d act (if act then rs.state else .bool) x u b xs tail) :
    ∃ i q, At w i q ∧ SavedAddress q x u st := by
  induction path with
  | suffix _ head _ ih => exact ih (savePrefix head saved)
  | root entry body =>
    obtain ⟨_,_,root,_,_,_,_,entered,_⟩ := entry.block
    obtain ⟨_,hit,_⟩ := BodySound.requestedArity entry.requested
    obtain ⟨_,_,pos,key⟩ := callableCoverage w selected hit
    have found := (BodySound.dispatch pos).1
    rw [key] at found
    have replay := recordingStartOfStable (w := w) (resolvedInputStability w)
    obtain ⟨i,q,visit,eq,atStart⟩ := BodyEntry.committedOfSource w replay found
    rw [BodyEntry.entryUnique root atStart] at entered
    have keep := declarationPreservation selected visit
    rw [eq] at keep
    rw [← (Prod.mk.inj (Option.some.inj (keep.item.symm.trans entry.installed))).1] at body
    have same : q.sig.action = act ∧ q.sig.result = (if act then rs.state else .bool) := by
      have call := keep.callable
      have req := entry.requested
      cases act with
      | true =>
        rcases req with ⟨_,init,_⟩ | ⟨_,next,_⟩
        · rw [init] at call
          rw [← Option.some.inj call]; exact ⟨rfl,rfl⟩
        · rw [next] at call
          rw [← Option.some.inj call]; exact ⟨rfl,rfl⟩
      | false =>
        obtain ⟨⟨_,test,_,rfl⟩,_⟩ := req
        have sig := test.property
        unfold BodyLimits.BooleanAt at sig
        rw [sig] at call
        rw [← Option.some.inj call]; exact ⟨rfl,rfl⟩
    have result : q.sig.action = false → q.sig.result = .bool := by
      rw [same.1,same.2]; intro h; rw [h]; rfl
    obtain ⟨cost,localRun⟩ := saveBlock (x := x) (u := u) result (BodyStmt.plainAt visit)
      body entered (by rw [same.1,same.2]; exact saved)
    exact ⟨i,q,visit,savedAddress selected visit cost localRun⟩

/-- The guard is checked as a Boolean in the action selected by
the actual statement path, including after a binding prefix. -/
theorem committedGuard {e} (w : History g model st) (selected : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs tail true (d+1) b (.require e sp :: xs) fuel Γ c)
    (p : Nested d b e (some .bool) x u) :
    ∃ i q, At w i q ∧ SavedAddress q x u st :=
  commitSuffix w selected path (saveGuard p)

theorem committedReturn {a e} (w : History g model st) (selected : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs e true (d+1) b [] fuel Γ c)
    (ordinary : Ordinary e) (miss : (Check.actionCallAt d e).run b = .ok (none,a))
    (p : Nested d a e (some rs.state) x u) :
    ∃ i q, At w i q ∧ SavedAddress q x u st :=
  commitSuffix w selected path (saveReturn ordinary miss p)

theorem committedPredicate (w : History g model st) (selected : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs tail false d b [] fuel Γ c)
    (p : Nested d b tail (some .bool) x u) :
    ∃ i q, At w i q ∧ SavedAddress q x u st :=
  commitSuffix w selected path (savePredicate p)

theorem committedLet {pat e} (w : History g model st) (selected : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs tail false d b (.let_ pat none e sp :: xs) fuel Γ c)
    (p : Nested d b e none x u) :
    ∃ i q, At w i q ∧ SavedAddress q x u st :=
  commitSuffix w selected path (saveLet p)

theorem committedMatching {pat e} (w : History g model st) (selected : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs tail true (d+1) b (.requireLet pat e sp :: xs) fuel Γ c)
    (p : Nested d b e none x u) :
    ∃ i q, At w i q ∧ SavedAddress q x u st :=
  commitSuffix w selected path (saveMatching p)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
