import Pipeline.Surface.Tr.Whole.Records.BodySlot
import Pipeline.Surface.Tr.Whole.Records.BodySlotSave

/-! F0019, #440. Follow a selected recording through the ordered statements
of one committed block, from scope entry through scope exit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence

open _root_.Surface.Check (St V)
open BodyStmt (Suffixes SlotInSuffix SlotInBlock binding actionSuffixes valueSuffixes
  stepBlockRun blockRun)

variable {s t z : St} {q : Block} {sp : Span}

variable {k : Focus} {n d : Nat} {e tail : SExpr} {ss : List SStmt} {stmt : SStmt}
  {act : Bool} {ret : Check.Ty} {u : St} {out : Option V}

def suffixSites (n : Nat) (ss : List SStmt) (tail : SExpr) : Collect := do
  ss.forM (statements n)
  BodyLimits.Occurrence.visit n (.expr tail)

theorem suffixNil : suffixSites n [] tail = BodyLimits.Occurrence.visit n (.expr tail) := by
  simp [suffixSites]

theorem suffixCons : suffixSites n (stmt :: ss) tail =
    (statements n stmt >>= fun _ => suffixSites n ss tail) := by
  unfold suffixSites
  change ((statements n stmt >>= fun _ => ss.forM (statements n)) >>=
    fun _ => BodyLimits.Occurrence.visit n (.expr tail)) = _
  rw [bind_assoc]

theorem growsSuffix : Grows sp (suffixSites n ss tail) :=
  Grows.seq (growsList fun _ => growsStmt) growsVisit

theorem costSlot (slot : SlotInSuffix e u ret tail act d s ss) :
    Cost e.sp (suffixSites n ss tail) 1 := by
  induction slot with
  | value | step =>
    rw [suffixCons, statements]
    exact Cost.seq (Cost.seq growsVisit
      (Cost.seq (growsOpt fun _ => growsVisit) (costRoot _ _))) growsSuffix
  | matching =>
    rw [suffixCons, statements]
    exact Cost.seq (Cost.seq growsVisit (costRoot _ _)) growsSuffix
  | result eq _ => rw [suffixNil,eq]; exact costRoot _ _
  | next _ _ ih => rw [suffixCons]; exact Cost.seq growsStmt ih

private theorem afterAnn {ann : BodyStmt.Ann} {want}
    (good : Good k ann) (h : State k s)
    (run : (ann.mapM (Check.tyAt d)).run s = .ok (want,t)) :
    State k t ∧ t.record = s.record := by
  refine ⟨(optMap good (fun a ha => (step d).tyAt a ha) h run).1,?_⟩
  cases ann with
  | none => cases run; rfl
  | some te =>
    rw [Option.mapM_some,← bind_pure_comp] at run
    obtain ⟨_,_,ty,ret⟩ := bindRun run
    cases ret
    exact (((Pass.step d).tyAt te).run (b := true) ty).record

theorem afterHead (ok : Good k stmt) (h : State k s)
    (run : (if act then Check.stepStmtAt d stmt else binding d stmt).run s = .ok ((),t)) :
    State k t ∧ t.record = s.record := by
  cases act with
  | true => exact ⟨((step d).stepStmtAt _ ok h run).1,
      (((Pass.step d).stepStmtAt _).run (b := true) run).record⟩
  | false =>
    cases stmt with
    | require | requireLet => contradiction
    | let_ _ _ _ sp =>
      obtain ⟨_,_,⟨_,_,_,ann,expr,_,pat⟩⟩ := BodyStmt.rhsRun (sp := sp) run
      obtain ⟨a,flag⟩ := afterAnn ok.1 h ann
      have b := ((step d).exprAt _ _ ok.2 a expr).1
      exact ⟨((step d).letPatternAt _ _ _ b pat).1,
        (((Pass.step d).letPatternAt _ _ _).run (b := true) pat).record.trans
          ((((Pass.step d).exprAt _ _).run (b := true) expr).record.trans flag)⟩

theorem afterSuffix (trace : Suffixes d ret tail z act out s ss)
    (apart : Apart k.key.span (suffixSites n ss tail)) (h : State k s) :
    State k z := by
  induction trace with
  | value run =>
    rw [suffixNil] at apart
    exact ((step d).exprAt _ _ (child.expr fun _ => apart) h run).1
  | action run =>
    rw [suffixNil] at apart
    exact ((step d).stepAt _ _ (child.expr fun _ => apart) h run).1
  | cons run _ _ ih =>
    rw [suffixCons] at apart
    obtain ⟨first,rest⟩ := apart.seq growsStmt growsSuffix
    exact ih rest (afterHead (child.stmt fun _ => first) h run).1


private theorem letRoom {p ann sp} (k : Focus) (same : k.key.span = e.sp)
    (room : Room e.sp (suffixSites n (.let_ p ann e sp :: ss) tail) 1) :
    Good k ann ∧ Room e.sp (BodyLimits.Occurrence.visit n (.expr e)) 1 ∧
    Apart e.sp (suffixSites n ss tail) := by
  rw [suffixCons, statements] at room
  have a := growsOpt (sp := e.sp) (o := ann)
    (f := fun x => BodyLimits.Occurrence.visit n (.ty x)) fun _ => growsVisit
  obtain ⟨head,rest⟩ := room.split
    (Cost.seq growsVisit (Cost.seq a (costRoot n e))) growsSuffix
  have pair := (head.split growsVisit (Cost.seq a (costRoot n e))).2
  obtain ⟨annotation,rhs⟩ := pair.split a (costRoot n e)
  have clear := annotation.none a
  rw [← same] at clear
  exact ⟨fun _ i => child.ty (fun _ => clear.opt _ i),rhs,rest.none growsSuffix⟩

theorem snapshot {mode : Mode} {want v}
    (h : State (focus mode e.sp) s) (active : s.record = true)
    (room : Room e.sp (BodyLimits.Occurrence.visit n (.expr e)) 1)
    (run : (Check.exprAt d e want).run s = .ok (v,u)) :
    Recorded (focus mode e.sp) e u :=
  ⟨atExpression h ⟨rfl,rfl⟩ rfl rfl room
    (fun r => (BodyExpr.expectedResult r).1) run, d,want,s,v,active,.inl run⟩

theorem letSnapshot {mode : Mode} {p sp want v} {ann : BodyStmt.Ann}
    (h : State (focus mode e.sp) s) (active : s.record = true)
    (room : Room e.sp (suffixSites n (.let_ p ann e sp :: ss) tail) 1)
    (read : (ann.mapM (Check.tyAt d)).run s = .ok (want,t))
    (rhs : (Check.exprAt d e want).run t = .ok (v,u)) :
    Recorded (focus mode e.sp) e u ∧ Apart e.sp (suffixSites n ss tail) := by
  obtain ⟨good,node,rest⟩ := letRoom (focus mode e.sp) rfl room
  obtain ⟨before,flag⟩ := afterAnn good h read
  exact ⟨snapshot before (flag.trans active) node rhs,rest⟩

private theorem afterWrites (ws : List BodyBindings.Write) (h : State k s) :
    State k (ws.foldl BodyBindings.push s) := by
  induction ws generalizing s with
  | nil => exact h
  | cons _ _ ih => exact ih (h.plain rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)


/-- Split the source traversal at the selected node. The slot is absent
on entry. After the check, protect its actual value for the remaining
pattern, statements and tail, even when a let shadows an earlier name. -/
theorem atSuffix {mode : Mode} (slot : SlotInSuffix e u ret tail act d s ss)
    (trace : Suffixes d ret tail z act out s ss)
    (h : State (focus mode e.sp) s) (active : s.record = true)
    (room : Room e.sp (suffixSites n ss tail) 1) :
    State (save (focus mode e.sp) u) z ∧ Recorded (focus mode e.sp) e u := by
  induction slot generalizing out with
  | next head slot ih =>
    rw [suffixCons] at room
    obtain ⟨first,rest⟩ := room.split growsStmt (costSlot slot)
    obtain ⟨prior,flag⟩ := afterHead (child.stmt (k := focus mode e.sp) (d := n) fun _ => first.none growsStmt) h head
    cases trace with
    | cons run _ more =>
      rw [head] at run
      cases run
      exact ih more prior (flag.trans active) rest
  | result eq rhs =>
    subst tail
    rw [suffixNil] at room
    cases trace with
    | value run =>
      rw [rhs] at run
      cases run
      have saved := snapshot h active room rhs
      exact ⟨saved.atNode,saved⟩
  | matching rhs =>
    rw [suffixCons,statements] at room
    obtain ⟨head,rest⟩ := room.split (Cost.seq growsVisit (costRoot _ e)) growsSuffix
    have saved := snapshot h active (head.split growsVisit (costRoot _ e)).2 rhs
    cases trace with
    | cons _ matchHead more =>
      cases matchHead with
      | matching run pat missing =>
        rw [rhs] at run
        cases run
        have after := ((step _).patternAt _ _ _ saved.atNode pat).1
        exact ⟨afterSuffix more (rest.none growsSuffix) (Safe.missing _ _ after missing).1,saved⟩
  | value ann rhs =>
    obtain ⟨saved,rest⟩ := letSnapshot h active room ann rhs
    cases trace with
    | cons _ hd more =>
      cases hd with
      | value read run _ post _ =>
        rw [ann] at read
        cases read
        rw [rhs] at run
        cases run
        exact ⟨afterSuffix more rest (post.symm ▸ afterWrites _ saved.atNode),saved⟩
  | @step d _ _ _ _ _ _ _ _ _ ordinary ann check rhs =>
    obtain ⟨good,node,rest⟩ := letRoom (focus mode e.sp) rfl room
    obtain ⟨before,flag⟩ := afterAnn good h ann
    have prior := (probe (children node rfl) before check).1
    have recording := (((Pass.step d).actionCallAt _).run (b := true) check).record
    have saved := snapshot prior (recording.trans (flag.trans active)) node rhs
    cases trace with
    | cons _ hd more =>
      cases hd with
      | step read intro post =>
        rw [ann] at read
        cases read
        cases intro with
        | action test | destruct test => rw [check] at test; cases test
        | choice draw one =>
          obtain ⟨_,eq⟩ := draw
          exact False.elim (ordinary _ _ _ _ eq one)
        | value test run =>
          rw [check] at test
          cases test
          rw [rhs] at run
          cases run
          exact ⟨afterSuffix more rest (post.symm ▸ afterWrites _ saved.atNode),saved⟩


/-- A pure nominal result uses the ordinary loop exactly when the
body contains no propagating let. Actions always use the step loop. -/
def OrdinaryLoop (q : Block) : Prop :=
  ∀ id, q.sig.action = false → q.sig.result = .def_ id →
    ∀ xs y sp, q.item.body = .mk xs y sp → Check.hasTryLet xs = false

theorem ordinaryRoot (root : q.sig.action = true ∨ q.sig.result = .bool) :
    OrdinaryLoop q := by
  intro id pure nominal
  simp [pure,nominal] at root

theorem ordinarySuffixRun (plain : q.start.structLets = false) (ordinary : OrdinaryLoop q)
    {xs tail sp b} (body : q.item.body = .mk xs tail sp)
    (entered : Check.enter.run q.start = .ok ((),b))
    (run : (checkBlock q.sig q.item).run q.start = .ok ((),z)) :
    ∃ a v, Suffixes (checkDepth-1) q.sig.result tail a q.sig.action v b xs ∧
      Check.leave.run a = .ok ((),z) := by
  have off : b.structLets = false := by cases entered; exact plain
  unfold checkBlock at run
  rw [body] at run
  split at run
  · rename_i action
    rw [Check.stepBlock,show checkDepth = (checkDepth-1)+1 from rfl,stepBlockRun] at run
    obtain ⟨_,_,enter,loop,left⟩ := scopeRun run
    rw [entered] at enter
    cases enter
    refine ⟨_,none,?_,left⟩
    rw [action]
    exact actionSuffixes off loop
  · rename_i value
    obtain ⟨_,_,block,last⟩ := bindRun run
    cases last
    have loopEq : Check.fnBlock (.mk xs tail sp) q.sig.result =
        Check.block (.mk xs tail sp) (some q.sig.result) := by
      unfold Check.fnBlock
      split
      · rename_i id nominal
        have off := ordinary id (Bool.eq_false_iff.mpr value) nominal xs tail sp body
        simp only [Check.resultBlock,off,Bool.false_eq_true,↓reduceIte]
      rfl
    rw [loopEq,Check.block,show checkDepth = (checkDepth-1)+1 from rfl,blockRun] at block
    obtain ⟨_,_,enter,run,left⟩ := scopeRun block
    rw [entered] at enter
    cases enter
    obtain ⟨v,_,loop,last⟩ := bindRun run
    cases last
    refine ⟨_,some v,?_,left⟩
    rw [Bool.eq_false_iff.mpr value]
    exact valueSuffixes off loop

/-- Lift a recording inside a checked suffix to the callable boundary.
The local proof runs in the actual scope, before the final leave. -/
theorem fromOrdinarySuffix (plain : q.start.structLets = false) (ordinary : OrdinaryLoop q)
    {xs tail sp b} (body : q.item.body = .mk xs tail sp)
    (entered : Check.enter.run q.start = .ok ((),b))
    (cost : Cost e.sp (suffixSites (checkDepth-1) xs tail) 1)
    (protect : ∀ mode, let k := focus mode e.sp
      State k b → b.record = true → Room e.sp (suffixSites (checkDepth-1) xs tail) 1 →
      ∀ {a v}, Suffixes (checkDepth-1) q.sig.result tail a q.sig.action v b xs →
        State (save k u) a ∧ Recorded k e u) :
    Cost e.sp (bodySites q.item) 1 ∧ Local q e u := by
  constructor
  · rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites]
    exact cost
  intro mode k h active room z run
  rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites] at room
  have initial := (Safe.enter h entered).1
  have flag : b.record = true := by cases entered; exact active
  obtain ⟨_,_,loop,left⟩ := ordinarySuffixRun plain ordinary body entered run
  obtain ⟨final,saved⟩ := protect mode initial flag room loop
  exact ⟨(Safe.leave final left).1,saved⟩

theorem fromOrdinarySlot (plain : q.start.structLets = false) (ordinary : OrdinaryLoop q)
    (occurrence : SlotInBlock q e u) :
    Cost e.sp (bodySites q.item) 1 ∧ Local q e u := by
  obtain ⟨xs,tail,sp,b,_,_,_,body,entered,_,slot,_⟩ := occurrence
  exact fromOrdinarySuffix plain ordinary body entered (costSlot slot)
    (fun _ h active room {_ _} run => atSuffix slot run h active room)

theorem fromSlot (plain : q.start.structLets = false) (root : q.sig.action = true ∨ q.sig.result = .bool)
    (occurrence : SlotInBlock q e u) :
    Cost e.sp (bodySites q.item) 1 ∧ Local q e u :=
  fromOrdinarySlot plain (ordinaryRoot root) occurrence

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
