import Pipeline.Surface.Tr.Whole.Records.BodyNestedValue
import Pipeline.Surface.Tr.Whole.Records.BodyExprAddress
import Pipeline.Surface.Tr.Whole.Records.BodyStmtReads

/-! F0019, #440. Lift a nested expression recording through the
initializer's annotation, probe and binding to the committed block. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence
open BodyLayout (InsideValue)

variable {st b z u a : St} {e x tail : SExpr} {p : Pattern} {ann : Ann} {s : Span}
  {d n : Nat} {act : Bool} {xs : List SStmt} {w : Option Check.Ty} {v : V}
  {rs : BodyLimits.RequestRoots st} {c : Cx} {Γ : TyEnv}

namespace RhsSlots

private structure Capture (act : Bool) (d : Nat) (b : St) (xs : List SStmt)
    (tail x : SExpr) (u : St) : Prop where
  cost : ∀ n, Cost x.sp (suffixSites n xs tail) 1
  protect : ∀ {mode n ret finish out}, let k := focus mode x.sp
    Slots.State k b → b.record = true → Room x.sp (suffixSites n xs tail) 1 →
    Suffixes d ret tail finish act out b xs →
    Slots.State (save k u) finish ∧ Recorded k x u

private theorem Capture.before {stmt}
    (head : (if act then Check.stepStmtAt d stmt else binding d stmt).run b = .ok ((),a))
    (site : Capture act d a xs tail x u) : Capture act d b (stmt :: xs) tail x u where
  cost _ := by rw [suffixCons]; exact Cost.seq growsStmt (site.cost _)
  protect := by
    intro mode n ret finish out k h active room trace
    rw [suffixCons] at room
    obtain ⟨front,rest⟩ := room.split growsStmt (site.cost n)
    obtain ⟨prior,flag⟩ := afterHead (child.stmt (k := focus mode x.sp) (d := n) fun _ => front.none growsStmt) h head
    cases trace with
    | cons run _ more =>
      rw [head] at run
      cases run
      exact site.protect prior (flag.trans active) rest more

theorem noProbe (plain : NonCall e)
    (test : (Check.actionCallAt d e).run b = .ok (none,a)) : a = b := by
  cases d with
  | zero => contradiction
  | succ d =>
    rw [Check.actionCallAt.eq_def] at test
    dsimp only at test
    unfold NonCall at plain
    split at test <;> first
      | (rename_i eq; rw [eq] at plain; contradiction)
      | (cases test; rfl)

private theorem afterBinding {k : Focus} (ws : List BodyBindings.Write) (h : Slots.State k z) :
    Slots.State k (ws.foldl BodyBindings.push z) := by
  induction ws generalizing z with
  | nil => exact h
  | cons _ _ ih => exact ih (h.plain rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem Capture.binding (plain : NonCall e)
    (start : BeforeRhs (p := p) act d b ann e w a)
    (run : (Check.exprAt d e w).run a = .ok (v,z))
    (site : InsideValue a z e x u) :
    Capture act (if act then d+1 else d) b (.let_ p ann e s :: xs) tail x u where
  cost n := by
    rw [suffixCons,statements]
    exact Cost.seq (Cost.seq growsVisit
      (Cost.seq (growsOpt fun _ => growsVisit) (site.cost n))) growsSuffix
  protect := by
    intro mode n ret finish out k h active room trace
    rw [suffixCons,statements] at room
    have opt := growsOpt (sp := x.sp) (o := ann)
      (f := fun t => BodyLimits.Occurrence.visit n (.ty t)) fun _ => growsVisit
    obtain ⟨head,rest⟩ := room.split (Cost.seq growsVisit (Cost.seq opt (site.cost n))) growsSuffix
    obtain ⟨prior,inner⟩ := (head.split growsVisit (Cost.seq opt (site.cost n))).2.split opt (site.cost n)
    have good : Good k ann := fun _ i => child.ty fun _ => (prior.none opt).opt _ i
    have read : (ann.mapM (Check.tyAt d)).run b = .ok (w,a) := by
      cases act
      · exact start
      · obtain ⟨_,_,read,test⟩ := start
        cases noProbe plain test
        exact read
    have before := (optMap good (fun t ht => (Slots.step d).tyAt t ht) h read).1
    obtain ⟨held,saved⟩ := site.protect before ((annotationEffect read).record.trans active) inner
    refine ⟨?_,saved⟩
    cases act <;> simp only [Bool.false_eq_true,↓reduceIte] at trace
    · cases trace with
      | cons _ hd more =>
        cases hd with
        | value ann' rhs pat _ _ =>
          rw [read] at ann'
          cases ann'
          rw [run] at rhs
          cases rhs
          exact afterSuffix more (rest.none growsSuffix) (((Slots.step d).letPatternAt _ _ _ held pat).1)
    · obtain ⟨_,_,ann',probe⟩ := start
      rw [read] at ann'
      cases ann'
      cases trace with
      | cons _ hd more =>
        cases hd with
        | step check intro post =>
          rw [read] at check
          cases check
          cases intro with
          | action test | destruct test => rw [probe] at test; cases test
          | choice draw _ =>
            obtain ⟨_,eq⟩ := draw
            unfold NonCall at plain
            rw [eq] at plain
            contradiction
          | value test rhs _ =>
            rw [probe] at test
            cases test
            rw [run] at rhs
            cases rhs
            exact afterSuffix more (rest.none growsSuffix) (post.symm ▸ afterBinding _ held)

/-- Type and conversion slots share the same callable, entry scope
and recording context throughout the checked statement sequence. -/
theorem selectedEntry {g model r}
    (history : BodyHistory.History g model st)
    (selected : BodyLimits.roots st = .ok rs) (entry : BodyEntry.Entry rs act r b c) :
    ∃ i q, At history i q ∧ q.item = r.fn ∧ q.sig.action = act ∧
      (q.sig.action = true ∨ q.sig.result = .bool) ∧
      Check.enter.run q.start = .ok ((),b) ∧ c.st = st ∧
      c.unit = q.start.cur ∧ c.key = q.key := by
  obtain ⟨_,_,committedEntry,_,_,_,_,enter,_⟩ := entry.block
  have sig : ∃ args, signature (st.callables.get? r.key) =
      some ⟨args,act,if act then rs.state else .bool⟩ := by
    have req := entry.requested
    cases act with
    | true =>
      rcases req with ⟨_,init,_⟩ | ⟨_,next,_⟩
      · exact ⟨[],by rw [init]; rfl⟩
      · exact ⟨[rs.state],by rw [next]; rfl⟩
    | false =>
      obtain ⟨⟨_,test,_,rfl⟩,_⟩ := req
      have hit := test.property
      unfold BodyLimits.BooleanAt at hit
      exact ⟨[rs.state],by rw [hit]; rfl⟩
  obtain ⟨_,hit⟩ := sig
  have link := BodySound.rootLookup history selected (BodySound.selectedTables selected)
    selected entry.requested hit
  obtain ⟨i,q,visit,key,replay⟩ := BodyEntry.committedOfSource history
    (recordingStartOfStable (w := history) (resolvedInputStability history)) link.hit
  rw [BodyEntry.entryUnique committedEntry replay] at enter
  obtain ⟨item,home,_,action,result,_⟩ := link.agree i q visit key
  dsimp only at action result
  have mode : q.sig.action = true ∨ q.sig.result = .bool := by
    rw [action,result]
    cases act <;> simp
  obtain ⟨state,unit,root,_⟩ := BodySound.requestedContext entry.requested
  exact ⟨i,q,visit,item,action,mode,enter,state,unit.trans home.symm,root.trans key.symm⟩

/-- Keep the committed address alongside the surviving type. The
destination may fall back independently of the type in instance mode. -/
def AddressAt (c : Cx) (x : SExpr) (u : St) : Prop :=
  ∃ q, BodyExpr.SavedAddress q x u c.st ∧ u.cur = c.unit ∧ c.key = q.key

private theorem Capture.recorded {g model}
    (history : BodyHistory.History g model st)
    (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs tail act d b xs n Γ c)
    (site : Capture act d b xs tail x u) : TypeWrite.Survives c u x.sp ∧ AddressAt c x u := by
  induction path with
  | suffix _ head move ih =>
    obtain ⟨hold,addr⟩ := ih (site.before head)
    have same := moveCaller move
    refine ⟨.ofCaller same hold,?_⟩
    change AddressAt (caller _) x u
    rw [same]
    exact addr
  | @root r _ _ _ _ _ entry body =>
    obtain ⟨_,q,visit,item,action,mode,enter,state,unit,key⟩ :=
      selectedEntry history selected entry
    rw [← item] at body
    obtain ⟨cost,localRun⟩ := fromOrdinarySuffix (u := u) (plainAt visit)
      (ordinaryRoot mode) body enter (site.cost _) (by
        intro mode k h active room a v trace
        rw [action] at trace
        exact site.protect h active room trace)
    have keep := committed selected visit cost localRun
    have saved := BodyExpr.savedAddress selected visit cost (u := u) (by
      intro mode k input active room z trace
      obtain ⟨last,recorded⟩ := localRun mode input active room z trace
      exact ⟨last,recorded.atNode,recorded.checked.active⟩)
    refine ⟨keep.survives state (unit.trans keep.unit.symm) key,q,?_,saved.unit.trans unit.symm,key⟩
    rw [state]
    exact saved

end RhsSlots

/-- The nested slot belongs to this expression check. Non-calls have
no earlier receiver probe at the same source occurrence. -/
def RhsSlots (c : Cx) (a z : St) (e : SExpr) : Prop :=
  NonCall e → ∀ {x u}, InsideValue a z e x u → TypeWrite.Survives c u x.sp

theorem StmtReached.rhsAddress
    (here : StmtReached rs act (if act then d+1 else d) b (.let_ p ann e s :: xs) tail n Γ c)
    (selected : BodyLimits.roots st = .ok rs)
    (start : BeforeRhs (p := p) act d b ann e w a)
    (run : (Check.exprAt d e w).run a = .ok (v,z))
    (plain : NonCall e) (child : InsideValue a z e x u) :
    TypeWrite.Survives c u x.sp ∧ RhsSlots.AddressAt c x u := by
  obtain ⟨_,_,hc⟩ := here.checked
  obtain ⟨history⟩ := checkedHistory hc
  exact RhsSlots.Capture.recorded history selected here.path (.binding plain start run child)

theorem StmtReached.rhsSlots
    (here : StmtReached rs act (if act then d+1 else d) b (.let_ p ann e s :: xs) tail n Γ c)
    (selected : BodyLimits.roots st = .ok rs)
    (start : BeforeRhs (p := p) act d b ann e w a)
    (run : (Check.exprAt d e w).run a = .ok (v,z)) : RhsSlots c a z e := by
  intro plain x u child
  exact (here.rhsAddress selected start run plain child).1

/-- A first operand keeps its slot when the rest of the parent
check respects slots disjoint from the remaining source sites. -/
theorem RhsSlots.insideFirst {m mid raw} {y : SExpr} {rest : Nat → Collect}
    (run : (Check.exprAt (d+2) e w).run b = .ok (v,z))
    (body : (Check.exprBodyAt d e w).run b = .ok (raw,mid))
    (walk : ∀ n, BodyLimits.Occurrence.visit (n+1) (.expr e) =
      (add .expression e.sp >>= fun _ =>
       BodyLimits.Occurrence.visit n (.expr x) >>= fun _ => rest n))
    (grows : ∀ n, Grows y.sp (rest n))
    (effect : Pass.During m mid)
    (later : ∀ {n} {k : Focus}, Apart k.key.span (rest n) → Slots.State k m → Slots.State k mid)
    (child : InsideValue b m x y u) : InsideValue b z e y u := by
  have checked : BodyLayout.ValueRun d b e w z := ⟨v,.inl run⟩
  obtain ⟨_,_,actual,post⟩ := checked.body
  rw [body] at actual
  cases actual
  refine ⟨child.later.trans (effect.trans post),?_,?_⟩
  · intro n
    cases n with
    | zero => intro _ _ h; contradiction
    | succ n =>
      rw [walk]
      exact Cost.seq growsAdd (Cost.seq (child.cost n) (grows n))
  intro mode n k h active room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    rw [walk] at room
    obtain ⟨pin,pair⟩ := room.split growsAdd (Cost.seq (child.cost n) (grows n))
    obtain ⟨operand,tail⟩ := pair.split (child.cost n) (grows n)
    obtain ⟨held,recorded⟩ := child.protect h active operand
    exact ⟨checked.finish body (later (tail.none (grows n)) held) (fun _ => (pin.none growsAdd).add),
      recorded⟩

theorem RhsSlots.onlyChild {mid raw}
    (slots : RhsSlots c b z e) (plain : NonCall e)
    (run : (Check.exprAt (d+2) e w).run b = .ok (v,z))
    (body : (Check.exprBodyAt d e w).run b = .ok (raw,mid))
    (walk : ∀ n, BodyLimits.Occurrence.visit (n+1) (.expr e) =
      (add .expression e.sp >>= fun _ => BodyLimits.Occurrence.visit n (.expr x)))
    (child : InsideValue b mid x x mid) : TypeWrite.Survives c mid x.sp :=
  slots plain (insideFirst (rest := fun _ => pure ()) run body
    (fun n => by rw [walk,bind_pure]) (fun _ => growsPure) (.refl _) (fun _ => id) child)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
