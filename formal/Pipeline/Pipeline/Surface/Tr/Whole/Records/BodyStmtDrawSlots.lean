import Pipeline.Surface.Tr.Whole.Records.BodyStmtDraw
import Pipeline.Surface.Tr.Whole.Records.BodyStmtReads

/-! F0019, #440. A one_of binding checks its domain directly. For
maps the scanner visits the two operands instead of the call. Keep
each operand's recording across the sibling and the call wrappers. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyLimits.Occurrence
open BodyStmt

variable {e node keys vals tail : SExpr} {b u z post : St} {w : Option Check.Ty}
  {d n : Nat} {a : V} {k : Focus}

structure Domain (e : SExpr) (b u : St) (node : SExpr) (post : St) : Prop where
  cur : post.cur = b.cur
  owner : post.within = b.within
  cost : ∀ n, Cost node.sp (BodyLimits.Occurrence.visit n (.expr e)) 1
  capture : ∀ {n mode}, State (focus mode node.sp) b → b.record = true →
    Room node.sp (BodyLimits.Occurrence.visit n (.expr e)) 1 →
    State (save (focus mode node.sp) post) u ∧ Recorded (focus mode node.sp) node post

theorem Domain.root (run : (Check.exprAt d e w).run b = .ok (a,u)) :
    Domain e b u e u where
  cur := (((Pass.step d).exprAt _ _).run (b := true) run).cur
  owner := exprOwner run
  cost n := costRoot n e
  capture := by
    intro n mode h active room
    have atNode := atExpression h ⟨rfl,rfl⟩ rfl rfl room
      (fun r => (BodyExpr.expectedResult r).1) run
    exact ⟨atNode,atNode,d,w,b,a,active,.inl run⟩

private theorem afterCall {raw : V} (trace : BodyExpr.Trace d b e w raw z a u)
    (clear : k.clear e.sp) (h : State k z) : State k u := by
  obtain ⟨r,inside,expected,_⟩ := trace.continuation
  rw [Check.exprInnerAt.eq_def] at inside
  dsimp -zeta only at inside
  obtain ⟨_,_,body,rest⟩ := bindRun inside
  rw [trace.body] at body
  cases body
  have after : State k r := by
    have advance : ∀ {f : Check.M V} {v}, f.run z = .ok (v,r) → Safe k f → State k r :=
      fun run good => (good h run).1
    refine advance rest ?_
    checker_slots
  exact (Safe.expectedV _ _ _ clear after expected).1

private theorem callCost {fn x y sp} {i j : Nat}
    (left : ∀ n, Cost node.sp (BodyLimits.Occurrence.visit n (.expr keys)) i)
    (right : ∀ n, Cost node.sp (BodyLimits.Occurrence.visit n (.expr vals)) j) :
    Cost node.sp (BodyLimits.Occurrence.visit n
      (.expr (.mk (.call fn [.mk x keys,.mk y vals]) sp))) (i+j) := by
  cases n with
  | zero => intro _ _ h; contradiction
  | succ n =>
    rw [BodyLimits.Occurrence.visit.eq_def]
    dsimp only
    have f : Grows node.sp (BodyLimits.Occurrence.visit n (.expr fn)) := growsVisit
    simpa only [Nat.zero_add,Nat.add_zero] using!
      Cost.seq (growsAdd (r := .expression) (t := sp))
        (Cost.seq f (Cost.seq (left n) (Cost.seq (right n) growsPure)))


private theorem callRoom {fn x y sp} {i j : Nat}
    (left : ∀ n, Cost node.sp (BodyLimits.Occurrence.visit n (.expr keys)) i)
    (right : ∀ n, Cost node.sp (BodyLimits.Occurrence.visit n (.expr vals)) j)
    (room : Room node.sp (BodyLimits.Occurrence.visit n
      (.expr (.mk (.call fn [.mk x keys,.mk y vals]) sp))) (i+j)) :
    sp ≠ node.sp ∧
    ∃ m, Room node.sp (BodyLimits.Occurrence.visit m (.expr keys)) i ∧
      Room node.sp (BodyLimits.Occurrence.visit m (.expr vals)) j := by
  cases n with
  | zero => obtain ⟨_,_,h,_⟩ := room; contradiction
  | succ n =>
    rw [BodyLimits.Occurrence.visit.eq_def] at room
    change Room node.sp (add .expression sp >>= fun _ =>
      BodyLimits.Occurrence.visit n (.expr fn) >>= fun _ =>
      BodyLimits.Occurrence.visit n (.expr keys) >>= fun _ =>
      BodyLimits.Occurrence.visit n (.expr vals) >>= fun _ => pure ()) (i+j) at room
    have both := Cost.seq (left n) (Cost.seq (right n) growsPure)
    obtain ⟨pin,more⟩ := room.split growsAdd (Cost.seq growsVisit both)
    have args := (more.split growsVisit both).2
    obtain ⟨l,r⟩ := args.split (left n) (Cost.seq (right n) growsPure)
    have v := (r.split (right n) growsPure).1
    simp only [Nat.zero_add,Nat.add_zero,Nat.sub_self,Nat.add_sub_cancel,
      Nat.add_sub_cancel_left,Nat.sub_zero] at pin l v
    exact ⟨(pin.none growsAdd).add,n,l,v⟩

theorem Domain.operands {i p m q raw} (shape : Maps e keys vals)
    (left : (Check.exprAt i keys none).run b = .ok (p,m))
    (right : (Check.exprAt i vals none).run m = .ok (q,z))
    (trace : BodyExpr.Trace d b e w raw z a u) :
    Domain e b u keys m ∧ Domain e b u vals z := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := shape
  have first := Domain.root left
  have last := Domain.root right
  have flag := (((Pass.step i).exprAt _ _).run (b := true) left).record
  constructor
  · refine ⟨first.cur,first.owner,fun _ => callCost first.cost (fun _ => growsVisit),?_⟩
    intro n mode h active room
    obtain ⟨clear,depth,kl,vr⟩ := callRoom first.cost (fun _ => growsVisit) room
    obtain ⟨saved,recorded⟩ := first.capture h active kl
    have after := ((step i).exprAt _ _ (by exact child.expr (d := depth) fun _ => vr.none growsVisit) saved right).1
    exact ⟨afterCall trace (fun _ => clear) after,recorded⟩
  · refine ⟨last.cur.trans first.cur,last.owner.trans first.owner,
      fun _ => callCost (fun _ => growsVisit) last.cost,?_⟩
    intro n mode h active room
    obtain ⟨clear,depth,kl,vr⟩ := callRoom (fun _ => growsVisit) last.cost room
    have before := ((step i).exprAt _ _ (by exact child.expr (d := depth) fun _ => kl.none growsVisit) h left).1
    obtain ⟨saved,recorded⟩ := last.capture before (flag.trans active) vr
    exact ⟨afterCall trace (fun _ => clear) saved,recorded⟩


variable {xs ss : List SStmt} {start : St} {ann : Ann} {x one : Ident}
  {path pat pos fn sp s : Span}

/-- A selected expression inside a statement, with the continuation
through the end of the action. -/
private structure Capture (node : SExpr) (post : St) (d : Nat) (b : St)
    (xs : List SStmt) (tail : SExpr) : Prop where
  cost : ∀ n, Cost node.sp (suffixSites n xs tail) 1
  run : ∀ {n mode ret finish}, State (focus mode node.sp) b → b.record = true →
    Room node.sp (suffixSites n xs tail) 1 →
    (steps d ret xs tail).run b = .ok ((),finish) →
    State (save (focus mode node.sp) post) finish ∧ Recorded (focus mode node.sp) node post

private theorem Capture.before (path : Before d start ss b xs)
    (cap : Capture node post d b xs tail) : Capture node post d start ss tail := by
  induction path with
  | here => exact cap
  | next prev head ih =>
    apply ih
    constructor
    · intro n
      rw [suffixCons]
      exact Cost.seq growsStmt (cap.cost n)
    · intro n mode ret finish h active room run
      rw [suffixCons] at room
      obtain ⟨prior,rest⟩ := room.split growsStmt (cap.cost n)
      obtain ⟨_,first,more⟩ := stepsCons run
      rw [head] at first
      cases first
      have ok := (step d).stepStmtAt _ (by exact child.stmt (d := n) fun _ => prior.none growsStmt) h head
      exact cap.run ok.1 ((((Pass.step d).stepStmtAt _).run (b := true) head).record.trans active)
        rest more

private theorem Domain.draw (hit : Domain e z u node post) (off : b.structLets = false)
    (name : one.text = "one_of") (read : (ann.mapM (Check.tyAt d)).run b = .ok (w,z))
    (expr : (Check.exprAt d e (w.map Check.Ty.set)).run z = .ok (a,u)) :
    Capture node post (d+1) b (.let_ (.mk (.path ⟨[x],path⟩) pat) ann
      (.mk (.call (.mk (.path ⟨[one],pos⟩) fn) [.mk none e]) sp) s :: xs) tail := by
  let f : SExpr := .mk (.path ⟨[one],pos⟩) fn
  have cost : ∀ n, Cost node.sp (BodyLimits.Occurrence.visit n
      (.expr (.mk (.call f [.mk none e]) sp))) 1 := by
    intro n
    cases n with
    | zero => intro _ _ h; contradiction
    | succ n =>
      rw [BodyLimits.Occurrence.visit.eq_def]
      exact Cost.seq growsAdd (Cost.seq growsVisit (Cost.seq (hit.cost n) growsPure))
  constructor
  · intro n
    rw [suffixCons,statements]
    exact Cost.seq (Cost.seq growsVisit (Cost.seq (growsOpt fun _ => growsVisit) (cost n))) growsSuffix
  · intro n mode ret finish h active room run
    rw [suffixCons,statements] at room
    have opt := growsOpt (sp := node.sp) (o := ann)
      (f := fun t => BodyLimits.Occurrence.visit n (.ty t)) fun _ => growsVisit
    obtain ⟨head,rest⟩ := room.split (Cost.seq growsVisit (Cost.seq opt (cost n))) growsSuffix
    obtain ⟨prior,call⟩ := (head.split growsVisit (Cost.seq opt (cost n))).2.split opt (cost n)
    have good : Good (focus mode node.sp) ann :=
      fun _ i => child.ty fun _ => (prior.none opt).opt _ i
    have before := (optMap good (fun t ht => (step d).tyAt t ht) h read).1
    obtain ⟨m,first,more⟩ := stepsCons run
    have plain := (((Pass.step (d+1)).stepStmtAt _).run (b := true) first).structLets.trans off
    obtain ⟨_,_,_,_,_,_,ann',expr',_,write⟩ := choiceRun name first
    rw [read] at ann'
    cases ann'
    rw [expr] at expr'
    cases expr'
    cases n with
    | zero => obtain ⟨_,_,bad,_⟩ := call; contradiction
    | succ n =>
      rw [BodyLimits.Occurrence.visit.eq_def] at call
      change Room node.sp (add .expression sp >>= fun _ =>
        BodyLimits.Occurrence.visit n (.expr f) >>= fun _ =>
        BodyLimits.Occurrence.visit n (.expr e) >>= fun _ => pure ()) 1 at call
      have inner := Cost.seq (hit.cost n) growsPure
      have args := (call.split growsAdd (Cost.seq growsVisit inner)).2
      have arg := ((args.split growsVisit inner).2.split (hit.cost n) growsPure).1
      obtain ⟨after,saved⟩ := hit.capture before ((annotationEffect read).record.trans active) arg
      exact ⟨afterSuffix (actionSuffixes plain more) (rest.none growsSuffix)
        (Safe.bind _ _ _ after write).1,saved⟩


private theorem Capture.localRun {q : Block} {site : Span}
    (cap : Capture node post (checkDepth-1) start ss tail)
    (action : q.sig.action = true) (body : q.item.body = .mk ss tail site)
    (entered : Check.enter.run q.start = .ok ((),start)) :
    Cost node.sp (bodySites q.item) 1 ∧ Local q node post := by
  constructor
  · rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites]
    exact cap.cost _
  intro mode k h active room finish run
  rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites] at room
  rw [checkBlock,ite_eq_left action,body,Check.stepBlock,
    show checkDepth = (checkDepth-1)+1 from rfl,stepBlockRun] at run
  obtain ⟨_,_,enter,loop,left⟩ := scopeRun run
  rw [entered] at enter
  cases enter
  have flag : start.record = true := by cases entered; exact active
  obtain ⟨final,saved⟩ := cap.run (Safe.enter h entered).1 flag room loop
  exact ⟨(Safe.leave final left).1,saved⟩

theorem Domain.survives {st : St} {rs : BodyLimits.RequestRoots st} {Γ c}
    (hit : Domain e z u node post) (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true (d+1) b (.let_ (.mk (.path ⟨[x],path⟩) pat) ann
      (.mk (.call (.mk (.path ⟨[one],pos⟩) fn) [.mk none e]) sp) s :: xs) tail n Γ c)
    (name : one.text = "one_of") (read : (ann.mapM (Check.tyAt d)).run b = .ok (w,z))
    (expr : (Check.exprAt d e (w.map Check.Ty.set)).run z = .ok (a,u)) :
    TypeWrite.Survives c post node.sp := by
  obtain ⟨_,_,hc⟩ := here.checked
  obtain ⟨history⟩ := checkedHistory hc
  obtain ⟨depth,i,q,ss,site,start,visit,action,body,entered,prev⟩ :=
    here.path.actionOccurrence history selected rfl
  rw [← depth] at prev
  have cap := Capture.before (tail := tail) prev (hit.draw (here.plain selected) name read expr)
  rw [depth] at cap
  obtain ⟨cost,localRun⟩ := cap.localRun action body entered
  have keep := committed selected visit cost localRun
  exact keep.survives here.finalState
    (hit.cur.trans ((annotationEffect read).cur.trans here.frame.unit)).symm
    (Option.some.inj ((hit.owner.trans ((annotationOwner read).trans here.frame.owner)).symm.trans
      keep.owner))

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
