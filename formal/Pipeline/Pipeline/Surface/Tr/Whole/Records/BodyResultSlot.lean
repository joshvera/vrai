import Pipeline.Surface.Tr.Whole.Records.BodyCallPath
import Pipeline.Surface.Tr.Whole.Records.BodyLetSlot

/-! F0019, #440. Result functions with propagation use their own
checker loop. Keep its full-depth visits and the selected callable's
recording interval, including lets before and after propagation. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx Problem roots)
open StatementSlot (inputStart inputCost beforeInput)

/-- The nominal Result loop checks a different expression at a propagating let.
Keep the actual loop witness and its position for subsequent slot proofs. -/
def RecordedResult (g : Graph) (m : String) (c : ScanCx) (b : _root_.Surface.Block) : Prop :=
  ∃ w : History g m c.st, ∃ i q, At w i q ∧ q.key = c.key ∧ q.start.cur = c.unit ∧
    q.item.body = b ∧ BodyStmt.ResultTrace q

namespace ResultSlot
variable {c : ScanCx} {b a z : St} {ss : List Stmt} {stmt : Stmt} {tail : Expr}
  {ret failure : Check.Ty} {v : V}

private theorem indices {k} : Index.Safe k (Check.resultStmt failure stmt) := by
  have step := Index.step checkDepth
  unfold Check.resultStmt
  checker_index

theorem during (run : (resultLoop failure ret ss tail).run b = .ok (v,z)) :
    Pass.During b z := by
  induction ss generalizing b with
  | nil =>
    simp only [resultLoop,List.forIn_nil,pure_bind] at run
    exact ((Pass.Safe.expr _ _).progress (b := true) run).during
  | cons _ _ ih =>
    obtain ⟨_,head,next⟩ := loopCons run
    exact (resultEffect.progress (b := true) head).during.trans (ih next)

/-- Unlike an ordinary suffix the loop also carries the declared
failure type. Its final state is fixed by the committed checker run. -/
structure Checked (c : ScanCx) (ss : List Stmt) (tail : Expr) : Prop where
  registry : BodyStmt.Guard.Registry c.st
  ready : c.unit < c.st.units.size ∧ c.st.opaqueTys = []
  loop : ∃ b z failure ret v, (resultLoop failure ret ss tail).run b = .ok (v,z) ∧
    Index.State (Index.extent b) b ∧ Index.Good (Index.extent b) ret ∧ b.cur = c.unit ∧
    Pass.During z c.st ∧
    ∀ {x : Expr} {u : St}, Cost x.sp (suffixSites (checkDepth-1) ss tail) 1 →
      (∀ mode, let k := focus mode x.sp
        State k b → b.record = true → Room x.sp (suffixSites (checkDepth-1) ss tail) 1 →
          State (save k u) z ∧ Recorded k x u) → Saved c u x.sp

theorem Checked.next (ok : Checked c (stmt :: ss) tail) : Checked c ss tail := by
  obtain ⟨b,z,_,_,_,run,valid,ret,home,later,keep⟩ := ok.loop
  obtain ⟨a,head,next⟩ := loopCons run
  obtain ⟨le,prior,_⟩ := indices (Index.Extent.refl _) valid head
  have eff := resultEffect.run (b := true) head
  refine ⟨ok.registry,ok.ready,a,z,_,_,_,next,prior,Index.Bound.more le ret,
    eff.cur.trans home,later,?_⟩
  intro x u cost protect
  apply keep (x := x)
  · rw [suffixCons]
    exact Cost.seq growsStmt cost
  intro mode k h active room
  rw [suffixCons] at room
  obtain ⟨front,back⟩ := room.split growsStmt cost
  have start := (resultSafe (child.stmt (k := k) (d := checkDepth-1)
    fun _ => front.none growsStmt) h head).1
  exact protect mode start (eff.record.trans active) back

theorem Checked.returned (ok : Checked c [] tail) : ValueRecording c tail := by
  obtain ⟨b,z,_,_,_,run,valid,ret,home,later,keep⟩ := ok.loop
  simp only [resultLoop,List.forIn_nil,pure_bind] at run
  obtain ⟨_,visit⟩ := ValueRun.full (d := checkDepth) run
  refine ⟨ok.registry,ok.ready,_,_,_,_,visit,valid,Index.Good.some ret,home,later,?_⟩
  intro x u site
  simp only [suffixNil] at keep
  exact keep (x := x) (site.cost _) fun _ => site.protect

theorem Checked.head (ok : Checked c (stmt :: ss) tail) :
    Conditions.LetRecording c stmt ∨
    ∃ p x sp loc, stmt = .let_ p none (.mk (.try_ x) sp) loc := by
  obtain ⟨b,z,_,_,_,run,valid,_,home,later,keep⟩ := ok.loop
  obtain ⟨a,head,next⟩ := loopCons run
  unfold Check.resultStmt at head
  split at head <;> try contradiction
  · exact .inr ⟨_,_,_,_,rfl⟩
  obtain ⟨w,t,read,rest⟩ := bindRun head
  obtain ⟨v,last,expr,pat⟩ := bindRun rest
  obtain ⟨prior,dest⟩ := inputStart (d := checkDepth) valid read
  obtain ⟨_,visit⟩ := ValueRun.full (d := checkDepth) expr
  have post := ((Pass.step _).letPatternAt _ _ _).progress (b := true) pat
  refine .inl (.let_ (bindingKnown pat) ⟨ok.registry,ok.ready,_,_,_,_,visit,prior,dest,
    (BodyBindings.annotationPass (d := checkDepth) read).cur.trans home,
    post.during.trans ((during next).trans later),?_⟩)
  intro y u site
  simp only [suffixCons] at keep
  refine keep (x := y) (Cost.seq (inputCost site _) growsSuffix) ?_
  intro mode h active room
  obtain ⟨here,after⟩ := room.split (inputCost site _) growsSuffix
  obtain ⟨start,flag,rhs⟩ := beforeInput (d := checkDepth) site read h active here
  obtain ⟨held,snap⟩ := site.protect start flag rhs
  have final := ((step _).letPatternAt _ _ _ held pat).1
  exact ⟨afterLoop next (after.none growsSuffix) final,snap⟩

theorem Checked.atStatement {before after}
    (ok : Checked c (before ++ stmt :: after) tail) : Checked c (stmt :: after) tail := by
  induction before with
  | nil => exact ok
  | cons _ _ ih => exact ih ok.next

theorem Checked.value (ok : Checked c ss tail) : ValueRecording c tail := by
  induction ss with
  | nil => exact ok.returned
  | cons _ _ ih => exact ih ok.next

private theorem noPropagation {i j n e sp leaf err}
    (path : ChildPath i (.job c n (.value (.mk (.try_ e) sp))) j leaf)
    (gap : Frontier err j leaf) : False := by
  generalize eq : ExprKind.try_ e = kind at path
  cases path with
  | here =>
    cases gap with
    | missing _ _ why => cases why <;> contradiction
    | emptyType =>
      rename_i lit _ _ _
      cases lit with
      | values shape => cases shape <;> contradiction
      | pairs => contradiction
    | path form | compound form | nonValue form => cases form <;> contradiction
    | record => contradiction
  | down edge _ =>
    cases edge with
    | branch step | operand step | path step | compound step => cases step <;> contradiction
    | entry =>
      rename_i lit _
      cases lit with
      | values shape => cases shape <;> contradiction
      | pairs => contradiction
    | record | member => contradiction

theorem Checked.child {i n k j leaf err child sp}
    (ok : Checked c ss tail)
    (edge : ChildEdge i (.job c n (.block false (.mk ss tail sp))) k child)
    (path : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    k < i ∧ ∃ e f, ValueRecording c e ∧ ChildPath k (.job c f (.value e)) j leaf := by
  cases edge with
  | tail => exact ⟨Nat.lt_succ_self _,_,_,ok.value,path⟩
  | statement plan need _ =>
    refine ⟨Nat.lt_succ_self _,?_⟩
    rcases ok.atStatement.head with ordinary | ⟨_,_,_,_,rfl⟩
    · exact ordinary.follow plan need path gap
    cases plan with
    | rejected => exact False.elim need
    | let_ _ _ how =>
      cases how
      obtain ⟨_,tail⟩ := Conditions.assignmentPath need path gap
      exact False.elim (noPropagation tail gap)

end ResultSlot
variable {g : Graph} {m : String} {c : ScanCx} {rs : BodyLimits.RequestRoots c.st}
  {ss : List Stmt} {tail : Expr} {sp : Span}

/-- Reopen the committed block, so the protected interval has the same
end state as the later declaration and resolution tables. -/
theorem RecordedResult.interval (seen : RecordedResult g m c (.mk ss tail sp))
    (selected : roots c.st = .ok rs) : ResultSlot.Checked c ss tail := by
  obtain ⟨w,j,q,visit,key,unit,body,pure,id,nominal,_,_,_,_,_,_,_,_,_,shape,has,_⟩ := seen
  rw [body] at shape
  cases shape
  obtain ⟨row,hit,pos⟩ := Option.bind_eq_some_iff.mp visit.position
  have mem := List.mem_of_getElem? hit
  obtain ⟨ph⟩ := phases w
  have after := ((Pass.intervals ph).cut _ mem).2
  obtain ⟨_,_,block,finish⟩ := callableInterval (w.completed _ mem) pos
  have checked := block
  unfold checkBlock at block
  simp only [pure,Bool.false_eq_true,↓reduceIte] at block
  obtain ⟨_,_,run,last⟩ := bindRun block
  cases last
  rw [body,nominal,Check.fnBlock,Check.resultBlock] at run
  simp only [has,↓reduceIte] at run
  obtain ⟨_,_,parts,rest⟩ := bindRun run
  split at rest <;> try contradiction
  obtain ⟨b,a,enter,loop,leave⟩ := scopeRun rest
  have pre := (Pass.Safe.resultParts _).progress (b := true) parts
  have entry := Pass.Safe.enter.progress (b := true) enter
  have post := Pass.Safe.leave.progress (b := true) leave
  obtain ⟨start,result⟩ := Index.signatureAt visit
  rw [nominal] at result
  obtain ⟨le,prior,_⟩ := Index.Safe.resultParts _ (Index.Extent.refl _) start parts
  obtain ⟨more,valid,_⟩ := Index.Safe.enter (Index.Extent.refl _) prior enter
  refine ⟨BodyStmt.Guard.registered w selected,⟨unit ▸ Pass.unitAt visit,Pass.noOpaque w⟩,
    b,a,_,_,_,loop,valid,Index.Bound.more more (Index.Bound.more le result),
    entry.cur.trans (pre.cur.trans unit),post.during.trans (finish.trans after),?_⟩
  intro x u cost protect
  have localRun : Local q x u := by
    intro mode k h active room z same
    rw [checked] at same
    cases same
    rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites] at room
    have first := (Safe.enter ((Safe.resultParts _ h parts).1) enter).1
    obtain ⟨held,snap⟩ := protect mode first (entry.record.trans (pre.record.trans active)) room
    exact ⟨(Safe.leave held leave).1,snap⟩
  have keep := committed selected visit (by
    rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites]
    exact cost) localRun
  refine ⟨keep.typed.active,keep.survives rfl (keep.unit.trans unit).symm key.symm,?_⟩
  intro off p _
  rw [← key]
  exact keep.noShadow off p

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
