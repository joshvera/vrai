import Pipeline.Surface.Tr.Whole.Records.BodyActionBlock
import Pipeline.Surface.Tr.Whole.Records.BodyStmtAction

/-! F0019, #440. An else-if is a suffix of the checker's loop.
Only the final else goes through stepBranchAt. Retain the states
between tests and blocks when selecting a scanner child. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
open BodyStmt (NonIf)
local notation "walk" => BodyLimits.Occurrence.visit

variable {c : ScanCx} {d : Nat} {r : Check.Ty} {b a m z : St} {x e : Expr}
  {t : _root_.Surface.Block} {s : Span} {v : Check.V}

inductive ActionChain (d : Nat) (r : Check.Ty) (z : St) : St → Expr → Prop where
  | last {e : Expr} {b : St} (other : NonIf e) (run : (Check.stepBranchAt d e r).run b = .ok ((),z)) :
      ActionChain d r z b e
  | branch {x e : Expr} {t : _root_.Surface.Block} {s : Span} {b m a : St} {v : Check.V}
      (test : (Check.exprAt d x (some .bool)).run b = .ok (v,m))
      (yes : (Check.stepBlockAt d t r).run m = .ok ((),a))
      (rest : ActionChain d r z a e) : ActionChain d r z b (.mk (.if_ x t (some e)) s)

theorem ActionChain.progress (chain : ActionChain d r z b e) : Pass.Progress true b z := by
  induction chain with
  | last _ run => exact ((Pass.step d).stepBranchAt _ _).progress run
  | branch test yes _ ih =>
    exact (((Pass.step d).exprAt _ _).progress test).trans
      ((((Pass.step d).stepBlockAt _ _).progress yes).trans ih)

theorem ActionChain.safe {k : Focus} (chain : ActionChain d r z b e)
    (good : Good k e) (h : State k b) : State k z := by
  induction chain with
  | last _ run => exact ((Slots.step d).stepBranchAt _ _ good h run).1
  | branch test yes _ ih =>
    obtain ⟨cond,body,tail⟩ := good.ofMk.takeExprKind_if_
    have next := ((Slots.step d).exprAt _ _ cond h test).1
    exact ih tail.unsome (((Slots.step d).stepBlockAt _ _ body next yes).1)

theorem ActionSlot.ofBranch (run : (Check.stepBranchAt d e r).run b = .ok ((),z))
    (scope : ProbeScope c b) (ret : Index.Good (Index.extent b) r)
    (reg : Conditions.Region c b z (.expr e)) : ActionSlot c e := by
  have visit : (Check.stepAt (BodyStmt.branchDepth d e) e r).run b = .ok ((),z) := by
    cases d with
    | zero => rw [Check.stepBranchAt.eq_1] at run; contradiction
    | succ d =>
      rw [Check.stepBranchAt.eq_def] at run
      dsimp only at run
      unfold BodyStmt.branchDepth
      split at run
      · rename_i block eq
        rw [eq,Check.stepAt.eq_def]
        simp only [eq]
        exact run
      · rename_i other
        split
        · rename_i eq
          exact False.elim (other _ eq)
        · exact run
  generalize BodyStmt.branchDepth d e = depth at visit
  cases depth with
  | zero => rw [Check.stepAt] at visit; contradiction
  | succ =>
    exact ⟨_,_,_,_,visit,scope,ret,reg.registry,reg.ready,reg.valid,reg.home,reg.tables,
      fun site _ => reg.keep ⟨site.later,site.cost,site.protect⟩⟩

inductive ActionFlow (c : ScanCx) : Expr → Prop where
  | last {e : Expr} (other : NonIf e) (slot : ActionSlot c e) : ActionFlow c e
  | branch {x e : Expr} {t : _root_.Surface.Block} {s : Span}
      (test : ValueRecording c x) (yes : ActionBlock c t) (rest : ActionFlow c e) :
      ActionFlow c (.mk (.if_ x t (some e)) s)

private theorem walks (n : Nat) : walk (n+1) (.expr (.mk (.if_ x t (some e)) s)) =
    (do BodyLimits.Occurrence.add .expression s
        walk n (.expr x)
        walk n (.block t)
        walk n (.expr e)) := by
  rw [BodyLimits.Occurrence.visit]
  rfl

theorem ActionChain.parts (test : (Check.exprAt d x (some .bool)).run b = .ok (v,m))
    (yes : (Check.stepBlockAt d t r).run m = .ok ((),a)) (rest : ActionChain d r z a e)
    (ret : Index.Good (Index.extent b) r)
    (reg : Conditions.Region c b z (.expr (.mk (.if_ x t (some e)) s))) :
    ValueRecording c x ∧ Conditions.Region c m a (.block t) ∧
      Conditions.Region c a z (.expr e) ∧ Index.Good (Index.extent m) r ∧
      Index.Good (Index.extent a) r := by
  have first := ((Pass.step d).exprAt _ _).progress (b := true) test
  have middle := ((Pass.step d).stepBlockAt _ _).progress (b := true) yes
  have last := rest.progress
  have dest : Index.Good (Index.extent b) (some Check.Ty.bool) :=
    Index.Good.some (Index.Nominal.scalar (by trivial))
  obtain ⟨le,valid,_⟩ := (Index.step d).exprAt _ _ dest (Index.Extent.refl _) reg.valid test
  have atBlock := Index.Bound.more le ret
  obtain ⟨next,after,_⟩ := (Index.step d).stepBlockAt _ _ atBlock (Index.Extent.refl _) valid yes
  have home := first.cur.trans reg.home
  refine ⟨Conditions.Region.value ?_ test dest,
    ⟨reg.registry,reg.ready,valid,home,last.during.trans reg.tables,?_⟩,
    ⟨reg.registry,reg.ready,after,middle.cur.trans home,reg.tables,?_⟩,
    atBlock,Index.Bound.more next atBlock⟩
  · refine ⟨reg.registry,reg.ready,reg.valid,reg.home,(middle.trans last).during.trans reg.tables,?_⟩
    intro y u site
    refine reg.keep (y := y) ⟨site.later.trans (middle.trans last).during,?_,?_⟩
    · intro n
      cases n with
      | zero => intro _ _ bad; contradiction
      | succ n =>
        rw [Conditions.Part.node,walks]
        exact Cost.seq growsAdd (Cost.seq (site.cost n) (Cost.seq growsVisit growsVisit))
    intro mode n k h active room
    cases n with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ n =>
      rw [Conditions.Part.node,walks] at room
      have both : Grows y.sp (do walk n (.block t); walk n (.expr e)) :=
        Cost.seq growsVisit growsVisit
      obtain ⟨here,later⟩ := (room.split growsAdd (Cost.seq (site.cost n) both)).2.split (site.cost n) both
      obtain ⟨body,tail⟩ := later.split growsVisit growsVisit
      obtain ⟨held,hit⟩ := site.protect h active here
      have keep := ((Slots.step d).stepBlockAt _ _
        (child.block (k := save k u) (d := n) (fun _ => body.none growsVisit)) held yes).1
      exact ⟨rest.safe (child.expr (k := save k u) (d := n) (fun _ => tail.none growsVisit)) keep,hit⟩
  · intro y u site
    refine reg.keep (y := y) ⟨site.later.trans last.during,?_,?_⟩
    · intro n
      cases n with
      | zero => intro _ _ bad; contradiction
      | succ n =>
        rw [Conditions.Part.node,walks]
        exact Cost.seq growsAdd (Cost.seq growsVisit (Cost.seq (site.cost n) growsVisit))
    intro mode n k h active room
    cases n with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ n =>
      rw [Conditions.Part.node,walks] at room
      obtain ⟨before,later⟩ := (room.split growsAdd
        (Cost.seq growsVisit (Cost.seq (site.cost n) growsVisit))).2.split growsVisit
          (Cost.seq (site.cost n) growsVisit)
      obtain ⟨here,tail⟩ := later.split (site.cost n) growsVisit
      have start := ((Slots.step d).exprAt _ _
        (child.expr (k := k) (d := n) (fun _ => before.none growsVisit)) h test).1
      obtain ⟨held,hit⟩ := site.protect start (first.record.trans active) here
      exact ⟨rest.safe (child.expr (k := save k u) (d := n) (fun _ => tail.none growsVisit)) held,hit⟩
  · intro y u site
    refine reg.keep (y := y) ⟨site.later,?_,?_⟩
    · intro n
      cases n with
      | zero => intro _ _ bad; contradiction
      | succ n =>
        rw [Conditions.Part.node,walks]
        exact Cost.seq growsAdd (Cost.seq growsVisit (Cost.seq growsVisit (site.cost n)))
    intro mode n k h active room
    cases n with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ n =>
      rw [Conditions.Part.node,walks] at room
      obtain ⟨before,later⟩ := (room.split growsAdd
        (Cost.seq growsVisit (Cost.seq growsVisit (site.cost n)))).2.split growsVisit
          (Cost.seq growsVisit (site.cost n))
      obtain ⟨body,here⟩ := later.split growsVisit (site.cost n)
      have start := ((Slots.step d).exprAt _ _
        (child.expr (k := k) (d := n) (fun _ => before.none growsVisit)) h test).1
      have keep := ((Slots.step d).stepBlockAt _ _
        (child.block (k := k) (d := n) (fun _ => body.none growsVisit)) start yes).1
      exact site.protect keep ((first.trans middle).record.trans active) here

theorem ActionChain.flow (chain : ActionChain d r z b e)
    (scope : ProbeScope c b) (ret : Index.Good (Index.extent b) r)
    (reg : Conditions.Region c b z (.expr e)) : ActionFlow c e := by
  induction chain with
  | last other run => exact .last other (.ofBranch run scope ret reg)
  | branch test yes rest ih =>
    obtain ⟨cond,block,tail,atBlock,after⟩ := ActionChain.parts test yes rest ret reg
    have start := scope.move (((Pass.step d).exprAt _ _).progress test).toEffect
      (PathVisit.exprOwner test)
    have finish := start.move (((Pass.step d).stepBlockAt _ _).progress yes).toEffect
      (PathVisit.inactiveOwner fun {_} off h =>
        ((Slots.step d).stepBlockAt _ _ (.inl (fun on => (off on).elim)) h yes).1)
    exact .branch cond ⟨_,_,_,_,yes,start,atBlock,block⟩ (ih finish after tail)

theorem ActionSlot.flow (slot : ActionSlot c e) : ActionFlow c e := by
  by_cases other : NonIf e
  · exact .last other slot
  obtain ⟨kind,sp⟩ := e
  cases kind <;> try exact False.elim (other trivial)
  obtain ⟨d,b,r,z,run,scope,ret,reg⟩ := slot
  have chain := BodyStmt.stepIfInduction (P := ActionChain d r z) run
    (fun _ _ => .last) (fun _ _ _ _ _ _ _ _ => .branch)
  exact chain.flow scope ret ⟨reg.registry,reg.ready,reg.valid,reg.home,reg.tables,
    fun site => reg.keep ⟨site.later,site.cost,site.protect⟩ (by simp)⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
