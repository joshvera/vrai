import Pipeline.Surface.Tr.Whole.Records.BodyStepLetSlot
import Pipeline.Surface.Tr.Whole.Records.BodyGenericCall

/-! F0019, #440. A failed dispatch may visit a receiver or type arguments,
but the actual value arguments are checked only on the second pass. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
open Operand

variable {d : Nat} {c : ScanCx} {b a : St} {k : Focus} {s sp : Span}
  {e x : Expr} {f : Ident} {args : List Arg} {name : Option Ident}
  {p : _root_.Surface.Path} {ts : List TypeExpr}

private theorem afterProbe {j w v z}
    (test : (Check.actionCallAt j e).run b = .ok (none,a))
    (expr : (Check.exprAt d e w).run a = .ok (v,z))
    (reg : Region c b z e true) : Saved c z e.sp := by
  have first := ((Pass.step j).actionCallAt _).progress (b := true) test
  refine reg.keep (x := e) ⟨.refl _,fun n => costRoot n e,?_⟩ (by simp)
  intro mode n k h active room
  have start := (probe (children room rfl) h test).1
  exact (InsideValue.here expr).protect start (first.record.trans active) room

theorem ProbedValue.body (input : ProbedValue c e) :
    ∃ d b a w v z j, (Check.actionCallAt j e).run b = .ok (none,a) ∧
      (Check.exprBodyAt (d+1) e w).run a = .ok (v,z) ∧
      Index.State (Index.extent a) a ∧
      ((a.inMono || a.synthetic) = true → a.within = some c.key) ∧ Region c b z e false := by
  obtain ⟨j,b,a,w,_,_,probe,expr,_,reg⟩ := input
  obtain ⟨d,run⟩ := ValueRun.full expr
  obtain ⟨_,_,body,post⟩ := run.body
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ d =>
    have prior := ((Index.step j).actionCallAt _ (Index.Extent.refl _) reg.valid probe).2.1
    have saved := afterProbe probe expr reg
    obtain ⟨within,flags⟩ := Prod.mk.inj (PathVisit.exprOwner expr)
    have owner := fun active => within.symm.trans (saved.stable.1 (flags.trans active)).1
    refine ⟨_,_,_,_,_,_,_,probe,body,prior,owner,reg.registry,reg.ready,reg.valid,reg.home,
      post.trans reg.tables,?_⟩
    intro y u site proper
    refine reg.keep ⟨site.later.trans post,site.cost,?_⟩ (by simp)
    intro mode n k start active room
    obtain ⟨held,snap⟩ := site.protect start active room
    exact ⟨run.finish body held (fun _ => proper rfl n room),snap⟩

theorem negativeReceiver
    (probe : (Check.actionCallAt d (.mk (.method x f args) s)).run b = .ok (none,a)) :
    ∃ i v u, (Check.exprAt i x none).run b = .ok (v,u) ∧ Arguments.Frame u a := by
  cases d with
  | zero => rw [Check.actionCallAt] at probe; contradiction
  | succ d =>
    rw [Check.actionCallAt.eq_def] at probe
    dsimp only [Expr.k] at probe
    obtain ⟨_,_,recv,probe⟩ := bindRun probe
    obtain ⟨dn,_,key,probe⟩ := bindRun probe
    refine ⟨d,_,_,recv,?_⟩
    have prior := Arguments.frame ((Pass.step d).defKey?At _)
      (fun {_} => (Slots.step d).defKey?At _) key
    cases dn <;> try solve | cases probe; exact prior
    dsimp only at probe
    split at probe
    case' h_1 =>
      obtain ⟨_,_,ensure,probe⟩ := bindRun probe
      replace prior := prior.trans (Arguments.frame ((Pass.step d).ensureMonoAt _)
        (fun {_} => (Slots.step d).ensureMonoAt _) ensure)
    all_goals
      obtain ⟨_,_,lookup,probe⟩ := bindRun probe
      replace prior := prior.trans (Arguments.frame (Pass.Safe.methodKey _ _ _)
        (fun {_} => Slots.Safe.methodKey _ _ _) lookup)
      obtain ⟨_,_,read,probe⟩ := bindRun probe
      cases read
      split at probe <;> try solve | cases probe; exact prior
      split at probe
      · obtain ⟨_,_,bad,_⟩ := bindRun probe
        cases bad
      obtain ⟨_,_,_,probe⟩ := bindRun probe
      obtain ⟨_,_,_,last⟩ := bindRun probe
      cases last

theorem methodPrefix (good : Good k x) (h : State k b)
    (probe : (Check.actionCallAt d (.mk (.method x f args) s)).run b = .ok (none,a)) :
    State k a := by
  obtain ⟨i,_,_,recv,frame⟩ := negativeReceiver probe
  exact frame.safe ((step i).exprAt _ _ good h recv).1

theorem genericPrefix (good : Good k ts) (h : State k b)
    (probe : (Check.actionCallAt d (.mk (.call (.mk (.genericPath p ts (some f)) sp) args) s)).run b =
      .ok (none,a)) : State k a := by
  cases d with
  | zero => rw [Check.actionCallAt] at probe; contradiction
  | succ d =>
    rw [Check.actionCallAt.eq_def] at probe
    dsimp only [Expr.k] at probe
    obtain ⟨_,_,lookup,probe⟩ := bindRun probe
    have prior := (Safe.qualify _ h lookup).1
    obtain ⟨_,_,read,probe⟩ := bindRun probe
    cases read
    split at probe <;> try solve | cases probe; exact prior
    obtain ⟨ty,_,inst,probe⟩ := bindRun probe
    replace prior := ((step d).instGenericAt _ _ _ good prior inst).1
    cases ty <;> try solve | cases probe; exact prior
    obtain ⟨_,_,ensure,probe⟩ := bindRun probe
    replace prior := ((step d).ensureMonoAt _ prior ensure).1
    obtain ⟨_,_,row,probe⟩ := bindRun probe
    replace prior := (Safe.defOf _ prior row).1
    obtain ⟨_,_,read,probe⟩ := bindRun probe
    cases read
    split at probe <;> try solve | cases probe; exact prior
    obtain ⟨_,_,_,probe⟩ := bindRun probe
    obtain ⟨_,_,_,last⟩ := bindRun probe
    cases last

local notation "walk" => BodyLimits.Occurrence.visit

theorem ProbedValue.methodArgument (input : ProbedValue c (.mk (.method x f args) s))
    (hit : Arg.mk name e ∈ args) : ValueRecording c e := by
  obtain ⟨d,_,_,_,_,_,j,probe,run,valid,_,reg⟩ := input.body
  rw [Check.exprBodyAt.eq_def] at run
  dsimp only [Expr.k] at run
  cases d with
  | zero => rw [Check.methodExprAt] at run; contradiction
  | succ d =>
    obtain ⟨_,_,recv,trace⟩ := Arguments.method run valid
    have first := ((Pass.step j).actionCallAt _).progress (b := true) probe
    have next := interval recv Index.Good.none
    refine Arguments.recorded (head := fun m => do
        walk m (.expr x)
        BodyLimits.Occurrence.add .resolution f.span)
      reg ?_ (fun _ => Grows.seq growsVisit growsAdd) (first.trans next.progress) ?_ trace hit
    · intro m
      rw [BodyLimits.Occurrence.visit]
      dsimp only
      rw [bind_assoc,← Arguments.walks]
      rfl
    intro k m away h
    have free := (away.split growsVisit growsAdd).1.expr
    exact next.safe free (methodPrefix free h probe)

theorem ProbedValue.genericArgument
    (input : ProbedValue c (.mk (.call (.mk (.genericPath p ts (some f)) sp) args) s))
    (hit : Arg.mk name e ∈ args) : ValueRecording c e := by
  obtain ⟨d,_,_,_,_,_,j,probe,run,valid,_,reg⟩ := input.body
  rw [Check.exprBodyAt.eq_def] at run
  dsimp only [Expr.k] at run
  cases d with
  | zero => rw [Check.callExprAt] at run; contradiction
  | succ d =>
    obtain ⟨_,pre,protect,trace⟩ := Arguments.generic run valid
    have first := ((Pass.step j).actionCallAt _).progress (b := true) probe
    refine Arguments.recorded (head := fun m => walk m (.expr (.mk (.genericPath p ts (some f)) sp)))
      reg ?_ (fun _ => growsVisit) (first.trans pre) ?_ trace hit
    · intro m
      rw [BodyLimits.Occurrence.visit]
      dsimp only
      rw [← Arguments.walks]
      rfl
    intro k m away h
    have free : Good k ts := away.expr.ofExpr.2
    exact protect free (genericPrefix free h probe)

/-- The root slot is distinct from both probe prefixes, even if a
receiver has already been checked at its own span. -/
theorem ProbedValue.rootSlot (input : ProbedValue c e) : RootRecording c e := by
  obtain ⟨j,b,a,w,_,z,test,expr,good,reg⟩ := input
  obtain ⟨_,run⟩ := ValueRun.full expr
  have first := ((Pass.step j).actionCallAt _).progress (b := true) test
  obtain ⟨le,prior,_⟩ := (Index.step j).actionCallAt _ (Index.Extent.refl _) reg.valid test
  exact ⟨reg.registry,_,a,w,z,run,prior,Index.Bound.more le good,
    first.cur.trans reg.home,reg.tables,afterProbe test expr reg⟩

theorem ProbedValue.root (input : ProbedValue c e) :
    ∃ d a w z, ValueRun d a e w z ∧ a.cur = c.unit ∧ Pass.During z c.st ∧ Saved c z e.sp := by
  obtain ⟨_,_,_,_,run,_,_,home,tables,saved⟩ := input.rootSlot.visit
  exact ⟨_,_,_,_,run,home,tables,saved⟩

theorem ProbedValue.follow {pos recv child i j leaf err}
    (input : ProbedValue c x) (twice : Revisit x)
    (form : BodyLimits.Failure.CallForm x pos recv args)
    (actual : Requirements.Actual c args child) (path : ChildPath i child j leaf)
    (gap : Frontier err j leaf) :
    ∃ y fuel, ValueRecording c y ∧ ChildPath i (.job c fuel (.value y)) j leaf := by
  obtain ⟨_,_,_,hit,tail⟩ := actual.value path gap
  cases twice <;> cases form
  · exact ⟨_,_,input.methodArgument hit,tail⟩
  exact ⟨_,_,input.genericArgument hit,tail⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
