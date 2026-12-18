import Pipeline.Surface.Tr.Whole.Records.BodyActionPredicate

/-! F0019, #440. Recover receiver and argument visits of successful
action probes. The outer call does not write a value type. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots Operand Arguments
open BodyLimits (ScanCx)
local notation "walk" => BodyLimits.Occurrence.visit

namespace ActionPredicate
variable {c : ScanCx} {d : Nat} {s sp : Span} {args : List Arg}
  {b a u z : St} {p : _root_.Surface.Path} {e : Expr} {id : Option Ident}

private theorem checkedArgs {vs ps label loc r}
    (valid : Index.State (Index.extent b) b)
    (types : Index.Good (Index.extent b) ps)
    (run : (Check.callArgsAt d args ps label s).run b = .ok (vs,u))
    (note : (Check.noteRes loc r).run u = .ok ((),z)) : Trace args b z :=
  ⟨_,_,.refl _,valid,order run valid types,
    frame (Pass.Safe.noteRes _ _) (fun {k} => Slots.Safe.noteRes (k := k) _ _ trivial) note⟩

theorem direct {call}
    (run : (Check.actionCallAt d (.mk (.call (.mk (.path p) sp) args) s)).run b = .ok (some call,z))
    (initial : Index.State (Index.extent b) b)
    (hit : Arg.mk id e ∈ args) :
    Conditions.Entered b z (.expr (.mk (.call (.mk (.path p) sp) args) s)) e := by
  cases d with
  | zero => rw [Check.actionCallAt] at run; contradiction
  | succ d =>
    rw [Check.actionCallAt.eq_def] at run
    dsimp only [Expr.k,Expr.sp] at run
    obtain ⟨_,_,lookup,rest⟩ := bindRun run
    obtain ⟨_,_,read,rest⟩ := bindRun rest
    cases read
    split at rest <;> try solve | cases rest
    obtain ⟨_,_,inputs,post⟩ := bindRun rest
    obtain ⟨_,_,note,ret⟩ := bindRun post
    cases ret
    have pre := frame (Pass.Safe.qualify _) (fun {_} => Slots.Safe.qualify _) lookup
    have valid := ((Index.Safe.qualify p) (Index.Extent.refl _) initial lookup).2.1
    refine Arguments.entered (head := fun m => walk m (.expr (.mk (.path p) sp)))
      ?_ (fun _ => growsVisit) pre.progress (fun _ => pre.safe)
      (checkedArgs valid (by checker_index) inputs note) hit
    intro m
    rw [BodyLimits.Occurrence.visit]
    dsimp only
    rw [← walks]
    rfl


private theorem back (pre : Frame b a) (steps : Trace args a z) :
    Trace args b z := by
  obtain ⟨_,_,start,rest⟩ := steps
  exact ⟨_,_,pre.trans start,rest⟩

theorem specialized {ts mem call}
    (run : (Check.actionCallAt d (.mk (.call (.mk (.genericPath p ts (some mem)) sp) args) s)).run b = .ok (some call,z))
    (initial : Index.State (Index.extent b) b)
    (hit : Arg.mk id e ∈ args) :
    Conditions.Entered b z (.expr (.mk (.call (.mk (.genericPath p ts (some mem)) sp) args) s)) e := by
  cases d with
  | zero => rw [Check.actionCallAt] at run; contradiction
  | succ d =>
    rw [Check.actionCallAt.eq_def] at run
    dsimp only [Expr.k,Expr.sp] at run
    obtain ⟨_,_,lookup,rest⟩ := bindRun run
    obtain ⟨_,_,read,rest⟩ := bindRun rest
    cases read
    split at rest <;> try solve | cases rest
    obtain ⟨_,_,inst,rest⟩ := bindRun rest
    have pre := frame (Pass.Safe.qualify _) (fun {_} => Slots.Safe.qualify _) lookup
    have valid := ((Index.Safe.qualify p) (Index.Extent.refl _) initial lookup).2.1
    obtain ⟨_,ready,good⟩ := (Index.step d).instGenericAt _ _ _ (Index.Extent.refl _) valid inst
    split at rest <;> try solve | cases rest
    obtain ⟨_,_,ensure,rest⟩ := bindRun rest
    obtain ⟨_,_,row,rest⟩ := bindRun rest
    obtain ⟨_,_,read,rest⟩ := bindRun rest
    cases read
    split at rest <;> try solve | cases rest
    obtain ⟨_,_,inputs,post⟩ := bindRun rest
    obtain ⟨_,_,note,ret⟩ := bindRun post
    cases ret
    have h := ((Index.step d).ensureMonoAt _ (by checker_index) (Index.Extent.refl _) ready ensure).2.1
    have next := (Index.Safe.defOf _ (Index.Extent.refl _) h row).2.1
    have setup := (frame ((Pass.step d).ensureMonoAt _)
      (fun {_} => (Slots.step d).ensureMonoAt _) ensure).trans
      (frame (Pass.Safe.defOf _) (fun {_} => Slots.Safe.defOf _) row)
    refine Arguments.entered (head := fun m => walk m (.expr (.mk (.genericPath p ts (some mem)) sp)))
      ?_ (fun _ => growsVisit)
      (pre.progress.trans (((Pass.step d).instGenericAt _ _ _).progress inst)) ?_
      (back setup (checkedArgs next (by checker_index) inputs note)) hit
    · intro m
      rw [BodyLimits.Occurrence.visit]
      dsimp only
      rw [← walks]
      rfl
    intro k m away state
    exact ((Slots.step d).instGenericAt _ _ _ away.expr.ofExpr.2 (pre.safe state) inst).1

variable {x : Expr} {f : Ident}

private theorem methodTrace {call}
    (run : (Check.actionCallAt (d+1) (.mk (.method x f args) s)).run b = .ok (some call,z))
    (valid : Index.State (Index.extent b) b) :
    ∃ a v, (Check.exprAt d x none).run b = .ok (v,a) ∧ Trace args a z := by
  rw [Check.actionCallAt.eq_def] at run
  dsimp only [Expr.k,Expr.sp] at run
  obtain ⟨_,_,recv,run⟩ := bindRun run
  obtain ⟨_,_,defn,run⟩ := bindRun run
  obtain ⟨_,ready,r⟩ := (Index.step d).exprAt _ _ Index.Good.none (Index.Extent.refl _) valid recv
  have pre := frame ((Pass.step d).defKey?At _) (fun {_} => (Slots.step d).defKey?At _) defn
  obtain ⟨le,good,_⟩ := (Index.step d).defKey?At _ (Index.Good.val r) (Index.Extent.refl _) ready defn
  have ty := Index.Bound.more le (Index.Good.val r)
  split at run <;> try solve | cases run
  split at run
  case' h_1 =>
    obtain ⟨_,_,ensure,run⟩ := bindRun run
    replace pre := pre.trans (frame ((Pass.step d).ensureMonoAt _)
      (fun {_} => (Slots.step d).ensureMonoAt _) ensure)
    replace good := ((Index.step d).ensureMonoAt _ (by checker_index) (Index.Extent.refl _) good ensure).2.1
  all_goals
    obtain ⟨_,_,lookup,run⟩ := bindRun run
    have before := pre.trans (frame (Pass.Safe.methodKey _ _ _)
      (fun {_} => Slots.Safe.methodKey _ _ _) lookup)
    have ok := (Index.Safe.methodKey _ _ _ (Index.Extent.refl _) good lookup).2.1
    obtain ⟨_,_,read,run⟩ := bindRun run
    cases read
    split at run <;> try solve | cases run
    split at run
    · obtain ⟨_,_,bad,_⟩ := bindRun run
      cases bad
    obtain ⟨_,_,inputs,run⟩ := bindRun run
    obtain ⟨_,_,note,ret⟩ := bindRun run
    cases ret
    exact ⟨_,_,recv,back before (checkedArgs ok (by checker_index) inputs note)⟩

theorem method {call}
    (run : (Check.actionCallAt d (.mk (.method x f args) s)).run b = .ok (some call,z))
    (initial : Index.State (Index.extent b) b) :
    Conditions.Entered b z (.expr (.mk (.method x f args) s)) x ∧
      ∀ {id e}, Arg.mk id e ∈ args → Conditions.Entered b z (.expr (.mk (.method x f args) s)) e := by
  cases d with
  | zero => rw [Check.actionCallAt] at run; contradiction
  | succ d =>
    obtain ⟨_,_,recv,trace⟩ := methodTrace run initial
    refine ⟨?_,fun hit => Arguments.methodInput recv trace hit⟩
    obtain ⟨_,_,start,_,order,finish⟩ := trace
    refine ⟨_,_,_,_,_,MethodVisit.receiverWindow initial
      (start.progress.trans (order.progress.trans finish.progress)).during ?_,recv,Index.Good.none⟩
    intro k clean h
    refine finish.safe (order.safe ?_ (start.safe h))
    intro y mem
    obtain ⟨⟨_,_⟩,hit,rfl⟩ := List.mem_map.mp mem
    exact clean _ hit

open BodyLimits.Failure (CallForm boundKey callScope)

theorem Probe.inputs {pos recv call}
    (run : (Check.actionCallAt d x).run b = .ok (some call,z))
    (initial : Index.State (Index.extent b) b) (form : CallForm x pos recv args) :
    (∀ {a}, recv = some a → Conditions.Entered b z (.expr x) a) ∧
      (∀ {id e}, Arg.mk id e ∈ args → Conditions.Entered b z (.expr x) e) := by
  obtain ⟨_,_,_,_,_,site,_⟩ := BodyStmt.Calls.probeWrite run
  cases site <;> cases form
  · obtain ⟨rec,all⟩ := method run initial
    exact ⟨fun eq => by cases eq; exact rec,all⟩
  · exact ⟨fun eq => by contradiction,fun hit => direct run initial hit⟩
  exact ⟨fun eq => by contradiction,fun hit => specialized run initial hit⟩

variable {k n j : Nat} {leaf child : Child} {err : BodyLimits.Problem}

/-- A dispatched action visits the receiver and actuals in caller
scope. Its block must use the declaration selected in the final table. -/
theorem followInputs {P : Expr → Prop}
    (inputs : ∀ {pos recv args}, CallForm x pos recv args →
      (∀ {a}, recv = some a → P a) ∧ (∀ {id e}, Arg.mk id e ∈ args → P e))
    (edge : DispatchChild c n x child)
    (rest : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    ((boundKey c x = none ∧ ∀ s, ¬ BodyLimits.Failure.Collision c x s) ∧
      ChildPath k (.job c n (.value x)) j leaf) ∨
    (∃ e f, P e ∧ ChildPath k (.job c f (.value e)) j leaf) ∨
    (∃ a f block, Requirements.CallTarget c.st (.job a f (.block true block)) ∧
      ChildPath k (.job a f (.block true block)) j leaf) := by
  cases edge with
  | value _ miss => exact .inl ⟨miss,rest⟩
  | inline form _ item sig step =>
    obtain ⟨recv,actual⟩ := inputs form
    cases step with
    | receiver same => exact .inr (.inl ⟨_,_,recv same,rest⟩)
    | argument hit =>
      have arg := (List.of_mem_zip (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hit))).1
      obtain ⟨_,_,_,member,tail⟩ := (Requirements.Actual.argument arg).value rest gap
      exact .inr (.inl ⟨_,_,actual member,tail⟩)
    | body =>
      refine .inr (.inr ⟨_,_,_,?_,rest⟩)
      exact ⟨rfl,_,_,_,item,sig,rfl⟩

theorem Probe.follow (ok : Probe c x) (edge : DispatchChild c n x child)
    (rest : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    ((boundKey c x = none ∧ ∀ s, ¬ BodyLimits.Failure.Collision c x s) ∧
      ChildPath k (.job c n (.value x)) j leaf) ∨
    (∃ e f, ValueRecording c e ∧ ChildPath k (.job c f (.value e)) j leaf) ∨
    (∃ a f block, Requirements.CallTarget c.st (.job a f (.block true block)) ∧
      ChildPath k (.job a f (.block true block)) j leaf) := by
  obtain ⟨_,_,_,_,run,reg⟩ := ok
  refine followInputs ?_ edge rest gap
  intro pos recv args form
  obtain ⟨base,actual⟩ := Probe.inputs run reg.valid form
  exact ⟨fun eq => (base eq).fromBody reg,fun hit => (actual hit).fromBody reg⟩

end ActionPredicate
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
