import Pipeline.Surface.Tr.Whole.Records.BodyArgumentEffects
import Pipeline.Surface.Tr.Whole.Records.BodyMethodSlots

/-! F0019, #440. Recover the argument visits in the committed checker
state, including the parameter type in force at each argument. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V M)
open BodyHistory BodyHistory.Slots
open Operand

namespace Arguments
variable {b z : St} {args : List Arg} {ps : List Check.Ty} {n : Index.Extent}
  {d : Nat} {name : String} {s : Span}

def values (args : List Arg) := args.map fun (.mk _ e) => e

theorem positional {v} (ok : (Check.positional args).run b = .ok (v,z)) : b = z := by
  unfold Check.positional at ok
  induction args with
  | nil => cases ok; rfl
  | cons a args ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨id,e⟩ := a
    cases id
    · exact ih ok
    · contradiction

private theorem mapped {vs}
    (run : ((args.zip ps).mapM fun (Arg.mk _ e,t) => Check.exprAt d e (some t)).run b = .ok (vs,z))
    (len : args.length = ps.length)
    (valid : Index.State (Index.extent b) b)
    (types : Index.Good (Index.extent b) ps) : Order b (values args) z := by
  induction args generalizing ps b vs with
  | nil => cases run; exact .nil
  | cons a args ih =>
    cases ps with
    | nil => simp at len
    | cons t ps =>
      obtain ⟨_,e⟩ := a
      simp only [List.zip_cons_cons,List.mapM_cons] at run
      obtain ⟨v,_,first,rest⟩ := bindRun run
      obtain ⟨_,_,more,done⟩ := bindRun rest
      cases done
      have pair := Index.Good.uncons types
      have dest := Index.Good.some pair.1
      obtain ⟨le,next,_⟩ := (Index.step d).exprAt _ _ dest (Index.Extent.refl _) valid first
      exact .cons first dest (ih more (Nat.succ.inj len) next (Index.Bound.more le pair.2))

theorem order {vs}
    (run : (Check.callArgsAt d args ps name s).run b = .ok (vs,z))
    (valid : Index.State (Index.extent b) b)
    (types : Index.Good (Index.extent b) ps) : Order b (values args) z := by
  cases d with
  | zero => rw [Check.callArgsAt] at run; contradiction
  | succ d =>
    rw [Check.callArgsAt.eq_def] at run
    dsimp only at run
    obtain ⟨_,_,start,rest⟩ := bindRun run
    cases positional start
    split at rest
    · contradiction
    rename_i eq
    exact mapped rest (by simpa using eq) valid types

/-- Prefix and suffix actions never visit a source expression in the
argument list. Track their effect on an arbitrary protected slot. -/
structure Frame (b z : St) : Prop where
  progress : Pass.Progress true b z
  safe : ∀ {k : Focus}, State k b → State k z

variable {α β : Type} {a : St}

theorem Frame.refl (s : St) : Frame s s := ⟨.refl _,fun h => h⟩
theorem Frame.trans (h : Frame b a) (k : Frame a z) : Frame b z :=
  ⟨h.progress.trans k.progress,fun s => k.safe (h.safe s)⟩

theorem frame [Support α] {p : M α} {v}
    (early : Pass.Safe p) (later : ∀ {k : Focus}, Slots.Safe k p)
    (run : p.run b = .ok (v,z)) : Frame b z :=
  ⟨early.progress run,fun h => (later h run).1⟩

def Trace (args : List Arg) (b z : St) :=
  ∃ a u, Frame b a ∧ Index.State (Index.extent a) a ∧ Order a (values args) u ∧ Frame u z

def Covers (n : Index.Extent) (args : List Arg) (p : M α) :=
  ∀ ⦃b : St⦄, n ≤ Index.extent b → Index.State (Index.extent b) b →
    ∀ ⦃v z⦄, p.run b = .ok (v,z) → Trace args b z

-- Argument expressions cannot occupy the dispatch name. Unlike the
-- type-only frame, the interval after the last argument can include
-- noteRes at precisely this span.
structure FrameAt (loc : Span) (b z : St) : Prop where
  progress : Pass.Progress true b z
  safe : ∀ {names} {k : FocusAt names}, k.named loc → State k b → State k z

variable {loc : Span}

theorem FrameAt.refl (s : St) : FrameAt loc s s := ⟨.refl _,fun _ h => h⟩
theorem FrameAt.trans (h : FrameAt loc b a) (t : FrameAt loc a z) : FrameAt loc b z :=
  ⟨h.progress.trans t.progress,fun away s => t.safe away (h.safe away s)⟩

theorem FrameAt.types (h : FrameAt loc b z) : Frame b z :=
  ⟨h.progress,fun s => h.safe trivial s⟩

theorem frameAt [Support α] {p : M α} {v}
    (early : Pass.Safe p) (later : ∀ {names} {k : FocusAt names}, k.named loc → Slots.Safe k p)
    (run : p.run b = .ok (v,z)) : FrameAt loc b z :=
  ⟨early.progress run,fun away h => (later away h run).1⟩

/-- After the last argument, dispatch may still record a resolution.
Retain the type trail even for a slot whose source span is shared. -/
structure FinishAt (loc : Span) (b z : St) : Prop extends FrameAt loc b z where
  trail : Index.TypeTrail b z
  valid : Index.State (Index.extent z) z

theorem FinishAt.here (valid : Index.State (Index.extent b) b) : FinishAt loc b b :=
  ⟨.refl _,.refl _,valid⟩

theorem FinishAt.trans (h : FinishAt loc b a) (t : FinishAt loc a z) : FinishAt loc b z :=
  ⟨h.toFrameAt.trans t.toFrameAt,h.trail.trans t.trail,t.valid⟩

/-- Only the state matters here. The return value may depend on the
receiver or an earlier lookup outside this interval. -/
theorem finishAt {p : M α} {v} (frame : FrameAt loc b z)
    (valid : Index.State (Index.extent b) b)
    (run : p.run b = .ok (v,z))
    (index : Index.Safe (Index.extent b) (p >>= fun _ => pure ())) : FinishAt loc b z := by
  have done : (p >>= fun _ => pure () : M Unit).run b = .ok ((),z) := by
    rw [StateT.run_bind,run,okBind]
    rfl
  obtain ⟨le,ok,_⟩ := index (Index.Extent.refl _) valid done
  exact ⟨frame,Index.Extent.trail le,ok⟩

local macro "argument_index" : tactic => `(tactic|
  (try simp only [bind_assoc,pure_bind]
   checker_index))

def TraceAt (loc : Span) (args : List Arg) (b z : St) :=
  ∃ a u, FrameAt loc b a ∧ Index.State (Index.extent a) a ∧ Order a (values args) u ∧ FinishAt loc u z

theorem TraceAt.types (h : TraceAt loc args b z) : Trace args b z := by
  obtain ⟨_,_,first,valid,order,last⟩ := h
  exact ⟨_,_,first.types,valid,order,last.types⟩

def CoversAt (loc : Span) (n : Index.Extent) (args : List Arg) (p : M α) :=
  ∀ ⦃b : St⦄, n ≤ Index.extent b → Index.State (Index.extent b) b →
    ∀ ⦃v z⦄, p.run b = .ok (v,z) → TraceAt loc args b z

/-- The three ways dispatch can check types before the first argument.
The call form rules out a constructor search at a method and a built-in
implementation search at a named call. -/
inductive Call where
  | direct
  | method (depth : Nat)
  | named (depth : Nat)
  | generic (depth : Nat)

inductive Setup : Call → St → St → Prop where
  | quiet {c} {b z : St} : z.tyAt = b.tyAt → Setup c b z
  | ensure {c : Call} {d b z id} : (c = .method d ∨ c = .generic d) →
      Index.Good (Index.extent b) (Check.Ty.def_ id) →
      (Check.ensureMonoAt d id).run b = .ok ((),z) → Setup c b z
  | fallback {d b z ty name key} : Index.Good (Index.extent b) ty →
      (Check.pureMethodAt d ty name).run b = .ok (key,z) → Setup (.method d) b z
  | ctor {d b z p w out} :
      (Check.resolveCtorAt d p w).run b = .ok (out,z) → Setup (.named d) b z
  | seq {c b a z} : Setup c b a → Pass.Progress true b a →
      Index.State (Index.extent a) a → Setup c a z → Setup c b z

variable {c : Call}

/-- Keep the exact setup interval and rule out type writes after the
ordered visits, even when the dispatch span aliases an argument. -/
def Schedule (c : Call) (loc : Span) (args : List Arg) (b z : St) :=
  ∃ a u, FrameAt loc b a ∧ Index.State (Index.extent a) a ∧ Order a (values args) u ∧
    FinishAt loc u z ∧ Setup c b a ∧ z.tyAt = u.tyAt

theorem Schedule.trace (h : Schedule c loc args b z) : TraceAt loc args b z := by
  obtain ⟨_,_,pre,valid,ord,post,_⟩ := h
  exact ⟨_,_,pre,valid,ord,post⟩

def Schedules (c : Call) (loc : Span) (n : Index.Extent) (args : List Arg) (p : M α) :=
  ∀ ⦃b : St⦄, n ≤ Index.extent b → Index.State (Index.extent b) b →
    ∀ ⦃v z⦄, p.run b = .ok (v,z) → Schedule c loc args b z

open BodyExpr.Lexical (Keeps)
abbrev Quiet (p : M α) := ∀ r, Keeps (fun s => Early.entries s = Early.entries r) p

private theorem quietRun {p : M α} {v} (run : p.run b = .ok (v,z)) (keep : Quiet p) :
    z.tyAt = b.tyAt := keep b rfl run

namespace Covers
variable {p : M α} {f : α → M β}

theorem before [Support α] [Index.Bound α] (index : Index.Safe n p)
    (early : Pass.Safe p) (later : ∀ {names} {k : FocusAt names}, k.named loc → Slots.Safe k p)
    (setup : ∀ ⦃b : St⦄, n ≤ Index.extent b →
      ∀ ⦃x z⦄, p.run b = .ok (x,z) → Setup c b z)
    (next : ∀ x m, n ≤ m → Index.Good m x → Schedules c loc m args (f x)) :
    Schedules c loc n args (p >>= f) := by
  intro b le valid v z run
  obtain ⟨x,_,pre,rest⟩ := bindRun run
  obtain ⟨big,ok,h⟩ := index le valid pre
  obtain ⟨_,_,start,ready,ord,tail,more,same⟩ := next x _ big h (Index.Extent.refl _) ok rest
  have step := frameAt early (@later) pre
  exact ⟨_,_,step.trans start,ready,ord,tail,.seq (setup le pre) step.progress ok more,same⟩

theorem read {f : St → M α}
    (next : ∀ b, n ≤ Index.extent b → Index.State (Index.extent b) b →
      Schedules c loc (Index.extent b) args (f b)) :
    Schedules c loc n args (get >>= f) :=
  fun {b} le valid => next b le valid (Index.Extent.refl _) valid

theorem after [Support β] (hit : Schedules c loc n args p)
    (quiet : ∀ x, Quiet (f x))
    (early : ∀ x, Pass.Safe (f x))
    (later : ∀ {names} {k : FocusAt names}, k.named loc → ∀ x, Slots.Safe k (f x))
    (index : ∀ x m, Index.Safe m (f x >>= fun _ => pure ())) :
    Schedules c loc n args (p >>= f) := by
  intro b le valid v z run
  obtain ⟨x,_,start,post⟩ := bindRun run
  obtain ⟨_,_,first,ready,ord,tail,init,same⟩ := hit le valid start
  exact ⟨_,_,first,ready,ord,tail.trans
    (finishAt (frameAt (early x) (fun away => later away x) post) tail.valid post (index x _)),init,
    (quiet x _ rfl post).trans same⟩

theorem checked (types : Index.Good n ps) :
    Schedules c loc n args (Check.callArgsAt d args ps name s) := by
  intro b le valid vs z run
  have ord := order run valid (Index.Bound.more le types)
  exact ⟨_,_,.refl _,valid,ord,.here (ord.indices valid),.quiet rfl,rfl⟩

theorem failure {msg} : Schedules c loc n args (Check.err (α := α) s msg) := by
  intro b le valid v z run; contradiction

theorem selfCall {v : V} {m : Ident} {key : String} {out}
    (run : (Check.selfCallAt d v m key args s).run b = .ok (some out,z))
    (valid : Index.State (Index.extent b) b) : Schedule c m.span args b z := by
  cases d with
  | zero => rw [Check.selfCallAt] at run; contradiction
  | succ d =>
    rw [Check.selfCallAt.eq_def] at run
    obtain ⟨_,_,start,rest⟩ := bindRun run
    cases start
    split at rest
    case h_2 => cases rest
    rename_i ps ret hit
    split at rest
    · cases rest
    obtain ⟨_,_,argsRun,post⟩ := bindRun rest
    have types : Index.Good (Index.extent b) ps.tail := by checker_index
    have ord := order argsRun valid types
    refine ⟨_,_,.refl _,valid,ord,
      finishAt (frameAt ?_ ?_ post) (ord.indices valid) post ?_,.quiet rfl,?_⟩
    · checker_effect
    · intro names k clear
      checker_slots
    · argument_index
    exact quietRun post (by intro _; early_type_effect)

theorem viaSelf {v : V} {m : Ident} {key : String} {f : Option V → M V}
    (none : ∀ (b z : St) (a : V), (f .none).run b ≠ .ok (a,z))
    (quiet : ∀ x, Quiet (f (.some x)))
    (some : ∀ x, Pass.Safe (f (.some x)))
    (safe : ∀ {names} {k : FocusAt names}, k.named m.span → ∀ x, Slots.Safe k (f (.some x)))
    (index : ∀ x m, Index.Safe m (f (.some x) >>= fun _ => pure ())) :
    Schedules c m.span n args (Check.selfCallAt d v m key args s >>= f) := by
  intro b le valid a z run
  obtain ⟨x,_,first,last⟩ := bindRun run
  cases x with
  | none => exact False.elim (none _ _ _ last)
  | some x =>
    obtain ⟨_,_,pre,start,ord,tail,init,same⟩ := selfCall (c := c) first valid
    exact ⟨_,_,pre,start,ord,tail.trans
      (finishAt (frameAt (some x) (fun away => safe away x) last) tail.valid last (index x _)),init,
      (quiet x _ rfl last).trans same⟩

theorem single {e : Expr} {id : Option Ident} {w}
    (types : Index.Good n w) :
    Schedules c loc n [.mk id e] (Check.exprAt d e w) := by
  intro b le valid a z run
  have ord : Order b [e] z := .cons run (Index.Bound.more le types) .nil
  exact ⟨_,_,.refl _,valid,ord,.here (ord.indices valid),.quiet rfl,rfl⟩

theorem stopped {msg} : Schedules c loc n args (Check.err s msg >>= f) := by
  intro b le valid v z run
  obtain ⟨_,_,bad,_⟩ := bindRun run
  contradiction

theorem positions {f : Unit → M α} (next : Schedules c loc n args (f ())) :
    Schedules c loc n args (Check.positional args >>= f) := by
  intro b le valid v z run
  obtain ⟨⟨⟩,_,start,rest⟩ := bindRun run
  cases positional start
  exact next le valid rest

theorem branch {q : Prop} [Decidable q] {p' : M α}
    (yes : Schedules c loc n args p) (no : Schedules c loc n args p') :
    Schedules c loc n args (if q then p else p') := by split <;> assumption

/-- The maps intrinsic checks its two set arguments directly, in order. -/
theorem pair {x y : Expr} {i j} {f : V → V → M V}
    (quiet : ∀ a b, Quiet (f a b))
    (early : ∀ a b, Pass.Safe (f a b))
    (later : ∀ {names} {k : FocusAt names}, k.named loc → ∀ a b, Slots.Safe k (f a b))
    (index : ∀ a b m, Index.Safe m (f a b >>= fun _ => pure ())) :
    Schedules c loc n [.mk i x,.mk j y] (do
      let a ← Check.exprAt d x none
      let b ← Check.exprAt d y none
      f a b) := by
  intro b _ valid v z run
  obtain ⟨a,_,first,rest⟩ := bindRun run
  obtain ⟨u,_,second,last⟩ := bindRun rest
  have ord := Order.cons first Index.Good.none (.cons second Index.Good.none .nil)
  exact ⟨_,_,.refl _,valid,ord,
    finishAt (frameAt (early a u) (fun away => later away a u) last)
      (ord.indices valid) last (index a u _),.quiet rfl,quiet a u _ rfl last⟩

end Covers

private theorem start {x : Expr} {g : V → M V} {v}
    (run : (Check.exprAt d x none >>= g).run b = .ok (v,z))
    (valid : Index.State (Index.extent b) b)
    (rest : ∀ r n, Index.Good n r → Schedules c loc n args (g r)) :
    ∃ a w, (Check.exprAt d x none).run b = .ok (w,a) ∧ Schedule c loc args a z := by
  obtain ⟨w,_,recv,post⟩ := bindRun run
  obtain ⟨_,ok,good⟩ := (Index.step d).exprAt _ _ Index.Good.none (Index.Extent.refl _) valid recv
  exact ⟨_,_,recv,rest w _ good (Index.Extent.refl _) ok post⟩

-- Choose a rule from the outer checker operation. In particular,
-- branch on the current test without simplifying both continuations.
-- The static reachable case checks its singleton with exprAt directly.
open Lean Meta Elab Tactic in
local elab "argument_step" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta.consumeMData
  unless t.isAppOf ``Schedules do throwError "expected Schedules, got {t.getAppFn.constName?}"
  let e := t.appArg!.consumeMData.headBeta.consumeMData
  if (← matchMatcherApp? e).isSome then
    return ← replaceMainGoal (← Split.splitMatch g e)
  if e.isAppOf ``ite then return ← replaceMainGoal (← g.applyConst ``Covers.branch)
  if e.isAppOf ``Check.err then return ← evalTactic (← `(tactic| exact Covers.failure))
  unless e.isAppOf ``Bind.bind do throwError "unsupported {e.getAppFn}"
  let x := e.appFn!.appArg!.headBeta
  match x.getAppFn.constName?.getD .anonymous with
  | ``Check.err => evalTactic (← `(tactic| exact Covers.stopped))
  | ``MonadState.get => evalTactic (← `(tactic| (apply Covers.read; intro st upper typed)))
  | ``Check.positional => evalTactic (← `(tactic| apply Covers.positions))
  | ``Check.callArgsAt => evalTactic (← `(tactic|
      (refine Covers.after (Covers.checked ?_) ?_ ?_ ?_ ?_
       · checker_index
       · intro _ _; early_type_effect
       · intro _; checker_effect
       · intro _ _ away _; checker_slots
       · intro _ _; argument_index)))
  | ``Check.exprAt => evalTactic (← `(tactic|
      (subst_vars
       first
       | refine Covers.after (Covers.single ?_) ?_ ?_ ?_ ?_
         · checker_index
         · intro _ _; early_type_effect
         · intro _; checker_effect
         · intro _ _ away _; checker_slots
         · intro _ _; first | argument_index | (split <;> argument_index)
       | refine Covers.pair ?_ ?_ ?_ ?_
         · intro _ _ _
           split
           · early_type_effect
           · intro _ _ _ _ run
             obtain ⟨_,_,bad,_⟩ := bindRun run
             contradiction
         · intro _ _; split <;> checker_effect
         · intro _ _ away _ _
           split
           · checker_slots
           · intro _ _ _ _ run
             obtain ⟨_,_,bad,_⟩ := bindRun run
             contradiction
         · intro _ _ _
           split
           · argument_index
           · rw [bind_assoc]
             intro _ _ _ _ _ run
             obtain ⟨_,_,bad,_⟩ := bindRun run
             contradiction)))
  | ``Check.selfCallAt => evalTactic (← `(tactic|
      (refine Covers.viaSelf ?_ ?_ ?_ ?_ ?_
       · intro _ _ _ h
         obtain ⟨_,_,_,bad⟩ := bindRun h
         first | contradiction | (obtain ⟨_,_,bad,_⟩ := bindRun bad; contradiction)
       · intro _ _; try dsimp only
         early_type_effect
       · intro _; try dsimp only
         checker_effect
       · intro _ _ away _; try dsimp only
         checker_slots
       · intro _ _; try dsimp only
         argument_index)))
  | _ => evalTactic (← `(tactic|
      (refine Covers.before ?_ ?_ ?_ ?_ ?_
       · checker_index
       · checker_effect
       · intro _ _ away; checker_slots
       · intro _ le _ _ run
         first
         | apply Setup.quiet; exact quietRun run (by intro _; early_type_effect)
         | refine Setup.ensure (by first | exact .inl rfl | exact .inr rfl) (by checker_index) run
         | refine Setup.fallback (by checker_index) run
         | exact Setup.ctor run
       intro val u inc good)))

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4096 in
theorem methodSchedule {x : Expr} {f : Ident} {v}
    (run : (Check.methodExprAt (d+1) x f args s).run b = .ok (v,z))
    (valid : Index.State (Index.extent b) b) :
    ∃ a w, (Check.exprAt d x none).run b = .ok (w,a) ∧ Schedule (.method d) f.span args a z := by
  rw [Check.methodExprAt.eq_def] at run
  dsimp only at run
  refine start run valid ?_
  clear run valid
  intro r n good
  have _ih := Index.step d
  refine Covers.before ((Index.step d).defKey?At _ (Index.Good.val good))
    ((Pass.step d).defKey?At _) (fun _ => (Slots.step d).defKey?At _)
    (fun {_} _ {_ _} run => .quiet (Early.Safe.defKey?At (r := _) _ _ rfl run)) ?_
  intro defKey m le _
  have _eff := Pass.step d
  have _slots := Slots.step d
  repeat' argument_step
  done

theorem methodAt {x : Expr} {f : Ident} {v}
    (run : (Check.methodExprAt (d+1) x f args s).run b = .ok (v,z))
    (valid : Index.State (Index.extent b) b) :
    ∃ a w, (Check.exprAt d x none).run b = .ok (w,a) ∧ TraceAt f.span args a z := by
  obtain ⟨_,_,first,schedule⟩ := methodSchedule run valid
  exact ⟨_,_,first,schedule.trace⟩

theorem method {x : Expr} {f : Ident} {v}
    (run : (Check.methodExprAt (d+1) x f args s).run b = .ok (v,z))
    (valid : Index.State (Index.extent b) b) :
    ∃ a w, (Check.exprAt d x none).run b = .ok (w,a) ∧ Trace args a z := by
  obtain ⟨_,_,first,trace⟩ := methodAt run valid
  exact ⟨_,_,first,trace.types⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem namedSchedule {p : _root_.Surface.Path} {sp w}
    (enabled : Check.pathText p ≠ "enabled") (steps : Check.pathText p ≠ "steps_to")
    (expect : Index.Good n w) :
    Schedules (.named d) p.span n args (Check.callExprAt (d+1) (.mk (.path p) sp) args w s) := by
  rw [Check.callExprAt.eq_def]
  dsimp only [_root_.Surface.Expr.k]
  have _ih := Index.step d
  have _eff := Pass.step d
  have _slots := Slots.step d
  repeat' first | argument_step | contradiction
  done

theorem namedAt {p : _root_.Surface.Path} {sp w}
    (enabled : Check.pathText p ≠ "enabled") (steps : Check.pathText p ≠ "steps_to")
    (expect : Index.Good n w) :
    CoversAt p.span n args (Check.callExprAt (d+1) (.mk (.path p) sp) args w s) := by
  intro b le valid v z run
  exact (namedSchedule enabled steps expect le valid run).trace

theorem named {p : _root_.Surface.Path} {sp w}
    (enabled : Check.pathText p ≠ "enabled") (steps : Check.pathText p ≠ "steps_to")
    (expect : Index.Good n w) :
    Covers n args (Check.callExprAt (d+1) (.mk (.path p) sp) args w s) := by
  intro b le valid v z run
  exact (namedAt enabled steps expect le valid run).types

/-- Instantiation visits the callee's type arguments before the value
arguments. Preserve a slot when it lies outside those type arguments. -/
def Prepared (ts : List TypeExpr) (args : List Arg) (b z : St) : Prop :=
  ∃ a, Pass.Progress true b a ∧ (∀ {k : Focus}, Good k ts → State k b → State k a) ∧ Trace args a z

def PreparedAt (loc : Span) (ts : List TypeExpr) (args : List Arg) (b z : St) : Prop :=
  ∃ a, Pass.Progress true b a ∧
    (∀ {names} {k : FocusAt names}, Good k ts → State k b → State k a) ∧ TraceAt loc args a z

/-- Both the value checker and an action probe qualify the generic
head and instantiate its type arguments before method registration.
Keep the exact interval, even when the instance was already cached. -/
def Instantiated (d : Nat) (p : _root_.Surface.Path) (ts : List TypeExpr)
    (sp : Span) (b a : St) : Prop :=
  ∃ key h ty, (Check.qualify p).run b = .ok (key,h) ∧
    (Check.instGenericAt d key ts sp).run h = .ok (ty,a)

variable {p : _root_.Surface.Path} {ts : List TypeExpr} {sp : Span}

theorem Instantiated.frame (inst : Instantiated d p ts sp b a)
    (valid : Index.State (Index.extent b) b) :
    Pass.Progress true b a ∧ Index.State (Index.extent a) a ∧
      ∀ {names} {k : FocusAt names}, Good k ts → State k b → State k a := by
  obtain ⟨_,_,_,lookup,run⟩ := inst
  have ready := ((Index.Safe.qualify p) (Index.Extent.refl _) valid lookup).2.1
  have pre := (Pass.Safe.qualify p).progress (b := true) lookup
  refine ⟨pre.trans (((Pass.step d).instGenericAt _ _ _).progress run),
    ((Index.step d).instGenericAt _ _ _ (Index.Extent.refl _) ready run).2.1,?_⟩
  intro names k clean state
  exact ((Slots.step d).instGenericAt _ _ _ clean (Slots.Safe.qualify p state lookup).1 run).1

def GenericSchedule (d : Nat) (p : _root_.Surface.Path) (ts : List TypeExpr)
    (sp : Span) (args : List Arg) (b z : St) : Prop :=
  ∃ a, Instantiated d p ts sp b a ∧ Schedule (.generic d) p.span args a z

theorem GenericSchedule.prepared (h : GenericSchedule d p ts sp args b z)
    (valid : Index.State (Index.extent b) b) : PreparedAt p.span ts args b z := by
  obtain ⟨a,inst,rest⟩ := h
  obtain ⟨pre,_,keep⟩ := inst.frame valid
  exact ⟨a,pre,keep,rest.trace⟩

private theorem instantiate {key : String} {g : Check.Ty → M V} {u : St} {v}
    (lookup : (Check.qualify p).run b = .ok (key,u))
    (valid : Index.State (Index.extent u) u)
    (run : (Check.instGenericAt d key ts sp >>= g).run u = .ok (v,z))
    (rest : ∀ t n, Index.Good n t → Schedules (.generic d) p.span n args (g t)) :
    GenericSchedule d p ts sp args b z := by
  obtain ⟨t,_,first,last⟩ := bindRun run
  obtain ⟨_,ok,good⟩ := (Index.step d).instGenericAt _ _ _ (Index.Extent.refl _) valid first
  exact ⟨_,⟨_,_,_,lookup,first⟩,rest t _ good (Index.Extent.refl _) ok last⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem genericSchedule {p : _root_.Surface.Path} {ts mem sp w v}
    (run : (Check.callExprAt (d+1) (.mk (.genericPath p ts (some mem)) sp) args w s).run b =
      .ok (v,z)) (valid : Index.State (Index.extent b) b) :
    GenericSchedule d p ts sp args b z := by
  rw [Check.callExprAt.eq_def] at run
  dsimp only [_root_.Surface.Expr.k, _root_.Surface.Expr.sp] at run
  obtain ⟨key,_,first,rest⟩ := bindRun run
  have ok := ((Index.Safe.qualify p) (Index.Extent.refl _) valid first).2.1
  have _ih := Index.step d
  have _eff := Pass.step d
  have _slots := Slots.step d
  obtain ⟨_,_,read,more⟩ := bindRun rest
  cases read
  split at more
  case' isFalse =>
    obtain ⟨_,_,read,last⟩ := bindRun more
    cases read
    split at last
    case isFalse => contradiction
    refine instantiate first ok last ?_
  case' isTrue => refine instantiate first ok more ?_
  all_goals
    intro t m good
    repeat' argument_step
    done

theorem genericAt {p : _root_.Surface.Path} {ts mem sp w v}
    (run : (Check.callExprAt (d+1) (.mk (.genericPath p ts (some mem)) sp) args w s).run b =
      .ok (v,z)) (valid : Index.State (Index.extent b) b) : PreparedAt p.span ts args b z :=
  (genericSchedule run valid).prepared valid

theorem generic {p : _root_.Surface.Path} {ts mem sp w v}
    (run : (Check.callExprAt (d+1) (.mk (.genericPath p ts (some mem)) sp) args w s).run b =
      .ok (v,z)) (valid : Index.State (Index.extent b) b) : Prepared ts args b z := by
  obtain ⟨_,pre,keep,trace⟩ := genericAt run valid
  exact ⟨_,pre,fun good h => keep good h,trace.types⟩

end Arguments

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
