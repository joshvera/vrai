import Pipeline.Surface.Tr.Whole.Records.BodyRecordDispatch

/-! F0019, #440. Compare builtin value methods with the scanner's
intrinsic test at the exact receiver type and argument count. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St M V)
open BodyHistory (bindRun)
open BodyLimits.Failure (inherited)

variable {ty : Check.Ty} {name : String} {n d : Nat} {args : List _root_.Surface.Arg} {s : Span}

/-- Each success of a builtin must cause the action scan to veto a
resolution inherited at the member span. -/
def Recognized (ty : Check.Ty) (name : String) (n : Nat) : Prop :=
  ∀ {c : Cx} {x : SExpr} {f : Ident} {args : List _root_.Surface.Arg} {s : Span},
    BodyLimits.typed c x.sp = some ty → f.text = name → args.length = n →
    inherited c (.mk (.method x f args) s) = true

theorem builtinArity {b z vs ps}
    (run : (Check.callArgsAt d args ps name s).run b = .ok (vs,z)) :
    args.length = ps.length := by
  cases d with
  | zero => rw [Check.callArgsAt] at run; contradiction
  | succ d =>
    rw [Check.callArgsAt.eq_def] at run
    dsimp only at run
    obtain ⟨_,_,_,rest⟩ := bindRun run
    split at rest
    · contradiction
    rename_i eq
    simpa using eq

theorem Recognized.modifier {b w} (ok : (Check.bvModifier name).isSome = true) :
    Recognized (.bv b w) name 1 := by
  intro c x f args s typed method arity
  simp only [inherited,_root_.Surface.Expr.k,typed,Option.any_some,method,arity]
  conv => lhs; whnf
  split <;> first
    | contradiction
    | assumption
    | exact False.elim ((by assumption : ∀ b' w', Check.Ty.bv b w = Check.Ty.bv b' w' →
        1 = 1 → False) _ _ rfl rfl)

theorem Recognized.cast
    (numeric : (Check.isBv ty || Check.isInt ty) = true)
    (cast : (name.startsWith "to_" && (Check.bvType? (name.drop 3).toString).isSome) = true) :
    Recognized ty name 0 := by
  intro c x f args s typed method arity
  simp only [inherited,_root_.Surface.Expr.k,typed,Option.any_some,method,arity]
  cases ty <;> simp only [Check.isBv,Check.isInt,Bool.false_or,Bool.true_or] at numeric <;>
    try contradiction
  all_goals
    conv => lhs; whnf
    first | exact cast | (split <;> first | rfl | contradiction | exact cast)

theorem Recognized.toInt {b w} : Recognized (.bv b w) "to_int" 0 := by
  intro c x f args s typed method arity
  simp only [inherited,_root_.Surface.Expr.k,typed,Option.any_some,method,arity]
  rfl

open BodyHistory.Pass
open _root_.Surface.Check (Res)
variable {st b z : St} {key : String} {f : Ident} {v : V} {x : SExpr}

namespace Builtin

/-- A successful ordinary tail either has the exact builtin arity or
finishes with a resolution write distinct from the action. -/
def Outcome (key : String) (ty : Check.Ty) (f : Ident)
    (args : List _root_.Surface.Arg) (b z : St) : Prop :=
  Recognized ty f.text args.length ∨
    ∃ a r, Progress true b a ∧ r ≠ Res.fn key ∧ (Check.noteRes f.span r).run a = .ok ((),z)

def Checks (st : St) (key : String) (ty : Check.Ty) (f : Ident)
    (args : List _root_.Surface.Arg) (g : M V) : Prop :=
  ∀ {b v z}, b.staticOnly = false → g.run b = .ok (v,z) → During z st →
    (∃ σ, Front.lay st Front.layDepth ty = some σ) → Outcome key ty f args b z

end Builtin

open Builtin

theorem Builtin.Checks.builtin {ps : List Check.Ty}
    (ok : Recognized ty f.text ps.length) :
    Checks st key ty f args (Check.callArgsAt d args ps f.text s >>= fun _ => pure v) := by
  intro b v z _ run _ _
  obtain ⟨_,_,checked,_⟩ := bindRun run
  exact .inl (by rwa [builtinArity checked])

theorem Builtin.Checks.read {k : St → M V}
    (rest : ∀ a : St, a.staticOnly = false → Checks st key ty f args (k a)) :
    Checks st key ty f args (get >>= k) := by
  intro b v z off run
  obtain ⟨_,_,read,more⟩ := bindRun run
  cases read
  exact rest _ off off more

theorem Builtin.Checks.halt {msg} {k : Unit → M V} :
    Checks st key ty f args (Check.err s msg >>= k) := by
  intro b v z _ run
  obtain ⟨_,_,bad,_⟩ := bindRun run
  contradiction

theorem Builtin.Checks.choose {q : Prop} [Decidable q] {yes no : M V}
    (left : q → Checks st key ty f args yes)
    (right : ¬q → Checks st key ty f args no) :
    Checks st key ty f args (if q then yes else no) := by split <;> apply_assumption <;> assumption

theorem Builtin.Checks.before {α} {p : M α} {next : α → M V}
    (safe : BodyHistory.Pass.Safe p) (more : ∀ a, Checks st key ty f args (next a)) :
    Checks st key ty f args (p >>= next) := by
  intro b v z off run later layout
  obtain ⟨a,_,early,rest⟩ := bindRun run
  have pre := safe.progress (b := true) early
  rcases more a (pre.toEffect.staticOnly.trans off) rest later layout with ok | ⟨_,_,post,note⟩
  · exact .inl ok
  exact .inr ⟨_,_,pre.trans post,note⟩

theorem Builtin.Checks.viaSelf {r : V} {k : String} {ps t} {next : Option V → M V}
    (unique : st.callableOrder.Nodup)
    (action : st.callables.get? key = some (.action ps t))
    (missing : ∀ {b z v}, (next none).run b ≠ .ok (v,z))
    (found : ∀ x, next (some x) = pure x) :
    Checks st key ty f args (Check.selfCallAt d r f k args s >>= next) := by
  intro b v z _ run later _
  exact .inr (ValueDispatch.viaSelf unique action missing found run later)

private theorem checkTail {g : M V}
    (run : g.run b = .ok (v,z)) (off : b.staticOnly = false)
    (later : During z st) (layout : ∃ σ, Front.lay st Front.layDepth ty = some σ)
    (checks : Checks st key ty f args g) : Outcome key ty f args b z :=
  checks off run later layout

set_option maxRecDepth 4096 in
set_option maxHeartbeats 750000 in
theorem builtinMethod {ps t r u a}
    (unique : st.callableOrder.Nodup)
    (action : st.callables.get? key = some (.action ps t))
    (run : (Check.methodExprAt (d+1) x f args s).run b = .ok (v,z))
    (recv : (Check.exprAt d x none).run b = .ok (r,u))
    (miss : (Check.defKey?At d r.ty).run u = .ok (none,a))
    (off : b.staticOnly = false) (later : During z st)
    (layout : ∃ σ, Front.lay st Front.layDepth r.ty = some σ) :
    Outcome key r.ty f args a z := by
  have _ih := BodyHistory.Pass.step d
  have mode := ((_ih.defKey?At _).run (b := true) miss).staticOnly.trans
    (((_ih.exprAt _ _).run (b := true) recv).staticOnly.trans off)
  rw [Check.methodExprAt.eq_def] at run
  dsimp only at run
  obtain ⟨_,_,first,rest⟩ := bindRun run
  rw [recv] at first
  cases first
  obtain ⟨_,_,lookup,tail⟩ := bindRun rest
  rw [miss] at lookup
  cases lookup
  dsimp only at tail
  refine checkTail tail mode later layout ?_
  clear run rest tail
  with_reducible apply Checks.choose
  case' left =>
    intro numeric
    generalize cast : (if f.text.startsWith "to_" then
        Check.bvType? (f.text.drop 3).toString else none) = result
    cases result
    case some t =>
      apply Checks.builtin
      apply Recognized.cast numeric
      split at cast
      · rename_i yes
        rw [yes,cast]; rfl
      contradiction
    case' none =>
      apply Checks.choose
      · intro cond
        obtain ⟨fixed,method⟩ := Bool.and_eq_true_iff.mp cond
        apply Checks.builtin
        rw [eq_of_beq method]
        cases ht : r.ty <;> rw [ht] at fixed <;> try contradiction
        exact Recognized.toInt
      intro _
      apply Checks.choose
      · intro cond
        obtain ⟨fixed,method⟩ := Bool.and_eq_true_iff.mp cond
        apply Checks.builtin
        cases ht : r.ty <;> rw [ht] at fixed <;> try contradiction
        exact Recognized.modifier method
      intro _
      apply Checks.choose
      · intro _
        apply Checks.before (BodyHistory.Pass.Safe.showQ _)
        intro _
        apply Checks.halt
      intro _
  case' right => intro _
  all_goals
    apply Checks.read
    intro state flag
    simp only [flag,Bool.false_eq_true,↓reduceIte]
    split
  all_goals
    repeat' first
      | solve | intro _ _ _ _ bad; contradiction
      | with_reducible apply Checks.builtin
        simp_all only [List.length_nil,List.length_cons]
        intro c e m xs p typed method arity
        simp only [inherited,_root_.Surface.Expr.k,typed,Option.any_some,method,arity]
        first | rfl | assumption
      | with_reducible apply Checks.viaSelf unique action
        · intro b z v h; dsimp only at h; obtain ⟨_,_,_,bad⟩ := bindRun h; contradiction
        · intro; rfl
      | with_reducible apply Checks.before
        · checker_effect
        intro _
      | split
    all_goals
      obtain ⟨σ,lay⟩ := layout
      simp_all only [Front.layDepth,Front.lay,reduceCtorEq]
    done

open BodyLimits (ScanCx)
open BodyLimits.Failure (visit)
open BodyStmt.Calls (Clear)
variable {sc : ScanCx}

/-- The value method following a negative probe cannot be the action
selected at its member span. Both dispatches use the saved receiver. -/
theorem methodAgreement {g : Graph} {model : String}
    {rs : BodyLimits.RequestRoots sc.st} {ps t}
    (hc : Check.checkModel g model true = .ok sc.st)
    (selected : BodyLimits.roots sc.st = .ok rs)
    (input : OrdinaryProbe sc (.mk (.method x f args) s))
    (clear : Clear sc f.span)
    (action : sc.st.callables.get? key = some (.action ps t))
    (scan : visit (d+2) sc (n+1) (.action (.mk (.method x f args) s)) = .ok ()) :
    sc.resAtRec sc.unit f.span ≠ some (.fn key) := by
  intro hit
  obtain ⟨_,_,decl,_⟩ := BodyStmt.Calls.declarationAt (k := key) (sig := ⟨ps,true,t⟩)
    ⟨g,model,hc⟩ selected (by rw [action]; rfl)
  obtain ⟨veto,receiver⟩ := actionReceiverVisit scan hit decl action
  obtain ⟨_,_,_,_,_,_,test,expr,off,_,reg⟩ := input
  obtain ⟨_,_,_,_,_,_,second,miss,_,typed,method,later,exclude⟩ :=
    methodMissAt selected test expr reg clear action hit (BodyLimits.Failure.valueSite receiver).1
  have layout := methodReceiverLayout hc selected hit action scan typed
  have unique := BodyHistory.Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  rcases builtinMethod unique.order action method second miss off later layout with
    ok | ⟨_,_,pre,ne,note⟩
  · rw [ok typed rfl rfl] at veto
    contradiction
  exact exclude pre ne note

open BodyLimits.Failure (CallForm)

/-- A first disagreement must be a direct call whose checker branch
can return before writing the path resolution. -/
theorem LocalConflict.directOnly {g : Graph} {model : String}
    {rs : BodyLimits.RequestRoots st} (bad : LocalConflict rs name)
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (passed : BodyLimits.scan st = .ok ()) :
    ∃ sc : ScanCx, sc.st = st ∧ ∃ n, ∃ p : _root_.Surface.Path, ∃ loc args s key ps t,
      Check.pathText p ∈ ["Some","Option::Some","Rational::new","Rational::from_int"] ∧
      sc.resAtRec sc.unit p.span = some (.fn key) ∧
      sc.st.callables.get? key = some (.action ps t) ∧ Clear sc p.span ∧
      OrdinaryProbe sc (.mk (.call (.mk (.path p) loc) args) s) ∧
      visit 1000 sc (n+2) (.action (.mk (.call (.mk (.path p) loc) args) s)) = .ok () := by
  obtain ⟨sc,state,n,e,pos,recv,args,key,ps,t,site,hit,sig,clear,input,scan⟩ :=
    bad.ordinaryDispatch hc selected passed
  subst st
  cases site with
  | method => exact (methodAgreement (d := 998) hc selected input clear sig scan hit).elim
  | generic => exact (genericAgreement selected input.value clear sig hit).elim
  | @direct p loc args s =>
    refine ⟨sc,rfl,n,p,loc,args,s,key,ps,t,?_,hit,sig,clear,input,scan⟩
    have form : CallForm (.mk (.call (.mk (.path p) loc) args) s) s none args := .function
    rcases form.dispatch (c := sc) (d := 999) (n := n+1) with ⟨clean,_⟩ | ⟨_,_,_,fail⟩
    · have read : BodyLimits.resolved sc p.span = some (.fn key) := hit
      have veto := Bool.eq_false_iff.mpr fun veto =>
        clean p.span ⟨rfl,.inr ⟨by rw [read]; rfl,veto⟩⟩
      apply Classical.byContradiction
      intro other
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at other
      exact directAgreement selected input.value clear sig veto other.1 other.2.1
        other.2.2.1 other.2.2.2 hit
    rw [fail] at scan
    contradiction

/-- Any first mismatch would have to come from inferred option
construction, and its argument is the only nested value check. -/
theorem LocalConflict.inferredOnly {g : Graph} {model : String}
    {rs : BodyLimits.RequestRoots st} (bad : LocalConflict rs name)
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (passed : BodyLimits.scan st = .ok ()) :
    ∃ sc : ScanCx, sc.st = st ∧ ∃ p : _root_.Surface.Path, ∃ loc x s key ps t,
      Check.pathText p ∈ ["Some","Option::Some"] ∧
      sc.resAtRec sc.unit p.span = some (.fn key) ∧
      sc.st.callables.get? key = some (.action ps t) ∧ Clear sc p.span ∧
      ∃ d b a w v z i y raw out,
        let e : SExpr := .mk (.call (.mk (.path p) loc) [.mk none x]) s
        (Check.actionCallAt d e).run b = .ok (none,a) ∧
        (Check.exprAt d e w).run a = .ok (v,z) ∧ (∀ inner, w ≠ some (.option inner)) ∧
        (Check.exprAt i x none).run a = .ok (y,out) ∧
        BodyLayout.ValueRun (i+2) a e w z ∧
        (Check.exprBodyAt (i+2) e w).run a = .ok (raw,out) := by
  obtain ⟨sc,state,_,p,loc,args,s,key,ps,t,names,hit,sig,clear,input,_⟩ :=
    bad.directOnly hc selected passed
  subst st
  obtain ⟨_,_,_,_,_,_,test,expr,off,_,reg⟩ := input
  obtain ⟨name,absent,i,x,y,raw,out,rfl,child,run,body⟩ :=
    inferredAt selected test expr off reg clear sig hit names
  exact ⟨sc,rfl,p,loc,x,s,key,ps,t,name,hit,sig,clear,_,_,_,_,_,_,i,y,raw,out,
    test,expr,absent,child,run,body⟩

open BodyHistory.Slots

variable {k : FocusAt true} {p : _root_.Surface.Path}

private theorem negativePath {a loc}
    (test : (Check.actionCallAt d (.mk (.call (.mk (.path p) loc) args) s)).run b = .ok (none,a))
    (h : State k b) : State k a := by
  cases d with
  | zero => rw [Check.actionCallAt] at test; contradiction
  | succ d =>
    rw [Check.actionCallAt.eq_def] at test
    dsimp only [_root_.Surface.Expr.k] at test
    obtain ⟨_,_,qual,rest⟩ := bindRun test
    obtain ⟨_,_,read,tail⟩ := bindRun rest
    cases read
    split at tail
    · obtain ⟨_,_,_,more⟩ := bindRun tail
      obtain ⟨_,_,_,done⟩ := bindRun more
      cases done
    cases tail
    exact (BodyHistory.Slots.Safe.qualify _ h qual).1

set_option maxHeartbeats 1400000 in
private theorem afterInnerName {e : SExpr} {w raw out}
    (inner : (Check.exprInnerAt (d+1) e w).run b = .ok (v,z))
    (body : (Check.exprBodyAt d e w).run b = .ok (raw,out))
    (h : State k out) : State k z := by
  rw [Check.exprInnerAt,StateT.run_bind,body,BodyHistory.okBind] at inner
  clear body
  repeat' first
    | simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
        pure_bind,Check.unit] at inner
    | split at inner
    | cases inner
  all_goals exact ⟨⟨h.names,h.consts,h.structs,h.types,h.impls,h.builtin,h.model,h.specs,
    h.calls,h.files⟩,h.mode,h.protectedSite,h.outside,h.vacant⟩

/-- Neither a negative path probe nor the enclosing type writes can
populate an empty name slot. Only the payload needs disjointness. -/
theorem inferredPreserves {loc i a y w raw out}
    (test : (Check.actionCallAt d (.mk (.call (.mk (.path p) loc) [.mk none x]) s)).run b =
      .ok (none,a))
    (payload : (Check.exprAt i x none).run a = .ok (y,out))
    (run : BodyLayout.ValueRun (i+2) a (.mk (.call (.mk (.path p) loc) [.mk none x]) s) w z)
    (body : (Check.exprBodyAt (i+2) (.mk (.call (.mk (.path p) loc) [.mk none x]) s) w).run a =
      .ok (raw,out))
    (h : State k b) (child : Good k x) : State k z := by
  have pre := negativePath test h
  have mid := ((BodyHistory.Slots.step i).exprAt _ _ child pre payload).1
  obtain ⟨_,full | inner⟩ := run
  · rw [Check.exprAt] at full
    obtain ⟨_,_,inner,meet⟩ := bindRun full
    exact (BodyHistory.Slots.Safe.expectedV _ _ _ (by trivial)
      (afterInnerName inner body mid) meet).1
  exact afterInnerName inner body mid

local notation "walk" => BodyLimits.Occurrence.visit

private theorem argumentsGrow {pos : Span} :
    ByRole.Grows pos (args.forM fun (.mk _ e) => walk n (.expr e)) .resolution :=
  ByRole.growsList (by rintro ⟨_,_⟩; exact ByRole.growsVisit)

/-- Charge the callee's path span once, irrespective of the spans of
the call and callee expressions. -/
theorem directCost {loc : Span} :
    ByRole.Cost p.span (walk n (.expr (.mk (.call (.mk (.path p) loc) args) s))) 1
      .resolution := by
  cases n with
  | zero => intro _ _ bad; contradiction
  | succ n =>
    rw [BodyLimits.Occurrence.visit]
    exact ByRole.Cost.seq (i := 0) ByRole.growsAdd
      ((BodyLayout.PathVisit.Form.resolutionCost (s := loc) n (.plain (p := p))).seq
        (argumentsGrow (args := args) (n := n)))

theorem directArguments {loc : Span}
    (room : FocusFor.live k → ByRole.Room k.key.span
      (walk n (.expr (.mk (.call (.mk (.path p) loc) args) s))) 1 .resolution)
    (eq : k.key.span = p.span) : Good k args := by
  have apart : child k (args.forM fun (.mk _ e) => walk (n-1) (.expr e)) := by
    intro live
    have full := room live
    cases n with
    | zero => obtain ⟨_,_,fail,_⟩ := full; contradiction
    | succ n =>
      rw [BodyLimits.Occurrence.visit,eq] at full
      have path := BodyLayout.PathVisit.Form.resolutionCost (s := loc) n (.plain (p := p))
      have growth := argumentsGrow (args := args) (n := n) (pos := p.span)
      have tail := (full.split ByRole.growsAdd (path.seq growth)).2
      rw [eq]
      exact (tail.split path growth).2.none growth
  rintro ⟨_,e⟩ mem
  exact (apart.each (by rintro ⟨_,_⟩; exact ByRole.growsVisit) _ mem).expr

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
