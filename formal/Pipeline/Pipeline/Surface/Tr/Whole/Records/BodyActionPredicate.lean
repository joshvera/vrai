import Pipeline.Surface.Tr.Whole.Records.BodyGenericCall

/-! F0019, #440. The checker visits an action predicate's first
argument as a probe. Only steps_to checks a second argument as a
value, at the result type returned by that very probe. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St M V)
open BodyHistory BodyHistory.Slots Operand
open BodyLimits (ScanCx)
local notation "walk" => BodyLimits.Occurrence.visit

namespace ActionPredicate
variable {p : _root_.Surface.Path} {s sp : Span} {d : Nat} {w : Option Check.Ty}
  {args : List Arg} {b z : St} {v : V}

-- Both predicates pass the same scalar-name check and positional
-- arity check before probing the first argument.
local macro "open_probe " name:ident run:ident call:ident fin:ident : tactic => `(tactic| (
  rw [Check.callExprAt.eq_def] at $run:ident
  dsimp only [Expr.k] at $run:ident
  obtain ⟨_,_,first,rest⟩ := bindRun $run
  obtain ⟨_,_,second,rest⟩ := bindRun rest
  clear $run
  cases first
  simp only [Check.scalarType?,Check.q,Check.unit,StateT.run_bind,StateT.run_get,
    StateT.run_pure,pure_bind] at second
  split at second <;> cases second
  all_goals
    simp only [($name),String.reduceBEq,Bool.false_or,Bool.false_and,Bool.false_eq_true,↓reduceIte] at rest
    obtain ⟨_,_,pos,last⟩ := bindRun rest
    cases Arguments.positional pos
    clear rest
    split at last <;> try contradiction
    obtain ⟨_,_,$call,$fin⟩ := bindRun last
    clear last
    split at $fin:ident <;> try contradiction))

theorem enabled (name : Check.pathText p = "enabled")
    (run : (Check.callExprAt (d+1) (.mk (.path p) sp) args w s).run b = .ok (v,z)) :
    ∃ id x call a, args = [.mk id x] ∧
      (Check.actionCallAt d x).run b = .ok (some call,a) ∧
      (Check.addRef call.key).run a = .ok ((),z) := by
  open_probe name run call fin
  all_goals
    obtain ⟨_,_,ref,done⟩ := bindRun fin
    cases done
    exact ⟨_,_,_,_,rfl,call,ref⟩

theorem steps (name : Check.pathText p = "steps_to")
    (run : (Check.callExprAt (d+1) (.mk (.path p) sp) args w s).run b = .ok (v,z)) :
    ∃ id x other y call a tv u, args = [.mk id x,.mk other y] ∧
      (Check.actionCallAt d x).run b = .ok (some call,a) ∧
      (Check.exprAt d y (some call.state)).run a = .ok (tv,u) ∧
      (Check.addRef call.key).run u = .ok ((),z) := by
  open_probe name run call fin
  all_goals
    obtain ⟨_,_,target,rest⟩ := bindRun fin
    obtain ⟨_,_,ty,post⟩ := bindRun rest
    unfold Check.expectTy at ty
    split at ty
    case isFalse =>
      obtain ⟨_,_,_,bad⟩ := bindRun ty
      obtain ⟨_,_,_,bad⟩ := bindRun bad
      contradiction
    cases ty
    obtain ⟨_,_,ref,done⟩ := bindRun post
    cases done
    exact ⟨_,_,_,_,_,_,_,_,rfl,call,target,ref⟩

variable {c : ScanCx} {x y : Expr} {a u : St} {call : Check.ActionCall}

def Probe (c : ScanCx) (x : Expr) : Prop :=
  ∃ d b a call, (Check.actionCallAt d x).run b = .ok (some call,a) ∧ Region c b a x true

private theorem walkArgs {m} :
    walk (m+1) (.expr (.mk (.call (.mk (.path p) sp) args) s)) = (do
      BodyLimits.Occurrence.add .expression s
      walk m (.expr (.mk (.path p) sp))
      (Arguments.values args).forM fun e => walk m (.expr e)) := by
  rw [BodyLimits.Occurrence.visit]
  dsimp only
  rw [← Arguments.walks]
  rfl

/-- A probe has a checker interval but no value-type write. -/
def Probed (b z : St) (root x : Expr) : Prop :=
  ∃ d a call, (Check.actionCallAt d x).run b = .ok (some call,a) ∧
    Conditions.Window b z (.expr root) b a (.expr x)

theorem Probed.recorded {root} (hit : Probed b z root x) (reg : Region c b z root false) :
    Probe c x := by
  obtain ⟨_,_,_,run,part⟩ := hit
  exact ⟨_,_,_,_,run,part.operand reg⟩

theorem callBody
    (body : (Check.exprBodyAt (d+1) (.mk (.call (.mk (.path p) sp) args) s) w).run b = .ok (v,z)) :
    ∃ m, (Check.callExprAt (m+1) (.mk (.path p) sp) args w s).run b = .ok (v,z) := by
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [Expr.k] at body
  cases d with
  | zero => rw [Check.callExprAt] at body; contradiction
  | succ => exact ⟨_,body⟩

/-- Keep the concrete probe exit so clients can compare the tables
on either side of the final reference update. -/
theorem enabledWindow {id key} (valid : Index.State (Index.extent b) b)
    (last : (Check.addRef key).run a = .ok ((),z)) :
    Conditions.Window b z (.expr (.mk (.call (.mk (.path p) sp) [.mk id x]) s)) b a (.expr x) := by
  have fin := Arguments.frame (Pass.Safe.addRef _) (fun {_} => Slots.Safe.addRef _) last
  exact Arguments.window (ls := []) (rs := [])
    (head := fun m => walk m (.expr (.mk (.path p) sp)))
    (fun _ => walkArgs) (fun _ => growsVisit) rfl valid (.refl _) fin.progress
    (fun _ _ h => h) (fun _ => fin.safe)

/-- The target starts at the action exit with the state type selected
by that probe. Neither the order nor the expected type is chosen anew. -/
theorem stepsWindows {id other tv} (initial : Index.State (Index.extent b) b)
    (probe : (Check.actionCallAt d x).run b = .ok (some call,a))
    (target : (Check.exprAt d y (some call.state)).run a = .ok (tv,u))
    (last : (Check.addRef call.key).run u = .ok ((),z)) :
    let root := Conditions.Part.expr (.mk (.call (.mk (.path p) sp) [.mk id x,.mk other y]) s)
    Conditions.Window b z root b a (.expr x) ∧
    Conditions.Window b z root a u (.expr y) ∧ Index.Good (Index.extent a) (some call.state) := by
  dsimp only
  have fin := Arguments.frame (Pass.Safe.addRef _) (fun {_} => Slots.Safe.addRef _) last
  have pre := ((Pass.step d).actionCallAt _).progress (b := true) probe
  obtain ⟨_,valid,good⟩ := (Index.step d).actionCallAt _ (Index.Extent.refl _) initial probe
  have dest := Index.Good.some (Index.Good.result (Index.Good.unsome good))
  have post := interval target dest
  refine ⟨?_,?_,dest⟩
  · refine Arguments.window (ls := []) (rs := [y])
      (head := fun m => walk m (.expr (.mk (.path p) sp)))
      (fun _ => walkArgs) (fun _ => growsVisit) rfl initial (.refl _)
      (post.progress.trans fin.progress) (fun _ _ h => h) ?_
    intro k clean h
    exact fin.safe (post.safe (clean y List.mem_cons_self) h)
  refine Arguments.window (ls := [x]) (rs := [])
    (head := fun m => walk m (.expr (.mk (.path p) sp)))
    (fun _ => walkArgs) (fun _ => growsVisit) rfl valid pre fin.progress ?_ (fun _ => fin.safe)
  intro k m _ clean h
  exact ((Slots.step d).actionCallAt x (clean x List.mem_cons_self) h probe).1

theorem first (name : Check.pathText p = "enabled") (valid : Index.State (Index.extent b) b)
    (body : (Check.exprBodyAt (d+1) (.mk (.call (.mk (.path p) sp) args) s) w).run b = .ok (v,z)) :
    ∃ id x, args = [.mk id x] ∧ Probed b z (.mk (.call (.mk (.path p) sp) args) s) x := by
  obtain ⟨_,run⟩ := callBody body
  obtain ⟨id,x,_,_,rfl,probe,last⟩ := enabled name run
  exact ⟨_,_,rfl,_,_,_,probe,enabledWindow valid last⟩

theorem both (name : Check.pathText p = "steps_to") (initial : Index.State (Index.extent b) b)
    (body : (Check.exprBodyAt (d+1) (.mk (.call (.mk (.path p) sp) args) s) w).run b = .ok (v,z)) :
    ∃ id x other y, args = [.mk id x,.mk other y] ∧
      Probed b z (.mk (.call (.mk (.path p) sp) args) s) x ∧
      Conditions.Entered b z (.expr (.mk (.call (.mk (.path p) sp) args) s)) y := by
  obtain ⟨d,run⟩ := callBody body
  obtain ⟨id,x,other,y,_,_,_,_,rfl,probe,target,last⟩ := steps name run
  obtain ⟨left,right,dest⟩ := stepsWindows (p := p) (sp := sp) (s := s)
    (id := id) (other := other) initial probe target last
  exact ⟨_,_,_,_,rfl,⟨_,_,_,probe,left⟩,_,_,_,_,_,right,target,dest⟩

variable {i j n : Nat} {leaf : Child} {err : BodyLimits.Problem}

private theorem follow
    (path : ChildPath i (.job c n (.value (.mk (.call (.mk (.path p) sp) args) s))) j leaf)
    (gap : Frontier err j leaf)
    (clean : ∀ pos, ¬ (Requirements.call (Requirements.source c) (valueBudget c n s) s
      (.mk (.path p) sp) args).issue pos .missingRecord) :
    ∃ k child, k < i ∧ (Requirements.call (Requirements.source c) (valueBudget c n s) s
      (.mk (.path p) sp) args).needs child ∧ ChildPath k child j leaf := by
  cases path with
  | here =>
    generalize eq : ExprKind.call (.mk (.path p) sp) args = kind at gap
    cases gap with
    | compound _ _ _ issue => cases eq; exact False.elim (clean _ issue)
    | emptyType =>
      rename_i lit _ _ _
      cases lit with
      | values shape => cases shape <;> contradiction
      | pairs => contradiction
    | missing h _ other | path other | nonValue other => cases other <;> contradiction
    | record => contradiction
  | down edge rest =>
    generalize eq : ExprKind.call (.mk (.path p) sp) args = kind at edge
    cases edge with
    | compound _ need _ => cases eq; exact ⟨_,_,Nat.lt_succ_self _,need,rest⟩
    | branch other | operand other | path other => cases other <;> contradiction
    | entry =>
      rename_i lit _
      cases lit with
      | values shape => cases shape <;> contradiction
      | pairs => contradiction
    | member | record => contradiction

inductive Form : ExprKind → Prop where
  | predicate {p : _root_.Surface.Path} {sp : Span} {args : List Arg}
      (name : Check.pathText p = "enabled" ∨ Check.pathText p = "steps_to") :
      Form (.call (.mk (.path p) sp) args)

/-- Retain the enclosing occurrence too. A probe has no value slot of
its own, and its resolution must be read under the parent's owner. -/
def OriginFrom (parent : Expr → Prop) (x : Expr) : Prop :=
  ∃ p sp id rest s, (Check.pathText p = "enabled" ∨ Check.pathText p = "steps_to") ∧
    parent (.mk (.call (.mk (.path p) sp) (.mk id x :: rest)) s)

def Origin (c : ScanCx) (x : Expr) : Prop :=
  ∃ p sp id rest s, (Check.pathText p = "enabled" ∨ Check.pathText p = "steps_to") ∧
    RootRecording c (.mk (.call (.mk (.path p) sp) (.mk id x :: rest)) s)

/-- Select the same syntax edge for a single visit or a replay. -/
theorem routeFrom {parent A P : Expr → Prop}
    (name : Check.pathText p = "enabled" ∨ Check.pathText p = "steps_to")
    (ok : parent (.mk (.call (.mk (.path p) sp) args) s))
    (one : Check.pathText p = "enabled" → ∃ id x, args = [.mk id x] ∧ A x)
    (two : Check.pathText p = "steps_to" → ∃ id x other y, args = [.mk id x,.mk other y] ∧ A x ∧ P y)
    (path : ChildPath i (.job c n (.value (.mk (.call (.mk (.path p) sp) args) s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f e, k < i ∧ ((OriginFrom parent e ∧ A e ∧ ChildPath k (.job c f (.action e)) j leaf) ∨
      (P e ∧ ChildPath k (.job c f (.value e)) j leaf)) := by
  rcases name with en | st
  · obtain ⟨id,x,rfl,act⟩ := one en
    have scan := Requirements.enabled (c := c) (n := valueBudget c n s) (s := s)
      (sp := sp) (id := id) (x := x) en
    obtain ⟨_,_,lt,need,rest⟩ := follow path gap scan.1
    cases scan.2 _ need
    exact ⟨_,_,_,lt,.inl ⟨⟨_,_,_,_,_,.inl en,ok⟩,act,rest⟩⟩
  obtain ⟨id,x,other,y,rfl,act,value⟩ := two st
  have scan := Requirements.stepsTo (c := c) (n := valueBudget c n s) (s := s)
    (sp := sp) (id := id) (x := x) (other := other) (y := y) st
  obtain ⟨_,_,lt,need,rest⟩ := follow path gap scan.1
  rcases scan.2 _ need with rfl | rfl
  · exact ⟨_,_,_,lt,.inl ⟨⟨_,_,_,_,_,.inr st,ok⟩,act,rest⟩⟩
  exact ⟨_,_,_,lt,.inr ⟨value,rest⟩⟩

theorem route {A P : Expr → Prop}
    (name : Check.pathText p = "enabled" ∨ Check.pathText p = "steps_to")
    (ok : RootRecording c (.mk (.call (.mk (.path p) sp) args) s))
    (one : Check.pathText p = "enabled" → ∃ id x, args = [.mk id x] ∧ A x)
    (two : Check.pathText p = "steps_to" → ∃ id x other y, args = [.mk id x,.mk other y] ∧ A x ∧ P y)
    (path : ChildPath i (.job c n (.value (.mk (.call (.mk (.path p) sp) args) s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f e, k < i ∧ ((Origin c e ∧ A e ∧ ChildPath k (.job c f (.action e)) j leaf) ∨
      (P e ∧ ChildPath k (.job c f (.value e)) j leaf)) :=
  routeFrom name ok one two path gap

theorem reduce {kind}
    (form : Form kind) (ok : ValueRecording c (.mk kind s))
    (path : ChildPath i (.job c n (.value (.mk kind s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f e, k < i ∧ ((Origin c e ∧ Probe c e ∧ ChildPath k (.job c f (.action e)) j leaf) ∨
      (ValueRecording c e ∧ ChildPath k (.job c f (.value e)) j leaf)) := by
  cases form with
  | @predicate p sp args name =>
    obtain ⟨d,_,_,_,_,body,_,reg⟩ := Region.body ok
    refine route name ok.rootSlot ?_ ?_ path gap
    · intro en
      obtain ⟨_,_,eq,act⟩ := first en reg.valid body
      exact ⟨_,_,eq,act.recorded reg⟩
    intro st
    obtain ⟨_,_,_,_,eq,act,value⟩ := both st reg.valid body
    exact ⟨_,_,_,_,eq,act.recorded reg,value.fromBody reg⟩

/-- A successful probe is necessarily a callable. A missing-record
path cannot stop at its action node or take a control-flow edge. -/
theorem dispatchOf (run : (Check.actionCallAt d x).run b = .ok (some call,z))
    (path : ChildPath i (.job c n (.action x)) j leaf) (gap : Frontier err j leaf) :
    ∃ k fuel child, i = k+1 ∧ n = fuel+1 ∧
      DispatchChild c fuel x child ∧ ChildPath k child j leaf := by
  obtain ⟨_,_,_,_,_,site,_⟩ := BodyStmt.Calls.probeWrite run
  cases path with
  | here => cases gap with | action more => cases site <;> cases more
  | down edge rest =>
    cases edge with
    | call step => exact ⟨_,_,_,rfl,rfl,step,rest⟩
    | control other => cases site <;> cases other
    | returned plain => cases site <;> contradiction

theorem Probe.dispatch (probe : Probe c x)
    (path : ChildPath i (.job c n (.action x)) j leaf) (gap : Frontier err j leaf) :
    ∃ k fuel child, i = k+1 ∧ n = fuel+1 ∧
      DispatchChild c fuel x child ∧ ChildPath k child j leaf := by
  obtain ⟨_,_,_,_,run,_⟩ := probe
  exact dispatchOf run path gap

end ActionPredicate

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
