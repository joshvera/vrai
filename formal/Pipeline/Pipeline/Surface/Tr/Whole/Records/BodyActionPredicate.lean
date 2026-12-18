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

theorem first {id}
    (reg : Region c b z (.mk (.call (.mk (.path p) sp) [.mk id x]) s) false)
    (probe : (Check.actionCallAt d x).run b = .ok (some call,a))
    (last : (Check.addRef call.key).run a = .ok ((),z)) : Probe c x := by
  have fin := Arguments.frame (Pass.Safe.addRef _) (fun {_} => Slots.Safe.addRef _) last
  refine ⟨_,_,_,_,probe, Arguments.region (ls := []) (rs := [])
    (head := fun m => walk m (.expr (.mk (.path p) sp))) reg
    (fun _ => walkArgs) (fun _ => growsVisit) rfl reg.valid (.refl _) fin.progress
    (fun _ _ h => h) (fun _ => fin.safe)⟩

theorem both {id other tv}
    (reg : Region c b z (.mk (.call (.mk (.path p) sp) [.mk id x,.mk other y]) s) false)
    (probe : (Check.actionCallAt d x).run b = .ok (some call,a))
    (target : (Check.exprAt d y (some call.state)).run a = .ok (tv,u))
    (last : (Check.addRef call.key).run u = .ok ((),z)) :
    Probe c x ∧ ValueRecording c y := by
  have fin := Arguments.frame (Pass.Safe.addRef _) (fun {_} => Slots.Safe.addRef _) last
  have pre := ((Pass.step d).actionCallAt _).progress (b := true) probe
  obtain ⟨_,valid,good⟩ := (Index.step d).actionCallAt _ (Index.Extent.refl _) reg.valid probe
  have dest := Index.Good.some (Index.Good.result (Index.Good.unsome good))
  have post := interval target dest
  constructor
  · refine ⟨_,_,_,_,probe, Arguments.region (ls := []) (rs := [y])
      (head := fun m => walk m (.expr (.mk (.path p) sp))) reg
      (fun _ => walkArgs) (fun _ => growsVisit) rfl reg.valid (.refl _)
      (post.progress.trans fin.progress) (fun _ _ h => h) ?_⟩
    intro k clean h
    exact fin.safe (post.safe (clean y List.mem_cons_self) h)
  refine Region.checked ?_ target dest
  refine Arguments.region (ls := [x]) (rs := [])
    (head := fun m => walk m (.expr (.mk (.path p) sp))) reg
    (fun _ => walkArgs) (fun _ => growsVisit) rfl valid pre fin.progress ?_ (fun _ => fin.safe)
  intro k m _ clean h
  exact ((Slots.step d).actionCallAt x (clean x List.mem_cons_self) h probe).1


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
def Origin (c : ScanCx) (x : Expr) : Prop :=
  ∃ p sp id rest s, (Check.pathText p = "enabled" ∨ Check.pathText p = "steps_to") ∧
    ValueRecording c (.mk (.call (.mk (.path p) sp) (.mk id x :: rest)) s)

theorem reduce {kind}
    (form : Form kind) (ok : ValueRecording c (.mk kind s))
    (path : ChildPath i (.job c n (.value (.mk kind s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f e, k < i ∧ ((Origin c e ∧ Probe c e ∧ ChildPath k (.job c f (.action e)) j leaf) ∨
      (ValueRecording c e ∧ ChildPath k (.job c f (.value e)) j leaf)) := by
  cases form with
  | @predicate p sp args name =>
    obtain ⟨d,_,_,_,_,body,_,reg⟩ := Region.body ok
    rw [Check.exprBodyAt.eq_def] at body
    dsimp only [Expr.k] at body
    cases d with
    | zero => rw [Check.callExprAt] at body; contradiction
    | succ d =>
      rcases name with en | st
      · obtain ⟨id,x,_,_,rfl,probe,last⟩ := enabled en body
        have scan := Requirements.enabled (c := c) (n := valueBudget c n s) (s := s)
          (sp := sp) (id := id) (x := x) en
        obtain ⟨_,_,lt,need,rest⟩ := follow path gap scan.1
        cases scan.2 _ need
        exact ⟨_,_,_,lt,.inl ⟨⟨_,_,_,_,_,.inl en,ok⟩,first reg probe last,rest⟩⟩
      obtain ⟨id,x,other,y,_,_,_,_,rfl,probe,target,last⟩ := steps st body
      have scan := Requirements.stepsTo (c := c) (n := valueBudget c n s) (s := s)
        (sp := sp) (id := id) (x := x) (other := other) (y := y) st
      obtain ⟨_,_,lt,need,rest⟩ := follow path gap scan.1
      obtain ⟨act,value⟩ := both reg probe target last
      rcases scan.2 _ need with rfl | rfl
      · exact ⟨_,_,_,lt,.inl ⟨⟨_,_,_,_,_,.inr st,ok⟩,act,rest⟩⟩
      exact ⟨_,_,_,lt,.inr ⟨value,rest⟩⟩

/-- A successful probe is necessarily a callable. A missing-record
path cannot stop at its action node or take a control-flow edge. -/
theorem Probe.dispatch (probe : Probe c x)
    (path : ChildPath i (.job c n (.action x)) j leaf) (gap : Frontier err j leaf) :
    ∃ k fuel child, i = k+1 ∧ n = fuel+1 ∧
      DispatchChild c fuel x child ∧ ChildPath k child j leaf := by
  obtain ⟨_,_,_,_,run,_⟩ := probe
  obtain ⟨_,_,_,_,_,site,_⟩ := BodyStmt.Calls.probeWrite run
  cases path with
  | here => cases gap with | action more => cases site <;> cases more
  | down edge rest =>
    cases edge with
    | call step => exact ⟨_,_,_,rfl,rfl,step,rest⟩
    | control other => cases site <;> cases other
    | returned plain => cases site <;> contradiction

end ActionPredicate

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
