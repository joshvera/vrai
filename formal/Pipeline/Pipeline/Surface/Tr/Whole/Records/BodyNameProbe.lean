import Pipeline.Surface.Tr.Whole.Records.BodyNameCall

/-! F0019, #440. A successful action probe has no value slot.
Keep its checker interval and lift only its actual value children.
The steps_to target is checked against the state of that probe. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
open BodyLimits.Occurrence (Collect add)
open Operand Arguments
local notation "walk" => BodyLimits.Occurrence.visit

variable {b a u z : St} {e x : Expr} {sp s loc : Span} {kind : ExprKind}
  {args : List Arg} {name : Option Ident} {f : Ident} {p : _root_.Surface.Path}
  {ts : List TypeExpr} {w : Option Check.Ty} {v : V} {d : Nat} {c : ScanCx}

open BodyLimits.Failure (CallForm)
open ActionPredicate

variable {y : Expr} {call : Check.ActionCall} {root : Expr}

/-- Keep the action checker run, including the state before the target
of steps_to. Every input is checked in the predicate's caller. -/
def FramedProbe (c : ScanCx) (x : Expr) : Prop :=
  ∃ d b a call, (Check.actionCallAt d x).run b = .ok (some call,a) ∧
    Index.State (Index.extent b) b ∧ ∀ {e}, NamePiece b a x e → Framed c e

theorem NamePiece.probeInputs {pos recv} (valid : Index.State (Index.extent b) b)
    (run : (Check.actionCallAt d x).run b = .ok (some call,a)) (form : CallForm x pos recv args) :
    (∀ {r}, recv = some r → NamePiece b a x r) ∧
    (∀ {id e}, Arg.mk id e ∈ args → NamePiece b a x e) := by
  obtain ⟨_,_,_,_,_,site,_⟩ := BodyStmt.Calls.probeWrite run
  cases site <;> cases form
  · cases d with
    | zero => rw [Check.actionCallAt] at run; contradiction
    | succ d =>
      obtain ⟨_,_,first,trace⟩ := ActionPredicate.methodTrace run valid
      refine ⟨?_,fun hit => NamePiece.methodArgument first trace hit⟩
      intro a same
      cases same
      exact NamePiece.receiver valid first trace
  · exact ⟨fun eq => by contradiction,fun hit =>
      NamePiece.namedArgument (directTrace run valid) hit⟩
  exact ⟨fun eq => by contradiction,fun hit =>
    NamePiece.specializedArgument (specializedTrace run valid) hit⟩

theorem FramedProbe.inputs {pos recv} (probe : FramedProbe c x) (form : CallForm x pos recv args) :
    (∀ {a}, recv = some a → Framed c a) ∧
    (∀ {id e}, Arg.mk id e ∈ args → Framed c e) := by
  obtain ⟨d,_,_,_,run,valid,lift⟩ := probe
  obtain ⟨receiver,actual⟩ := NamePiece.probeInputs valid run form
  exact ⟨fun eq => lift (receiver eq),fun hit => lift (actual hit)⟩

private theorem position {ls rs : List Expr}
    (eq : Arguments.values args = ls ++ x :: rs)
    (valid : Index.State (Index.extent a) a)
    (pre : Pass.Progress true b a) (post : Pass.Progress true u z)
    (before : ∀ {names} {k : FocusAt names}, Good k ls → State k b → State k a)
    (after : ∀ {names} {k : FocusAt names}, Good k rs → State k u → State k z) :
    NameSlice b z (.mk (.call (.mk (.path p) sp) args) s) a u x := by
  refine NameSlice.argument (head := fun m => walk m (.expr (.mk (.path p) sp)))
    ?_ (fun _ => ByRole.growsVisit) eq valid pre post (fun _ good => before good)
    (fun good => after good) (fun _ good => after good)
  intro m
  rw [BodyLimits.Occurrence.visit]
  dsimp only
  rw [← Arguments.walks]
  rfl

theorem NameSlice.probe (part : NameSlice b z root b a x)
    (probe : (Check.actionCallAt d x).run b = .ok (some call,a))
    (lift : ∀ {e}, NamePiece b z root e → Framed c e) : FramedProbe c x :=
  ⟨_,_,_,_,probe,part.types.valid,fun input => lift (input.under part)⟩

def ProbeSlice (b z : St) (root x : Expr) : Prop :=
  ∃ d a call, (Check.actionCallAt d x).run b = .ok (some call,a) ∧ NameSlice b z root b a x

theorem ProbeSlice.enabled (valid : Index.State (Index.extent b) b)
    (body : (Check.exprBodyAt (d+1) (.mk (.call (.mk (.path p) sp) args) s) w).run b = .ok (v,z))
    (en : Check.pathText p = "enabled") :
    ∃ id x, args = [.mk id x] ∧ ProbeSlice b z (.mk (.call (.mk (.path p) sp) args) s) x := by
  obtain ⟨_,run⟩ := ActionPredicate.callBody body
  obtain ⟨id,x,_,_,rfl,probe,last⟩ := ActionPredicate.enabled en run
  refine ⟨_,_,rfl,_,_,_,probe,?_⟩
  exact position (ls := []) (rs := []) rfl valid (.refl _)
    ((Pass.Safe.addRef _).progress last) (fun _ h => h)
    (fun _ h => (Slots.Safe.addRef _ h last).1)

theorem ProbeSlice.stepsTo (initial : Index.State (Index.extent b) b)
    (body : (Check.exprBodyAt (d+1) (.mk (.call (.mk (.path p) sp) args) s) w).run b = .ok (v,z))
    (st : Check.pathText p = "steps_to") :
    ∃ id x other y, args = [.mk id x,.mk other y] ∧
      ProbeSlice b z (.mk (.call (.mk (.path p) sp) args) s) x ∧
      NamePiece b z (.mk (.call (.mk (.path p) sp) args) s) y := by
  obtain ⟨d,run⟩ := ActionPredicate.callBody body
  obtain ⟨id,x,other,y,_,_,_,_,rfl,probe,target,last⟩ := ActionPredicate.steps st run
  obtain ⟨_,valid,good⟩ := (Index.step d).actionCallAt _ (Index.Extent.refl _) initial probe
  have dest := Index.Good.some (Index.Good.result (Index.Good.unsome good))
  have close := (Pass.Safe.addRef _).progress (b := true) last
  refine ⟨_,_,_,_,rfl,⟨_,_,_,probe,?_⟩,NamePiece.full ?_ target dest⟩
  · refine position (ls := []) (rs := [y]) rfl initial (.refl _)
      ((Operand.interval target dest).progress.trans close) (fun _ h => h) ?_
    intro names k clean h
    have after := ((Slots.step d).exprAt _ _ (clean y List.mem_cons_self) h target).1
    exact (Slots.Safe.addRef _ after last).1
  refine position (ls := [x]) (rs := []) rfl valid
    (((Pass.step d).actionCallAt _).progress probe) close ?_
    (fun _ h => (Slots.Safe.addRef _ h last).1)
  intro names k clean h
  exact ((Slots.step d).actionCallAt _ (clean x List.mem_cons_self) h probe).1

theorem Framed.enabled (seen : Framed c (.mk (.call (.mk (.path p) sp) args) s))
    (en : Check.pathText p = "enabled") :
    ∃ id x, args = [.mk id x] ∧ FramedProbe c x := by
  obtain ⟨_,_,_,_,_,body,valid,_,lift⟩ := seen.body
  obtain ⟨_,_,eq,_,_,_,probe,slice⟩ := ProbeSlice.enabled valid body en
  exact ⟨_,_,eq,slice.probe probe lift⟩

theorem Framed.stepsTo (seen : Framed c (.mk (.call (.mk (.path p) sp) args) s))
    (st : Check.pathText p = "steps_to") :
    ∃ id x other y, args = [.mk id x,.mk other y] ∧ FramedProbe c x ∧ Framed c y := by
  obtain ⟨_,_,_,_,_,body,initial,_,lift⟩ := seen.body
  obtain ⟨_,_,_,_,eq,⟨_,_,_,probe,slice⟩,target⟩ := ProbeSlice.stepsTo initial body st
  exact ⟨_,_,_,_,eq,slice.probe probe lift,lift target⟩

variable {i j n : Nat} {leaf : Child} {err : BodyLimits.Problem}
  {g : Graph} {m : String} {rs : BodyLimits.RequestRoots c.st}

theorem Framed.predicatePath (seen : Framed c (.mk kind s))
    (root : RootRecording c (.mk kind s)) (selected : BodyLimits.roots c.st = .ok rs)
    (form : ActionPredicate.Form kind)
    (path : ChildPath i (.job c n (.value (.mk kind s))) j leaf)
    (gap : Frontier err j leaf) :
    (∃ k fuel e, k < i ∧ Framed c e ∧ ChildPath k (.job c fuel (.value e)) j leaf) ∨
      ∃ k child, k < i ∧ StatementSlot.BlockTarget c.st child ∧ ChildPath k child j leaf := by
  cases form with
  | predicate name =>
    obtain ⟨_,_,_,lt,step⟩ :=
      ActionPredicate.route name root seen.enabled seen.stepsTo path gap
    rcases step with ⟨origin,probe,tail⟩ | ⟨hit,tail⟩
    · have ⟨_,_,_,_,run,_⟩ := probe
      obtain ⟨_,_,_,rfl,rfl,edge,rest⟩ := dispatchOf run tail gap
      have smaller := Nat.lt_of_succ_lt lt
      rcases followInputs (P := Framed c) (fun form => probe.inputs form) edge rest gap with
        ⟨miss,_⟩ | ⟨_,_,val,more⟩ | ⟨_,_,_,target,more⟩
      · exact (origin.noFallback selected miss).elim
      · exact .inl ⟨_,_,_,smaller,val,more⟩
      exact .inr ⟨_,_,smaller,.body target,more⟩
    exact .inl ⟨_,_,_,lt,hit,tail⟩

/-- After both action predicates, a path still in the caller has
only a local lookup or a constant, field or binder edge left. -/
inductive ProbeEnd (c : ScanCx) (cap j : Nat) (leaf : Child) (err : BodyLimits.Problem) : Prop where
  | callee {k : Nat} {child : Child} (lt : k < cap) (target : StatementSlot.BlockTarget c.st child)
      (path : ChildPath k child j leaf) : ProbeEnd c cap j leaf err
  | lookup {fuel : Nat} {tag : ExprKind} {pos : Span}
      (seen : Framed c (.mk tag pos)) (atSite : leaf = .job c fuel (.value (.mk tag pos)))
      (other : ¬ ∃ x args, tag = .call x args)
      (issue : CompoundLookup c fuel tag pos err) : ProbeEnd c cap j leaf err
  | constant {k fuel : Nat} {child : Child} {tag : ExprKind} {pos site : Span}
      (lt : k < cap) (seen : Framed c (.mk tag pos)) (form : PathVisit.Form tag site)
      (edge : PathVisit.Edge c (valueBudget c fuel pos) pos site child)
      (path : ChildPath k child j leaf) : ProbeEnd c cap j leaf err
  | field {k : Nat} {child : Child} {pos : Span} {x : Expr} {f : Ident}
      (lt : k < cap) (seen : Framed c (.mk (.field x f) pos))
      (edge : Requirements.FieldChild c x f child)
      (path : ChildPath k child j leaf) : ProbeEnd c cap j leaf err
  | binder {k : Nat} {child : Child} {y : Expr} (lt : k < cap) (seen : Framed c y)
      (edge : Requirements.BinderChild c y child)
      (path : ChildPath k child j leaf) : ProbeEnd c cap j leaf err

private theorem remaining {cap : Nat}
    (out : AfterMatches c j leaf err i n (.mk kind s))
    (literal : ¬ ∃ p ts rows base, kind = .struct p ts rows base)
    (method : ¬ ∃ x f args, kind = .method x f args)
    (call : ¬ ∃ x args, kind = .call x args)
    (ok : ValueRecording c (.mk kind s)) (hc : Check.checkModel g m true = .ok c.st)
    (le : i ≤ cap) (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    ProbeEnd c cap j leaf err := by
  cases out.path with
  | here =>
    have form := ok.lookup hc gap bad
    refine .lookup out.framed rfl call ⟨ok.rootSlot,form,?_,?_,Frontier.compoundIssue form gap⟩
    · intro length
      cases length
      exact method ⟨_,_,_,rfl⟩
    intro predicate
    cases predicate
    exact call ⟨_,_,rfl⟩
  | down edge rest =>
    cases edge with
    | branch step =>
      cases step with
      | block => exact (out.otherBranch .block).elim
      | test | yes | no => exact (out.otherBranch .branch).elim
      | scrutinee | selected => exact (out.otherMatch ⟨_,_,rfl⟩).elim
    | entry => exact (out.otherCollection ⟨_,rfl⟩).elim
    | operand form => exact (out.otherOperand form).elim
    | member => exact (out.otherMember ⟨_,_,rfl⟩).elim
    | record => exact (literal ⟨_,_,_,_,rfl⟩).elim
    | path form edge => exact .constant le out.framed form edge rest
    | compound form need same =>
      by_cases field : ∃ x f, kind = .field x f
      · obtain ⟨_,_,rfl⟩ := field
        exact .field le out.framed (Requirements.fieldChildren (n := valueBudget c n s) need) rest
      exact .binder le out.framed (Requirements.binderChild form need field method call) rest

theorem Framed.probes (seen : Framed c e)
    (hc : Check.checkModel g m true = .ok c.st) (selected : BodyLimits.roots c.st = .ok rs)
    (registry : BodyStmt.Guard.Registry c.st) (ready : c.unit < c.st.units.size ∧ c.st.opaqueTys = [])
    (path : ChildPath i (.job c n (.value e)) j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    ProbeEnd c i j leaf err := by
  suffices follow : ∀ {t e n}, Framed c e → ChildPath t (.job c n (.value e)) j leaf →
      t ≤ i → ProbeEnd c i j leaf err from follow seen path (Nat.le_refl _)
  clear seen path
  intro t x fuel input trail limit
  induction t using Nat.strongRecOn generalizing x fuel with
  | ind t ih =>
    cases input.calls hc selected registry ready trail gap bad with
    | callee lt target rest => exact .callee (Nat.lt_of_lt_of_le lt limit) target rest
    | method hit atSite lookup =>
      exact .lookup hit atSite (by rintro ⟨_,_,h⟩; contradiction) lookup
    | @other _ _ y le out literal method call =>
      obtain ⟨tag,pos⟩ := y
      have ok := out.framed.recording registry ready
      by_cases named : ∃ x args, tag = .call x args
      · obtain ⟨_,_,rfl⟩ := named
        rcases out.framed.predicatePath ok.rootSlot selected (call rfl) out.path gap with
          ⟨_,_,_,lt,hit,tail⟩ | ⟨_,_,lt,target,tail⟩
        · have smaller := Nat.lt_of_lt_of_le lt le
          exact ih _ smaller hit tail (Nat.le_trans (Nat.le_of_lt smaller) limit)
        exact .callee (Nat.lt_of_lt_of_le lt (Nat.le_trans le limit)) target tail
      exact remaining out literal method named ok hc (Nat.le_trans le limit) gap bad

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
