import Pipeline.Surface.Tr.Whole.Records.BodyExprOperands

/-! F0019, #440. Selected expression positions and their target scopes. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyEntry (Entry Requested Scope)
open BodyHistory (bindRun scopeRun)
open BodyStmt (RootLookup)

variable {st b u : St} {rs : BodyLimits.RequestRoots st} {g : Graph} {model : String}
  {r : BodyLimits.Root} {step : Bool} {c : Cx} {Γ : TyEnv} {d fuel : Nat}
  {x : SExpr} {w : Option Check.Ty}

/-- The indices give the depth of exprAt and the fuel of tr. No
expression check or result is an input to a root position. -/
inductive RootSite (rs : BodyLimits.RequestRoots st) (r : BodyLimits.Root) (b : St) :
    Bool → Nat → St → SExpr → Option Check.Ty → Nat → Prop where
  | predicate {x s} (body : r.fn.body = .mk [] x s) :
      RootSite rs r b false (checkDepth-1) b x (some .bool) 998
  | returned {u x s} (body : r.fn.body = .mk [] x s) (form : Ordinary x)
      (probe : (Check.actionCallAt (checkDepth-2) x).run b = .ok (none,u)) :
      RootSite rs r b true (checkDepth-2) u x (some rs.state) 998
  | guard {x s rest tail t} (body : r.fn.body = .mk (.require x s :: rest) tail t) :
      RootSite rs r b true (checkDepth-2) b x (some .bool) 998
  | firstLet {x p s rest tail t} (body : r.fn.body = .mk (.let_ p none x s :: rest) tail t) :
      RootSite rs r b false (checkDepth-1) b x none 997

private theorem rootSuffix (entry : Entry rs step r b c (.graph g model)) {ss e s}
    (body : r.fn.body = .mk ss e s) :
    ∃ a v, BodyStmt.Suffixes (checkDepth-1) (if step then rs.state else .bool) e a step v b ss := by
  obtain ⟨start,finish,_,_,_,_,_,entered,run⟩ := entry.block
  cases step with
  | false =>
    obtain ⟨v,h,_⟩ := run
    rw [body,Check.block,show checkDepth = (checkDepth-1)+1 from rfl,BodyStmt.blockRun] at h
    obtain ⟨_,_,first,loop,_⟩ := scopeRun h
    rw [entered] at first
    cases first
    obtain ⟨_,_,values,_⟩ := bindRun loop
    exact ⟨_,_,BodyStmt.valueSuffixes values⟩
  | true =>
    change (Check.stepBlock r.fn.body rs.state).run start = .ok ((),finish) at run
    rw [body,Check.stepBlock,show checkDepth = (checkDepth-1)+1 from rfl,BodyStmt.stepBlockRun] at run
    obtain ⟨_,_,first,loop,_⟩ := scopeRun run
    rw [entered] at first
    cases first
    exact ⟨_,_,BodyStmt.actionSuffixes loop⟩

theorem rootTrace (entry : Entry rs step r b c (.graph g model))
    (pos : RootSite rs r b step d u x w fuel) :
    ∃ v a, Traced d u x w v a := by
  cases pos with
  | predicate body =>
    obtain ⟨_,_,suffix⟩ := rootSuffix entry body
    cases suffix with
    | value run => exact ⟨_,_,traceExpr run⟩
  | returned body form probe =>
    obtain ⟨_,_,suffix⟩ := rootSuffix entry body
    cases suffix with
    | action run =>
      rcases stepValue (d := checkDepth-2) run form with ⟨_,_,h⟩ | ⟨_,_,h,checked⟩
      · rw [probe] at h; cases h
      · rw [probe] at h; cases h; exact ⟨_,_,checked⟩
  | @guard x sp _ _ _ body =>
    obtain ⟨_,_,suffix⟩ := rootSuffix entry body
    cases suffix with
    | cons head =>
      obtain ⟨_,test⟩ := BodyStmt.guardRun (sp := sp) (d := checkDepth-2) head
      exact ⟨_,_,traceExpr test⟩
  | @firstLet x _ sp _ _ _ body =>
    obtain ⟨_,_,suffix⟩ := rootSuffix entry body
    cases suffix with
    | cons head =>
      obtain ⟨_,_,⟨_,_,_,ann,run,_⟩⟩ := BodyStmt.rhsRun (sp := sp) head
      cases ann
      exact ⟨_,_,traceExpr run⟩

structure Frame (st b : St) (Γ : TyEnv) (c : Cx) : Prop where
  scope : Scope b Γ c
  finalState : c.st = st
  unit : b.cur = c.unit
  owner : b.within = some c.key
  recording : b.record = true
  ordinary : b.staticOnly = false

/-- Additional declaration and mode facts needed at the selected visit.
No scope, expression check, or translation is an input. -/
structure RootFacts (h : BodyHistory.History g model st) (rs : BodyLimits.RequestRoots st)
    (step : Bool) (r : BodyLimits.Root) : Prop extends RootLookup h rs step r where
  flags : ∀ i p, BodyHistory.At h i p → p.key = r.key →
    p.start.record = true ∧ p.start.staticOnly = false
  init : ∀ i p, BodyHistory.At h i p → p.key = r.key →
    st.callables.get? r.key = some (.action [] rs.state) →
    p.sig.params = [] ∧ p.item.selfParam = none
  named : ∀ i p, BodyHistory.At h i p → p.key = r.key →
    (step = false ∨ st.callables.get? r.key = some (.action [rs.state] rs.state)) →
    p.item.selfParam = none → p.sig.params = [rs.state] ∧ p.item.params.length = 1

theorem entryFrame {h : BodyHistory.History g model st} {σ : Ty}
    (facts : RootFacts h rs step r)
    (entry : Entry rs step r b c (.graph g model))
    (layout : Front.lay st Front.layDepth rs.state = some σ)
    (bound : step = false ∨ st.callables.get? r.key = some (.action [rs.state] rs.state) →
      Γ "self" = some σ) : Frame st b Γ c := by
  obtain ⟨i,p,picked,visit,key⟩ := BodyHistory.pickRun h facts.hit
  obtain ⟨item,unit,_,_,receiver⟩ := facts.agree i p visit key
  obtain ⟨recording,ordinary⟩ := facts.flags i p visit key
  obtain ⟨start,_,committed,_,owner,_,_,entered,_⟩ := entry.block
  have eq := committed.atEntry
  rw [BodyEntry.entryAt,BodyEntry.Recording.input,h.input,BodyHistory.okBind,
    picked,BodyHistory.okBind] at eq
  cases eq
  have checked : b.cur = r.unit ∧ b.within = some r.key ∧ b.record = true ∧ b.staticOnly = false := by
    cases entered
    exact ⟨unit,owner,recording,ordinary⟩
  obtain ⟨cur,own,recFlag,stat⟩ := checked
  have state (mode : step = false ∨ st.callables.get? r.key = some (.action [rs.state] rs.state))
      (cx : c = (Cx.forCall st r.unit r.key r.fn.name.text).bindState r.fn) : Frame st b Γ c := by
    have named := facts.named i p visit key mode
    have args : p.sig.params = [rs.state] := by
      cases recv : p.item.selfParam with
      | none => exact (named recv).1
      | some _ => exact receiver (by rw [recv]; rfl)
    have scope := BodyEntry.stateScope visit args (fun miss => (named miss).2)
      entered layout (bound mode) r.unit
    rw [key,item] at scope
    subst c
    refine ⟨scope,?_,?_,?_,recFlag,stat⟩ <;>
      unfold Cx.bindState <;> split <;> first | rfl | exact cur | exact own
  have req := entry.requested
  cases step with
  | false => exact state (.inl rfl) req.2
  | true =>
    rcases req with ⟨_,init,cx⟩ | ⟨_,next,cx⟩
    · obtain ⟨args,self⟩ := facts.init i p visit key init
      have scope := BodyEntry.initScope (Γ := Γ) visit args self entered r.unit
      rw [key,item] at scope
      subst c
      exact ⟨scope,rfl,cur,own,recFlag,stat⟩
    · exact state (.inr next) cx

/-- A negative probe need only preserve the scope and its owner. It
may have changed caches and other fields of the recording state. -/
def Preserves (a z : St) : Prop :=
  z.body = a.body ∧ z.cur = a.cur ∧ z.within = a.within ∧
    z.record = a.record ∧ z.staticOnly = a.staticOnly

theorem Frame.transport (frame : Frame st b Γ c) (keep : Preserves b u) : Frame st u Γ c := by
  obtain ⟨body,unit,owner,recFlag,stat⟩ := keep
  refine ⟨?_,frame.finalState,unit.trans frame.unit,owner.trans frame.owner,
    recFlag.trans frame.recording,stat.trans frame.ordinary⟩
  constructor
  · rw [body]; exact frame.scope.receiver
  · rw [body]; exact frame.scope.visible

/-- A path starts in an actual recording, with the very graph that
supplies the selected entry. Child edges retain the parent occurrence. -/
inductive ValuePath (rs : BodyLimits.RequestRoots st) (c : Cx) :
    Nat → St → SExpr → Option Check.Ty → Nat → Prop where
  | root {g m step r b d u x w fuel}
      (checked : Check.checkModel g m true = .ok st)
      (entry : Entry rs step r b c (.graph g m))
      (pos : RootSite rs r b step d u x w fuel) :
      ValuePath rs c d u x w fuel
  | endpoint {i b w n lo hi incl s u x}
      (parent : ValuePath rs c (i+3) b (.mk (.range lo hi incl) s) w n)
      (plain : c.wantAtRec c.unit s = none)
      (child : (x = lo ∧ u = b) ∨
        (x = hi ∧ ∃ a, (Check.exprAt i lo (some .int)).run b = .ok (a,u))) :
      ValuePath rs c i u x (some .int) (n-2)
  | negated {i b w n e s}
      (parent : ValuePath rs c (i+3) b (.mk (.unary .not e) s) w n)
      (plain : c.wantAtRec c.unit s = none) :
      ValuePath rs c i b e none (n-2)
  | logicLeft {i j b w n l r s op a}
      (parent : ValuePath rs c (i+4) b (.mk (.binary op l r) s) w n)
      (logical : Logical op) (plain : c.wantAtRec c.unit s = none)
      (left : Spine op i j b l a) :
      ValuePath rs c j b l (some .bool) (n-3)
  | logicRight {i j b w n l r s op a}
      (parent : ValuePath rs c (i+4) b (.mk (.binary op l r) s) w n)
      (logical : Logical op) (plain : c.wantAtRec c.unit s = none)
      (left : Spine op i j b l a) :
      ValuePath rs c i a r (some .bool) (n-3)

/-- The local projection of #440 Reached and At. Trace is recovered
from the checker. Frame describes the corresponding target bindings. -/
structure ExprReached (rs : BodyLimits.RequestRoots st) (d : Nat) (b : St) (x : SExpr)
    (w : Option Check.Ty) (raw : V) (mid : St) (result : V) (out : St)
    (fuel : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (τ : Ty) : Prop
    extends Trace d b x w raw mid result out, Frame st b Γ c where
  selected : BodyLimits.roots st = .ok rs
  scan : BodyLimits.scan st = .ok ()
  path : ValuePath rs c (d+2) b x w fuel
  functions : Φ = FnTyEnv.empty
  site : BodyLimits.site c x.sp = .ok ()
  layout : Front.lay st Front.layDepth result.ty = some τ

/-- The selected-root projection of checkedExpressions. Neither the
expression result nor its checker run, receiver or scope is assumed.
The site and result layout are the target side of the induction. -/
theorem checkedReached (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (scan : BodyLimits.scan st = .ok ()) :
    ∃ h : BodyHistory.History g model st, ∀ {step r c} {Γ : TyEnv} {σ},
      Requested rs step r c → RootFacts h rs step r →
      Front.lay st Front.layDepth rs.state = some σ →
      (step = false ∨ st.callables.get? r.key = some (.action [rs.state] rs.state) →
        Γ "self" = some σ) →
      ∃ b, Entry rs step r b c (.graph g model) ∧ Frame st b Γ c ∧
        ∀ {d u x w fuel}, RootSite rs r b step d u x w fuel →
        ∃ i raw mid v a, d = i+2 ∧ Trace i u x w raw mid v a ∧
          (∀ τ, BodyLimits.site c x.sp = .ok () →
            Front.lay st Front.layDepth v.ty = some τ →
            (step = true → Ordinary x →
              (Check.actionCallAt (checkDepth-2) x).run b = .ok (none,u) → Preserves b u) →
            ExprReached rs i u x w raw mid v a fuel FnTyEnv.empty Γ c τ) := by
  obtain ⟨h,roots⟩ := BodyStmt.checkedRoot hc
  refine ⟨h,?_⟩
  intro step r c Γ σ request facts layout bound
  obtain ⟨b,entry,_⟩ := roots request facts.toRootLookup
  have frame := entryFrame facts entry layout bound
  refine ⟨b,entry,frame,?_⟩
  intro d u x w fuel pos
  obtain ⟨v,a,i,raw,mid,rfl,trace⟩ := rootTrace entry pos
  refine ⟨i,raw,mid,v,a,rfl,trace,?_⟩
  intro τ site result probe
  refine ⟨trace,?_,selected,scan,.root hc entry pos,rfl,site,result⟩
  generalize i + 2 = n at pos
  cases pos with
  | returned _ form miss => exact frame.transport (probe rfl form miss)
  | predicate | guard | firstLet => exact frame

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
