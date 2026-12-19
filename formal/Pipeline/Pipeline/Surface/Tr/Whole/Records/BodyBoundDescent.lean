import Pipeline.Surface.Tr.Whole.Records.BodyBoundGeneric

/-! F0019, #440. Follow a first insertion through the type checker to
the range responsible for it. A declaration lookup changes the source
file. The endpoint expression may itself have forced a type check. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface BodyHistory BodyHistory.Slots
open NamedDispatch NamedDispatch.HeaderName
open _root_.Surface.Check (St BoundPayload)

namespace BoundOrigin
variable {g : Graph} {m : String} {st s t : St} {w : History g m st}
  {d : Nat} {te : TypeExpr} {ty : Check.Ty} {key : String} {value : BoundPayload}

/-- Retain the original type if no declaration was followed. Otherwise
the last lookup identifies a new enclosing type and home unit. -/
def Enclosing (st : St) (home : Nat) (root : TypeExpr) (u : Nat) (x : TypeExpr) : Prop :=
  (u = home ∧ x = root) ∨ DeclarationType st u x

def RangeOrigin (st s : St) (root : TypeExpr) (d : Nat) (key : String)
    (value : BoundPayload) : Prop :=
  ∃ outer lo hi inc loc n b z v,
    Enclosing st s.cur root b.cur outer ∧ Nested (.mk (.range lo hi inc) loc) outer ∧
    n ≤ d ∧ TypeScope st b ∧ b.consts = s.consts ∧
    (Check.tyAt n (.mk (.range lo hi inc) loc)).run b = .ok (v,z) ∧ Inserted key value b z

theorem RangeOrigin.via {a : St} {inner : TypeExpr} {n : Nat}
    (found : RangeOrigin st a inner n key value) (decl : DeclarationType st a.cur inner)
    (earlier : a.consts = s.consts) (smaller : n ≤ d) :
    RangeOrigin st s te d key value := by
  obtain ⟨outer,lo,hi,inc,loc,i,b,z,v,src,path,le,scope,same,run,hit⟩ := found
  refine ⟨outer,lo,hi,inc,loc,i,b,z,v,.inr ?_,path,Nat.le_trans le smaller,
    scope,same.trans earlier,run,hit⟩
  rcases src with ⟨unit,rfl⟩ | prev
  · rwa [unit]
  · exact prev

/-- Each lookup restarts at a strictly smaller checker depth, even
when an alias target contains another generic application. -/
theorem Inserted.rangeOrigin (hit : Inserted key value s t) (p : Phases w)
    (scope : TypeScope st s) (run : (Check.tyAt d te).run s = .ok (ty,t)) :
    RangeOrigin st s te d key value := by
  induction d using Nat.strongRecOn generalizing s t te ty with
  | ind d ih =>
    obtain ⟨x,n,b,z,v,path,le,pre,checked,new,stop,_⟩ := hit.nested run
    have here := scope.advance pre
    cases stop with
    | range =>
      exact ⟨te,_,_,_,_,n,b,z,v,.inl ⟨pre.cur,rfl⟩,path,le,here,pre.constants,checked,new⟩
    | alias smaller write =>
      obtain ⟨_,_,_,_,_,_,decl,_,check,inserted⟩ := write.source p here.names
      have lt := Nat.lt_of_lt_of_le smaller le
      have child := ih _ lt inserted ⟨here.names,here.types,here.structs⟩ check
      exact child.via decl pre.constants (Nat.le_of_lt lt)
    | @inst _ depth a name tys sp u smaller prior inst write =>
      cases depth with
      | zero => rw [Check.instTysAt] at inst; contradiction
      | succ j =>
        obtain ⟨_,body⟩ := write.instantiation inst
        obtain ⟨home,inner,y,q,r,decl,cur,nested,eq,check,inserted⟩ :=
          body.locate p (here.advance prior)
        have lt : j < d := by omega
        have child := ih j lt inserted nested check
        exact child.via (cur.symm ▸ decl) (eq.trans (prior.constants.trans pre.constants)) (Nat.le_of_lt lt)

/-- The first write can occur before the endpoint itself is stored.
Keep the actual smaller expression visit in that case. -/
inductive EndpointOrigin (st s : St) (d : Nat) (key : String) (value : BoundPayload)
    (x : Expr) : Prop where
  | direct {adj} (same : value = Check.boundPayload x s.cur adj) :
      EndpointOrigin st s d key value x
  | nested {n a v} (lt : n < d) (scope : TypeScope st s)
      (run : (Check.exprAt n x (some .int)).run (boundStart s) = .ok (v,a))
      (hit : Inserted key value (boundStart s) a) : EndpointOrigin st s d key value x

theorem Inserted.side {n x adj k} (hit : Inserted key value s t) (scope : TypeScope st s)
    (run : (Check.boundConstAt (n+1) x adj).run s = .ok (k,t)) (lt : n < d) :
    EndpointOrigin st s d key value x := by
  obtain ⟨v,a,_,expr,_,_,first⟩ := hit.endpoint run
  rcases first with nested | ⟨_,_,same⟩
  · exact .nested lt scope expr nested
  · exact .direct same

theorem RangeOrigin.endpoint (origin : RangeOrigin st s te d key value) :
    ∃ outer lo hi inc loc b x, Enclosing st s.cur te b.cur outer ∧
      Nested (.mk (.range lo hi inc) loc) outer ∧ (x = lo ∨ x = hi) ∧
      b.consts = s.consts ∧ EndpointOrigin st b d key value x := by
  obtain ⟨outer,lo,hi,inc,loc,n,b,z,v,src,path,le,scope,eq,run,hit⟩ := origin
  obtain ⟨i,mid,l,r,depth,_,left,right,written⟩ := hit.range run
  have lt : i < d := by omega
  rcases written with lower | upper
  · exact ⟨outer,lo,hi,inc,loc,b,lo,src,path,.inl rfl,eq,lower.side scope left lt⟩
  have pre := ((Pass.step _).boundConstAt _ _).progress (b := true) left
  exact ⟨outer,lo,hi,inc,loc,mid,hi,by rw [pre.cur]; exact src,path,.inr rfl,
    pre.constants.trans eq,upper.side (scope.advance pre) right lt⟩

variable {err : BodyLimits.Problem}

abbrev OutsideName (err : BodyLimits.Problem) (u : Nat) (x : Expr) :=
  Good ((ordinaryName err.unit err.span).home u) x

theorem RangeOrigin.exclusion (origin : RangeOrigin st s te d key value)
    (outside : OutsideDispatch w err)
    (good : Good ((ordinaryName err.unit err.span).home s.cur) te) :
    OutsideName err value.2.1 value.1 ∨
      ∃ n b a x v, n < d ∧ TypeScope st b ∧ b.consts = s.consts ∧ OutsideName err b.cur x ∧
        (Check.exprAt n x (some .int)).run b = .ok (v,a) ∧ Inserted key value b a := by
  obtain ⟨outer,lo,hi,inc,loc,b,x,src,path,side,eq,writer⟩ := origin.endpoint
  have root : Good ((ordinaryName err.unit err.span).home b.cur) outer := by
    rcases src with ⟨unit,rfl⟩ | decl
    · rwa [unit]
    · exact outside.declaration decl
  have ok : OutsideName err b.cur x := by
    have pair := (nestedGood path root).trange
    rcases side with rfl | rfl
    · exact pair.1
    · exact pair.2
  cases writer with
  | @direct adj same =>
    left
    rw [same]
    have home : (Check.boundPayload x b.cur adj).2.1 = b.cur := by
      unfold Check.boundPayload
      split <;> first | rfl | split <;> rfl
    rw [home]
    exact endpointGood ok
  | nested lt scope run hit =>
    exact .inr ⟨_,boundStart b,_,x,_,lt,⟨scope.names,scope.types,scope.structs⟩,eq,ok,run,hit⟩

open BodyLimits.Occurrence in
theorem chargedName {e : Expr}
    (cost : ∀ n, ByRole.Cost err.span (visit n (.expr e)) 1 .resolution) :
    ¬ OutsideName err err.unit e := by
  rintro (hole | clear)
  · obtain ⟨kind,sp⟩ := e
    change kind = .hole at hole
    subst kind
    have bad := cost 1 [] [(.expression,sp.lo,sp.hi)] rfl
    exact Nat.not_succ_le_zero _ bad
  · obtain ⟨n,a,b,run,eq⟩ := clear ⟨rfl,rfl⟩
    have bad := cost _ a b run
    change b.count (ByRole.pin err.span .resolution) = a.count (ByRole.pin err.span .resolution) at eq
    exact Nat.not_succ_le_self _ (eq ▸ bad)

/-- An assignment or a nested endpoint can force another declaration
before producing a value. This is the expression interval still to
inspect, with the constant table of the same checker history. -/
def ExpressionWrite (st : St) (err : BodyLimits.Problem) (key : String) (value : BoundPayload)
    (limit : Nat) : Prop :=
  ∃ n b a x want v, n ≤ limit ∧ TypeScope st b ∧ st.consts = b.consts ∧ OutsideName err b.cur x ∧
    (Check.exprAt n x want).run b = .ok (v,a) ∧ Inserted key value b a

theorem Inserted.expressionWrite (hit : Inserted key value s t) (p : Phases w)
    (scope : TypeScope st s) (consts : st.consts = s.consts)
    (run : (Check.tyAt d te).run s = .ok (ty,t)) (outside : OutsideDispatch w err)
    (good : Good ((ordinaryName err.unit err.span).home s.cur) te)
    (used : ¬ OutsideName err value.2.1 value.1) :
    ExpressionWrite st err key value (d-1) := by
  rcases (hit.rangeOrigin p scope run).exclusion outside good with away |
      ⟨n,b,a,x,v,lt,env,eq,clear,expr,write⟩
  · exact (used away).elim
  exact ⟨n,b,a,x,_,v,by omega,env,consts.trans eq.symm,clear,expr,write⟩

theorem constantWrite {a b : St} (p : Phases w)
    (start : ConstantRows.headers.run (BodyEntry.recordingStart st) = .ok ((),a))
    (types : ConstantRows.Visits ConstantRows.checkType a a.constOrder b)
    (values : ConstantRows.Visits ConstantRows.checkValue b a.constOrder p.declared)
    (write : ConstantAt ConstantRows.checkType a b a.constOrder key value ∨
      ConstantAt ConstantRows.checkValue b p.declared a.constOrder key value)
    (outside : OutsideDispatch w err) (used : ¬ OutsideName err value.2.1 value.1) :
    ExpressionWrite st err key value checkDepth := by
  rcases write with decl | assign
  · obtain ⟨k,_,row,y,z,ty,_,src,later,env,_,run,hit⟩ := constantTypeVisit p values decl
    have scope : TypeScope st (constantStart y k row) := ⟨env.names,later.generic,env.generic⟩
    obtain ⟨n,_,_,_,_,_,le,rest⟩ :=
      hit.expressionWrite p scope later.constants run outside (outside.declaration src) used
    exact ⟨n,_,_,_,_,_,Nat.le_trans le (by omega),rest⟩
  obtain ⟨k,row,x,found,assigned,_,_,v,hit⟩ := assignment p start types assign
  have check := ((Pass.step checkDepth).exprAt _ _).progress (b := true) v.run
  have suffix := v.suffixChecks.progress ConstantRows.valueSafe
  have jobs := (Pass.direct p.calls).effect.toEffect.env.trans (Pass.logs p).1.env
  have later := (Pass.intervals p).total
  exact ⟨checkDepth,_,_,x,_,v.result,Nat.le_refl _,
    ⟨jobs.names.trans ((suffix.names rfl).1.trans (check.names rfl).1),
      later.generic.trans ((suffix.tables rfl).generic.trans (check.tables rfl).generic),
      jobs.generic.trans ((suffix.names rfl).2.trans (check.names rfl).2)⟩,
    later.constants.trans (suffix.constants.trans check.constants),
    outside.assignment found assigned,v.run,hit⟩

end BoundOrigin

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
