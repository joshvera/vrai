import Pipeline.Surface.Tr.LiveClock.Reads

/-! Weak fairness must translate successfully, with the same action as
the model's successor. An empty fallback cannot satisfy this result. -/

namespace Pipeline.Surface.Tr.LiveClock
open _root_.Surface TypedTLA RangeState RangeState.Clock

def fairCx (st : Check.St) : Cx := { st, unit := 0, fn := "fair", self := some "self" }
def inner (st : Check.St) : Cx :=
  { st, unit := 0, fn := "State::next", key := "State::next", self := some "self",
    stack := ["State::next","next"] }

variable {st : Check.St}

-- This body binds no locals. The caller can choose a fresh scope and
-- reserve live names without changing the translated successor.
private theorem fairBodyIn (cx : Cx) (h : Reads cx.st) (u : cx.unit = 0)
    (self : cx.self = some "self") :
    trBlockA 998 .empty Γ cx _ (Alg.act .empty .int) (Out.top .int) []
      (plan.next.expr bounds) = .ok plan.successor := by
  let t := plan.next
  have dest : trDest 994 .empty Γ cx bounds.range .int (t.body bounds) = .ok (tick bounds) := by
    have term : tr 992 .empty Γ cx (t.body bounds) = .ok ⟨.int,tick bounds⟩ :=
      updateTerm (env := Γ) (k := 983) (cx := cx) h.layout u self rfl h.nextBody
    rw [trDest]
    simp only [h.layout.wantAt cx rfl,asInt term]
    rfl
  have built : trFields 995 .empty Γ cx [⟨bounds.field,bounds.range⟩] [.int]
      [(ident bounds.field t.field,some (t.body bounds))] none = .ok [⟨.int,tick bounds⟩] := by
    rw [trFields]
    simp only [List.zip_cons_cons,List.zip_nil_left,List.zipIdx_cons,List.zipIdx_nil,
      List.mapM_cons,List.mapM_nil,List.find?_cons,ident,beq_self_eq_true,dest]
    rfl
  have term := record (owner := t.owner) (cx := cx) h.layout u h.nextBody.record built
  rw [trBlockA.eq_def]
  change trA 997 .empty Γ cx _ (Alg.act .empty .int) (Out.top .int) (t.expr bounds) = _
  rw [trA.eq_def]
  change (do let v ← tr 996 .empty Γ cx (make bounds t.owner t.field t.record (some (t.body bounds)))
             (Out.top (Φ := .empty) .int).k Γ v) = _
  rw [term]; rfl

theorem fairBody (h : Reads st) :
    trBlockA 998 .empty Γ (inner st) _ (Alg.act .empty .int) (Out.top .int) []
      (plan.next.expr bounds) = .ok plan.successor :=
  fairBodyIn (inner st) h rfl rfl

theorem fairCall (h : Reads st) :
    inlineA 1000 .empty Γ (fairCx st) _ (Alg.act .empty .int) "State::next"
      (some (.mk .selfValue ⟨1733,1757⟩)) [] (Out.top .int) = .ok plan.successor := by
  let cx := fairCx st
  have get : actionOf cx "State::next" = .ok (plan.nextFn,0,[.def_ 0],.def_ 0) := by
    have fn : st.fnDefs.get? "State::next" = some (plan.nextFn,0) := h.move.decl
    simp only [actionOf,cx,fairCx,fn,h.action]; rfl
  have lay : cx.lay (.def_ 0) = .ok .int := by rw [Cx.lay]; erw [h.layout.lay]; rfl
  have recv : tr 999 .empty Γ cx (.mk .selfValue ⟨1733,1757⟩) = .ok ⟨.int,current⟩ := by
    rw [tr.eq_def]
    simp only [h.layout.wantAt cx rfl]; rfl
  change inlineA 1000 .empty Γ cx _ (Alg.act .empty .int) "State::next"
    (some (.mk .selfValue ⟨1733,1757⟩)) [] (Out.top .int) = _
  rw [inlineA.eq_def]
  have ops : cx.st.fxOps = [] := h.ops
  simp only [get,Bind.bind,Except.bind,ops,List.mapM_cons,List.mapM_nil,lay]
  have body : plan.nextFn.body = .mk [] (plan.next.expr bounds) plan.move.body := rfl
  have shape : plan.nextFn.selfParam = some ⟨.move,plan.recv⟩ := rfl
  have fresh : cx.stack.contains "State::next" = false := rfl
  have dest : natDest (.def_ 0) = .ok false := rfl
  simp only [fresh,body,shape,dest,recv,List.lookup_nil,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte,pure,Except.pure]
  simp only [current,show plan.nextFn.params = [] from rfl,List.drop_succ_cons,List.drop_zero]
  rw [bindParamsA.eq_def]
  exact fairBodyIn { inner st with fn := cx.freshScope "State::next", reserved := cx.live }
    h rfl rfl

def weak : TFair .empty Γ .int := ⟨false,plan.successor⟩

private theorem oneFair (h : Reads st) (k : Nat) :
    trFairIn (Steps.act .int) (k+1) Γ (fairCx st)
      (unaryCall "weakly_fair" ⟨1733,1744⟩ ⟨1733,1757⟩ (fairRef.expr bounds plan.nextFn)) =
      .ok [weak] := by
  have key : pathKey (fairCx st).st (fairCx st).unit
      ⟨[ident bounds.owner fairRef.owner,ident plan.nextFn.name.text fairRef.member],fairRef.ref⟩ =
      "State::next" := by
    rw [pathKey]
    erw [h.fair]
  unfold unaryCall varRef path
  rw [trFairIn.eq_def]
  simp only [Ref.expr,ident,Bind.bind,Except.bind,pure,Except.pure]
  erw [key,fairCall h]; rfl

theorem fairness (h : Reads st) :
    trFair .int 1000 Γ (fairCx st) (fairList "weakly_fair") = .ok [weak] := by
  unfold trFair fairList
  rw [trFairIn.eq_def]
  simp only [List.mapM_cons,List.mapM_nil,oneFair h 998]
  rfl

end Pipeline.Surface.Tr.LiveClock
