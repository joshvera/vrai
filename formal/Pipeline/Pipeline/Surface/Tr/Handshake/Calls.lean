import Pipeline.Surface.Tr.Handshake.Actions

/-! Resolve each checked method key before inlining. The proof of the
guarded body works in the fresh context chosen by inlineA. -/

namespace Pipeline.Surface.Tr.Handshake
open _root_.Surface TypedTLA
open RangeState (ident)

def nextCx (st : Check.St) : Cx :=
  { st, unit := 0, key := "State::next", fn := "next", stack := ["next"], self := some "self" }

variable {st : Check.St} {key : String} {f : SFn} {i : Port} {a : StepSite}

private theorem inlineStep {recv outer : Span} (sp : Span) (h : Reads st)
    (d : ActionDecl st key f) (fresh : (nextCx st).stack.contains key = false)
    (shape : f.selfParam = some ⟨.move,recv⟩) (params : f.params = [])
    (body : f.body = .mk [.require (a.guard i) a.stmt] (a.body i) outer) (r : StepReads st a) :
    inlineA 996 .empty Env (nextCx st) _ (Alg.act .empty S) key
      (some (.mk .selfValue sp)) [] (Out.top S) = .ok i.action := by
  let cx := nextCx st
  have get : actionOf cx key = .ok (f,0,[.def_ 0],.def_ 0) := by
    simp only [actionOf,cx,nextCx,d.decl,d.sig]; rfl
  have lay : cx.lay (.def_ 0) = .ok S := by rw [Cx.lay]; erw [h.toLayout.lay]; rfl
  have read := receiver (k := 994) (cx := cx) h.toLayout rfl sp
  have dest : natDest (.def_ 0) = .ok false := rfl
  have ops : cx.st.fxOps = [] := h.ops
  change inlineA 996 .empty Env cx _ (Alg.act .empty S) key
    (some (.mk .selfValue sp)) [] (Out.top S) = _
  rw [inlineA.eq_def]
  simp only [get,Bind.bind,Except.bind,ops,List.mapM_cons,List.mapM_nil,lay]
  simp only [show cx.stack.contains key = false from fresh,body,shape,dest,read,
    List.lookup_nil,Option.isSome_none,Bool.false_eq_true,↓reduceIte,pure,Except.pure]
  simp only [here,params,List.drop_succ_cons,List.drop_zero]
  rw [bindParamsA.eq_def]
  apply stepBlock (k := 978)
  · exact h.toLayout
  · rfl
  · rfl
  · exact r

private theorem methodCall {recv outer : Span} (name : String) (s m call : Span)
    (h : Reads st) (d : ActionDecl st key f) (kind : f.kind = .action)
    (res : st.resAt.get? (0,m.lo,m.hi) = some (.fn key))
    (fresh : (nextCx st).stack.contains key = false)
    (shape : f.selfParam = some ⟨.move,recv⟩) (params : f.params = [])
    (body : f.body = .mk [.require (a.guard i) a.stmt] (a.body i) outer) (r : StepReads st a) :
    trA 997 .empty Env (nextCx st) _ (Alg.act .empty S) (Out.top S) (invoke name s m call) =
      .ok i.action := by
  have keyHit := Layout.res (cx := nextCx st) (s := m) (r := .fn key) h.toLayout rfl res
  have hit : calledAction (nextCx st) (invoke name s m call) =
      some (key,some (.mk .selfValue s),[]) := by
    have decl : (nextCx st).st.fnDefs.get? key = some (f,0) := d.decl
    simp only [calledAction,invoke,ident,keyHit,decl,kind]; rfl
  unfold invoke at hit ⊢
  simp only [trA,hit]
  exact inlineStep s h d fresh shape params body r

theorem nextBlock (h : Reads st) :
    trBlockA 1000 .empty Env (nextCx st) _ (Alg.act .empty S) (Out.top S) [] nextBody =
      .ok nextT := by
  have first := methodCall (i := .p) (recv := ⟨648,652⟩) (outer := ⟨663,749⟩)
    "producer_step" ⟨926,930⟩ ⟨931,944⟩ ⟨926,946⟩ h h.prod rfl h.first rfl rfl rfl rfl h.produce
  have second := methodCall (i := .c) (recv := ⟨776,780⟩) (outer := ⟨791,877⟩)
    "consumer_step" ⟨948,952⟩ ⟨953,966⟩ ⟨948,968⟩ h h.cons rfl h.second rfl rfl rfl rfl h.consume
  rw [trBlockA.eq_def]
  change trA 999 .empty Env (nextCx st) _ (Alg.act .empty S) (Out.top S) nextBody = _
  unfold nextBody
  rw [trA.eq_def]
  change trAny 998 .empty Env (nextCx st) _ (Alg.act .empty S) (Out.top S) []
    (.arms [prodCall,consCall]) = _
  rw [trAny.eq_def]
  simp only [List.mapM_cons,List.mapM_nil,prodCall,consCall,first,second]
  rfl

end Pipeline.Surface.Tr.Handshake
