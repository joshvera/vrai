import Pipeline.Surface.Tr.Whole.Lock.Match

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Lock
open _root_.Surface TypedTLA
open Witness (ident path ty)
open Threads (domain)

variable {st : Check.St} {k : Nat}

def argument : Tm .empty Choice .int := ⟨.var "next.p",.var rfl⟩
def called := Ta.letAct "State::step.p" argument stepAct
def nextAct := Ta.oneOf "next.p" domain called

theorem Sites.dispatch (h : Sites st) :
    trBlockA (k+16) .empty Step (own st) _ (Alg.act .empty State) (Out.top State) []
      (Lock.dispatch free) = .ok stepAct := by
  rw [trBlockA.eq_def]
  change trA (k+15) .empty Step (own st) _ (Alg.act .empty State) (Out.top State) _ = _
  rw [trA.eq_def]; exact h.matchStep (k := k)

theorem Sites.callStep (h : Sites st) :
    trA (k+20) .empty Choice (caller st) _ (Alg.act .empty State) (Out.top State) stepCall =
      .ok called := by
  let c := caller st
  have sc : Scope c Choice := ⟨h,rfl,rfl,rfl⟩
  let alg := Alg.act .empty State
  let out := Out.top (Φ := .empty) State
  have call : calledAction c stepCall = some ("State::step",some (recv 971),[.mk none (Lock.localVar "p" 981)]) := by
    rw [stepCall,calledAction]
    erw [sc.sites.lookup (i := 976) (j := 980) (r := some (.fn "State::step")) rfl]
    simp only [sc.sites.stepDef]; rfl
  have read : actionOf c "State::step" = .ok (step free,0,[.def_ 1,Proc],.def_ 1) := by
    rw [actionOf,sc.sites.stepDef]; simp only [sc.sites.stepSig]; rfl
  have layout : c.lay (.def_ 1) = .ok State := by rw [Cx.lay,sc.sites.lay]; rfl
  have arg : trDest (k+17) .empty Choice c Proc .int (Lock.localVar "p" 981) = .ok argument := by
    rw [trDest,sc.sites.plain.want]
    change trAt (k+16) .empty Choice c .int (Lock.localVar "p" 981) = _
    rw [trAt.eq_def]
    change (do let a ← tr (k+15) .empty Choice c (Lock.localVar "p" 981); a.at .int "an expression") = _
    rw [sc.sites.localVar (x := 981) sc.unit rfl rfl (w := "next.p") rfl (Δ := Choice) rfl]; rfl
  rw [trA.eq_def]
  change (match calledAction c stepCall with
    | some (name,_,args) => inlineA (k+19) .empty Choice c _ alg name (some (recv 971)) args out
    | none => do out.k Choice (← tr (k+19) .empty Choice c stepCall)) = _
  rw [call]
  dsimp only
  rw [inlineA,read]
  simp only [step,Witness.receiver,show c.lay Proc = .ok .int from rfl,sc.sites.noOp,List.mapM_cons,List.mapM_nil,layout,Bind.bind,Except.bind,pure,Except.pure]
  have recvr := sc.receiver (k := k+17) 971
  erw [recvr]
  change bindParamsA (k+18) .empty Choice c
    { (own st) with locals := [] } _ alg [param 515] [Proc] [.int] [.mk none (Lock.localVar "p" 981)] out []
    (Lock.dispatch free) = _
  rw [bindParamsA.eq_def]
  dsimp only [param]
  erw [arg]
  change (do
    return Ta.letAct "State::step.p" argument
      (← bindParamsA (k+17) .empty Step c (own st) _ alg [] [] [] [] out [] (Lock.dispatch free))) = _
  rw [bindParamsA.eq_def]; dsimp only
  erw [h.dispatch (k := k)]; rfl

theorem Sites.nextBlock (h : Sites st) :
    trBlockA (k+25) .empty Env (nextRef.caller st) _ (Alg.act .empty State) (Out.top State) []
      choice = .ok nextAct := by
  let c := nextRef.caller st
  let alg := Alg.act .empty State
  let out := Out.top (Φ := .empty) State
  let block := _root_.Surface.AnyBody.block (.mk [] stepCall ⟨969,985⟩)
  have tail : trAny (k+22) .empty Choice (caller st) _ alg out [] block = .ok called := by
    rw [trAny.eq_def]
    change trBlockA (k+21) .empty Choice (caller st) _ alg out [] stepCall = _
    rw [trBlockA.eq_def]; exact h.callStep (k := k)
  have dom := Sites.binderDom (cx := c) (x := 961) (k := k+16) (Δ := Env) h (by decide) rfl
  rw [trBlockA.eq_def]
  change trA (k+24) .empty Env c _ alg out choice = _
  rw [trA.eq_def]
  change trAny (k+23) .empty Env c _ alg out [binder "p" 961] block = _
  rw [trAny.eq_def]; dsimp only [binder,mapsBinder]
  erw [dom]
  change (do return Ta.oneOf "next.p" domain (← trAny (k+22) .empty Choice (caller st) _ alg out [] block)) = _
  rw [tail]; rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.Lock
