import Pipeline.Surface.Tr.TideFerry.Actions

/-! Both the method call in next and the model's fairness reference
inline the same checked action. The call sites have different fuel. -/

namespace Pipeline.Surface.Tr.TideFerry
open _root_.Surface TypedTLA
open RangeState (ident path)

def nextCx (st : Check.St) : Cx :=
  { st, unit := 0, key := "State::next", fn := "next", stack := ["next"], self := some "self" }
def fairCx (st : Check.St) : Cx := { st, unit := 0, fn := "fair", self := some "self" }

def Implements (st : Check.St) (key : String) (a : ActionAt Env) : Prop :=
  ∀ (cx : Cx), cx.st = st → cx.self = some "self" → cx.stack.contains key = false →
    ∀ (sp : Span) (k : Nat), inlineA (k+16) .empty Env cx _ (Alg.act .empty S) key
      (some (.mk .selfValue sp)) [] (Out.top S) = .ok a

variable {st : Check.St}

private theorem implementsAction {f : SFn} {key : String} {a : ActionAt Env}
    {recv outer : Span} {ss : List SStmt} {tail : SExpr}
    (h : Reads st) (d : ActionDecl st key f) (shape : f.selfParam = some ⟨.move,recv⟩)
    (params : f.params = []) (body : f.body = .mk ss tail outer)
    (hit : ∀ (cx : Cx), cx.st = st → cx.unit = 0 → cx.self = some "self" → ∀ k : Nat,
      trBlockA (k+14) .empty Env cx _ (Alg.act .empty S) (Out.top S) ss tail = .ok a) :
    Implements st key a := by
  intro cx eq self fresh sp k
  subst st
  have get : actionOf cx key = .ok (f,0,[.def_ 1],.def_ 1) := by
    simp only [actionOf,d.decl,d.sig]; rfl
  have lay : cx.lay (.def_ 1) = .ok S := by rw [Cx.lay,h.toLayout.stateType]; rfl
  have read := receiver (k := k+14) (cx := cx) h.toLayout self sp
  have dest : natDest (.def_ 1) = .ok false := rfl
  rw [inlineA.eq_def]
  simp only [get,Bind.bind,Except.bind,h.ops,List.mapM_cons,List.mapM_nil,lay]
  simp only [fresh,body,shape,dest,read,List.lookup_nil,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte,pure,Except.pure]
  simp only [here,params,List.drop_succ_cons,List.drop_zero]
  rw [bindParamsA.eq_def]
  apply hit <;> rfl

theorem turn (h : Reads st) : Implements st "State::turn" turnT :=
  implementsAction (recv := ⟨367,371⟩) (outer := ⟨382,501⟩)
    (ss := [.require canTurn ⟨392,421⟩]) (tail := turnBody) h h.turn rfl rfl rfl
    fun cx eq u self k => turnBlock (cx := cx) (k := k) (eq.symm ▸ h) u self

theorem sail (h : Reads st) : Implements st "State::sail" sailT :=
  implementsAction (recv := ⟨519,523⟩) (outer := ⟨534,609⟩)
    (ss := [.require canSail ⟨544,571⟩]) (tail := sailBody) h h.sail rfl rfl rfl
    fun cx eq u self k => sailBlock (cx := cx) (k := k) (eq.symm ▸ h) u self

private theorem methodCall {f : SFn} {key : String} {a : ActionAt Env}
    (name : String) (s m outer : Span) (h : Reads st) (d : ActionDecl st key f)
    (kind : f.kind = .action) (r : st.resAt.get? (0,m.lo,m.hi) = some (.fn key))
    (fresh : (nextCx st).stack.contains key = false) (hit : Implements st key a) :
    trA 997 .empty Env (nextCx st) _ (Alg.act .empty S) (Out.top S) (invoke name s m outer) =
      .ok a := by
  let cx := nextCx st
  have res := Layout.res (cx := cx) (s := m) (r := .fn key) h.toLayout rfl r
  have call : calledAction cx (invoke name s m outer) =
      some (key,some (.mk .selfValue s),[]) := by
    have decl : cx.st.fnDefs.get? key = some (f,0) := d.decl
    simp only [calledAction,invoke,ident,res,decl,kind]; rfl
  unfold invoke at call ⊢
  unfold cx at call
  simp only [trA,call]
  exact hit cx rfl rfl fresh s 980

theorem nextBlock (h : Reads st) :
    trBlockA 1000 .empty Env (nextCx st) _ (Alg.act .empty S) (Out.top S) [] nextBody =
      .ok nextT := by
  have first := methodCall "turn" ⟨650,654⟩ ⟨655,659⟩ ⟨650,661⟩ h h.turn rfl h.first rfl (turn h)
  have second := methodCall "sail" ⟨663,667⟩ ⟨668,672⟩ ⟨663,674⟩ h h.sail rfl h.second rfl (sail h)
  rw [trBlockA.eq_def]
  change trA 999 .empty Env (nextCx st) _ (Alg.act .empty S) (Out.top S) nextBody = _
  unfold nextBody
  rw [trA.eq_def]
  change trAny 998 .empty Env (nextCx st) _ (Alg.act .empty S) (Out.top S) []
    (.arms [turnCall,sailCall]) = _
  rw [trAny.eq_def]
  simp only [List.mapM_cons,List.mapM_nil,turnCall,sailCall,first,second]
  rfl

def weak : TFair .empty Env S := ⟨false,turnT⟩
def strong : TFair .empty Env S := ⟨true,sailT⟩

private theorem turnFairness (h : Reads st) (k : Nat) :
    trFairIn (Steps.act S) (k+1) Env (fairCx st) turnFair = .ok [weak] := by
  have key : pathKey st 0 ⟨[ident "State" ⟨907,912⟩,ident "turn" ⟨914,918⟩],⟨907,918⟩⟩ =
      "State::turn" := by rw [pathKey]; erw [h.weak]
  unfold turnFair unary path
  rw [trFairIn.eq_def]
  simp only [ref,ident,Bind.bind,Except.bind,pure,Except.pure]
  erw [key,turn h (fairCx st) rfl rfl rfl ⟨895,919⟩ 984]; rfl

private theorem sailFairness (h : Reads st) (k : Nat) :
    trFairIn (Steps.act S) (k+1) Env (fairCx st) (sailFair "strongly_fair") = .ok [strong] := by
  have key : pathKey st 0 ⟨[ident "State" ⟨935,940⟩,ident "sail" ⟨942,946⟩],⟨935,946⟩⟩ =
      "State::sail" := by rw [pathKey]; erw [h.strong]
  unfold sailFair unary path
  rw [trFairIn.eq_def]
  simp only [ref,ident,Bind.bind,Except.bind,pure,Except.pure]
  erw [key,sail h (fairCx st) rfl rfl rfl ⟨921,947⟩ 984]; rfl

theorem fairness (h : Reads st) :
    trFair S 1000 Env (fairCx st) (fairList "strongly_fair") = .ok [weak,strong] := by
  unfold trFair fairList
  rw [trFairIn.eq_def]
  simp only [List.mapM_cons,List.mapM_nil,turnFairness h 998,sailFairness h 998]
  rfl

end Pipeline.Surface.Tr.TideFerry
