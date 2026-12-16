import Pipeline.Surface.Tr.Whole.Records.ThreadUpdate

/-! One census instance, using the original spec and explicit deadlock flag. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Threads
open _root_.Surface TypedTLA
open Witness (ident path)
open Preservation

variable {st : Check.St} {k : Nat}

theorem Sites.write (h : Sites st) :
    trBlockA (k+12) .empty Body (inside st) _ (Alg.act .empty State) (Out.top State) [] changed =
      .ok (Ta.ret (Tm.pair updated added)) := by
  have layout := Tables.record (cx := inside st) h.toTables h.recordStep rfl
  have hit := Families.Records.update (gs := writes) (e := selfExpr) layout
    (h.self (k := k+7) ⟨572,576⟩) rfl
    (.cons (.explicit (x := ident "pc" 578) rfl (h.changeMap (k := k+1)))
      (.cons (.explicit (x := ident "counter" 607) rfl (h.increase (k := k))) .nil))
    (path "Self" 563) []
  rw [trBlockA.eq_def]
  change trA (k+11) .empty Body (inside st) _ (Alg.act .empty State) (Out.top State) changed = _
  rw [trA.eq_def]
  change (do let a ← tr (k+10) .empty Body (inside st) changed
             (Out.top (Φ := .empty) State).k Body a) = _
  rw [changed,hit]; rfl

def statements : List SStmt := [.require guardExpr ⟨522,550⟩]
def branch := _root_.Surface.AnyBody.block (.mk statements changed ⟨508,644⟩)

theorem Sites.step (h : Sites st) :
    trBlockA (k+17) .empty Env (stepCx st) _ (Alg.act .empty State) (Out.top State) [] choice =
      .ok nextAct := by
  let alg := Alg.act .empty State
  let out := Out.top (Φ := .empty) State
  have body : trBlockA (k+13) .empty Body (inside st) _ alg out statements changed =
      .ok (Ta.req allowed (Ta.ret (Tm.pair updated added))) := by
    rw [trBlockA.eq_def]
    change (do return Ta.req (← trAt (k+12) .empty Body (inside st) .bool guardExpr) (← trBlockA (k+12) .empty Body (inside st) _ alg out [] changed)) = _
    rw [h.test (k := k+2),h.write (k := k)]; rfl
  have tail : trAny (k+14) .empty Body (inside st) _ alg out [] branch =
      .ok (Ta.req allowed (Ta.ret (Tm.pair updated added))) := by
    rw [trAny.eq_def]; exact body
  have dom := Tables.binder (cx := stepCx st) (x := 498) (t := 501) (k := k+8) (Δ := Env)
    h.toTables h.stepPat rfl
  rw [trBlockA.eq_def]
  change trA (k+16) .empty Env (stepCx st) _ alg out choice = _
  rw [trA.eq_def]
  change trAny (k+15) .empty Env (stepCx st) _ alg out [thread 498 501] branch = _
  rw [trAny.eq_def]
  dsimp only [thread,mapsBinder]
  erw [dom]
  change (do return Ta.oneOf "next.t" domain (← trAny (k+14) .empty Body (inside st) _ alg out [] branch)) = _
  rw [tail]; rfl

def input (st : Check.St) (decl : StructItem) : Input :=
  ⟨st,0,1,decl,fields,State,initRef,nextRef,none,none,
    some ⟨⟨758,766⟩,⟨769,774⟩,⟨758,775⟩,false⟩⟩

def Evidence (p : Input) := p = input p.st p.record ∧ Sites p.st

def grammar : Grammar := ⟨Evidence,Evidence,Evidence,fun _ _ => False⟩

-- Keep the translator's fixed budget opaque while reducing the method wrapper.
private theorem initial (st : Check.St) (r : Whole2.Ref) (e : SExpr) (sp : Span)
    (body : r.decl.body = .mk [] e sp) :
    stepActOf st State r.resolved Closed false =
      trBlockA 1000 .empty Closed (r.cx st) _ (Alg.act .empty State) (Out.top State) [] e := by
  unfold stepActOf stepIn Whole2.Ref.resolved
  generalize (1000 : Nat) = fuel
  simp only [Bool.false_eq_true,↓reduceIte,pure,Except.pure,Bind.bind,Except.bind,body]
  rfl

private theorem transition (h : Sites st) :
    stepActOf st State nextRef.resolved Env true =
      trBlockA 1000 .empty Env (nextRef.caller st) _ (Alg.act .empty State) (Out.top State) [] choice := by
  have recvr : Receiver nextRef choice := ⟨⟨469,473⟩,⟨484,650⟩,rfl,rfl,rfl⟩
  have checked := recvr.checked h.plain
  obtain ⟨_,_,_,_,body⟩ := recvr
  rw [Whole2.Ref.resolved,ChoiceBridge.stepActOf_receiver_block _ _ checked body]

theorem sound : Sound grammar := by
  constructor
  · rintro p ⟨eq,h⟩
    rw [eq]
    refine ⟨some generated,?_,h.range⟩
    change stateOf p.st = .ok (.def_ 1,State)
    simp only [stateOf,h.state,h.lay]; rfl
  · rintro p ⟨eq,h⟩
    rw [eq]
    refine ⟨initAct,?_⟩
    change stepActOf p.st State initRef.resolved Closed false = _
    rw [initial _ initRef (.mk (.struct (path "State" 391) [] initWrites none) ⟨391,445⟩)
      ⟨381,451⟩ rfl]
    exact h.initBlock (k := 987)
  · rintro p ⟨eq,h⟩
    rw [eq]
    refine ⟨nextAct,?_⟩
    change stepActOf p.st State nextRef.resolved Env true = _
    rw [transition h]
    exact h.step (k := 983)
  · intro p r h; exact False.elim h

theorem admitted {g : _root_.Surface.Graph} {decl : StructItem}
    (v : Valid FromSpec g "two_threads" (input st decl)) (h : Sites st) :
    ∃ t, Front.run g "two_threads" = .ok st ∧ trFull st = .ok t ∧
      accept g "two_threads" = .ok t ∧ t.model.S = State ∧ t.model.M.Typed t.model.S ∧
      Retains (input st decl) t := by
  have evidence : Evidence (input st decl) := ⟨rfl,h⟩
  exact complete fromSpec sound v ⟨evidence,evidence,evidence,fun _ mem => nomatch mem⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.Threads
