import Pipeline.Surface.Tr.TideFerry.Terms

/-! The two guarded actions have different guards and successors. Their
bodies work at both call depths, inside next and as fairness requests. -/

namespace Pipeline.Surface.Tr.TideFerry
open _root_.Surface TypedTLA
open RangeState (ident lookupTy asBool)

variable {cx : Cx} {k : Nat}

theorem returnPhase {env : TyEnv} {e : SExpr} {v : Term env S} {sp : Span}
    (owner f : Span) (h : Layout cx.st) (u : cx.unit = 0)
    (ty : lookupTy cx.st sp = some (.def_ 1)) (hit : tr k .empty env cx e = .ok ⟨S,v⟩) :
    trBlockA (k+6) .empty env cx _ (Alg.act .empty S) (Out.top S) [] (build owner f sp e) =
      .ok (Ta.ret v) := by
  have dest : trDest (k+2) .empty env cx (.def_ 0) S e = .ok v := by
    rw [trDest]
    simp only [h.noWant (cx := cx),atPhase hit]
    rfl
  have built : trFields (k+3) .empty env cx slots [S] [(ident "phase" f,some e)] none =
      .ok [⟨S,v⟩] := by
    rw [trFields]
    simp only [slots,List.zip_cons_cons,List.zip_nil_left,List.zipIdx_cons,List.zipIdx_nil,
      List.mapM_cons,List.mapM_nil,List.find?_cons,ident,beq_self_eq_true,dest]
    rfl
  have term : tr (k+4) .empty env cx (build owner f sp e) = .ok ⟨S,v⟩ := by
    have checked : cx.checkTy sp = .ok (.def_ 1) := by rw [Cx.checkTy,h.read u ty]; rfl
    have lay : cx.lay (.def_ 1) = .ok S := by rw [Cx.lay,h.stateType]; rfl
    unfold build
    rw [tr.eq_def]
    simp only [h.noWant (cx := cx),checked,Bind.bind,Except.bind,lay,h.record,slots,
      List.mapM_cons,List.mapM_nil,h.phaseLay (cx := cx)]
    change (do let fs ← trFields (k+3) .empty env cx slots [S] [(ident "phase" f,some e)] none
               return (⟨S,← (← tupOf [S] fs).at? S "a struct"⟩ : STm .empty env)) = _
    rw [built]; rfl
  rw [trBlockA.eq_def]
  change trA (k+5) .empty env cx _ (Alg.act .empty S) (Out.top S) (build owner f sp e) = _
  rw [trA.eq_def]
  change (do let t ← tr (k+4) .empty env cx (build owner f sp e)
             (Out.top (Φ := .empty) S).k env t) = _
  rw [term]; rfl

theorem guarded {c e : SExpr} {v : Term Env .bool} {a : ActionAt Env} (sp : Span)
    (guard : trAt k .empty Env cx .bool c = .ok v)
    (body : trBlockA k .empty Env cx _ (Alg.act .empty S) (Out.top S) [] e = .ok a) :
    trBlockA (k+1) .empty Env cx _ (Alg.act .empty S) (Out.top S) [.require c sp] e =
      .ok (Ta.req v a) := by
  rw [trBlockA.eq_def]
  change (do return Ta.req (← trAt k .empty Env cx .bool c)
               (← trBlockA k .empty Env cx _ (Alg.act .empty S) (Out.top S) [] e)) = _
  rw [guard,body]; rfl

theorem turnBlock (h : Reads cx.st) (u : cx.unit = 0) (self : cx.self = some "self") :
    trBlockA (k+14) .empty Env cx _ (Alg.act .empty S) (Out.top S)
      [.require canTurn ⟨392,421⟩] turnBody = .ok turnT :=
  guarded _ (asBool (compare (k := k+7) true ⟨405,410⟩ ⟨400,420⟩ "Across"
    h.toLayout u self h.turnGuard acrossT rfl))
    (returnPhase ⟨430,435⟩ ⟨438,443⟩ h.toLayout u h.turnRec (flip h u self))

theorem sailBlock (h : Reads cx.st) (u : cx.unit = 0) (self : cx.self = some "self") :
    trBlockA (k+14) .empty Env cx _ (Alg.act .empty S) (Out.top S)
      [.require canSail ⟨544,571⟩] sailBody = .ok sailT :=
  guarded _ (asBool (compare (k := k+7) false ⟨557,562⟩ ⟨552,570⟩ "Open"
    h.toLayout u self h.sailGuard openT rfl))
    (returnPhase ⟨580,585⟩ ⟨588,593⟩ h.toLayout u h.sailRec
      (literal (k := k+5) (v := acrossT) ⟨595,601⟩ "Across" h.toLayout u h.sailTag rfl))

theorem initBlock (h : Reads cx.st) (u : cx.unit = 0) :
    trBlockA 1000 .empty EmptyEnv cx _ (Alg.act .empty S) (Out.top S) [] initBody = .ok initT :=
  returnPhase ⟨324,329⟩ ⟨332,337⟩ h.toLayout u h.initRec
    (literal (k := 992) (v := closedT) ⟨339,345⟩ "Closed" h.toLayout u h.initTag rfl)

end Pipeline.Surface.Tr.TideFerry
