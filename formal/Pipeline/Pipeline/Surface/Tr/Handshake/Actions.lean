import Pipeline.Surface.Tr.Handshake.Terms

/-! A struct spread takes unmentioned fields from its base in declaration
order. In particular, x is projected from self in both branches. -/

namespace Pipeline.Surface.Tr.Handshake
open _root_.Surface TypedTLA
open RangeState (ident lit asInt asBool)

variable {cx : Cx} {env : TyEnv} {k : Nat} {a : StepSite}

private theorem dest {e : SExpr} {v : Term env .int} (h : Layout cx.st)
    (hit : tr k .empty env cx e = .ok ⟨.int,v⟩) :
    trDest (k+2) .empty env cx .int .int e = .ok v := by
  rw [trDest]
  simp only [h.noWant (cx := cx),asInt hit]
  rfl

private theorem returnRecord {p : _root_.Surface.Path} {sp : Span}
    {fs : List (_root_.Surface.Ident × Option SExpr)} {base : Option SExpr} {v : Term env S}
    (hit : tr k .empty env cx (.mk (.struct p [] fs base) sp) = .ok ⟨S,v⟩) :
    trBlockA (k+2) .empty env cx _ (Alg.act .empty S) (Out.top S) []
      (.mk (.struct p [] fs base) sp) = .ok (Ta.ret v) := by
  rw [trBlockA.eq_def]
  change trA (k+1) .empty env cx _ (Alg.act .empty S) (Out.top S)
    (.mk (.struct p [] fs base) sp) = _
  rw [trA.eq_def]
  change (do let t ← tr k .empty env cx (.mk (.struct p [] fs base) sp)
             (Out.top (Φ := .empty) S).k env t) = _
  rw [hit]; rfl

theorem initBlock (h : Reads cx.st) (u : cx.unit = 0) :
    trBlockA 1000 .empty EmptyEnv cx _ (Alg.act .empty S) (Out.top S) [] initBody = .ok initT := by
  let fs := [(ident "p" ⟨597,598⟩,some (lit 0 ⟨600,601⟩)),(ident "c" ⟨603,604⟩,some (lit 0 ⟨606,607⟩)),
    (ident "x" ⟨609,610⟩,some (lit 0 ⟨612,613⟩))]
  have p := dest h.toLayout (literal (env := EmptyEnv) (k := 993) 0 h.toLayout u h.p0)
  have c := dest h.toLayout (literal (env := EmptyEnv) (k := 993) 0 h.toLayout u h.c0)
  have x := dest h.toLayout (literal (env := EmptyEnv) (k := 993) 0 h.toLayout u h.x0)
  have built : trFields 997 .empty EmptyEnv cx slots types fs none =
      .ok [⟨.int,Tm.intLit 0⟩,⟨.int,Tm.intLit 0⟩,⟨.int,Tm.intLit 0⟩] := by
    rw [trFields]
    simp only [slots,types,fs,List.zip_cons_cons,List.zip_nil_left,List.zipIdx_cons,List.zipIdx_nil,
      List.mapM_cons,List.mapM_nil,List.find?_cons,ident,beq_self_eq_true,
      show ("p" == "c") = false from rfl,show ("p" == "x") = false from rfl,
      show ("c" == "x") = false from rfl,p,c,x]
    rfl
  have checked : cx.checkTy ⟨589,615⟩ = .ok (.def_ 0) := by
    rw [Cx.checkTy,h.toLayout.read u h.initRec]; rfl
  have lay : cx.lay (.def_ 0) = .ok S := by rw [Cx.lay,h.toLayout.lay]; rfl
  unfold initBody initT
  apply returnRecord (k := 998)
  rw [tr.eq_def]
  simp only [h.toLayout.noWant (cx := cx),checked,Bind.bind,Except.bind,lay,h.record]
  change (do let vs ← trFields 997 .empty EmptyEnv cx slots types fs none
             return (⟨S,← (← tupOf types vs).at? S "a struct"⟩ : STm .empty EmptyEnv)) = _
  rw [built]; rfl

def Port.fields : Port → List (STm .empty Env)
  | .p => [⟨.int,Port.p.changed⟩,⟨.int,cVal⟩,⟨.int,xVal⟩]
  | .c => [⟨.int,pVal⟩,⟨.int,Port.c.changed⟩,⟨.int,xVal⟩]

theorem spreadFields (i : Port) (h : Layout cx.st) (u : cx.unit = 0)
    (self : cx.self = some "self") (r : StepReads cx.st a) :
    trFields (k+12) .empty Env cx slots types [(ident i.field a.field,some (a.update i))]
      (some here) = .ok i.fields := by
  have value := dest h (increment (k := k) i h u self r)
  rw [trFields]
  cases i <;>
    simp only [slots,types,List.zip_cons_cons,List.zip_nil_left,List.zipIdx_cons,List.zipIdx_nil,
      List.mapM_cons,List.mapM_nil,List.find?_cons,ident,Port.field,beq_self_eq_true,
      show ("p" == "c") = false from rfl,show ("c" == "p") = false from rfl,
      show ("p" == "x") = false from rfl,show ("c" == "x") = false from rfl,
      List.find?_nil,value] <;> rfl

theorem spread (i : Port) (h : Layout cx.st) (u : cx.unit = 0)
    (self : cx.self = some "self") (r : StepReads cx.st a) :
    tr (k+13) .empty Env cx (a.body i) = .ok ⟨S,i.result⟩ := by
  have checked : cx.checkTy a.record = .ok (.def_ 0) := by rw [Cx.checkTy,h.read u r.record]; rfl
  have lay : cx.lay (.def_ 0) = .ok S := by rw [Cx.lay,h.lay]; rfl
  have base := baseRecord (k := k+10) h self a.base
  have fs := spreadFields (k := k) i h u self r
  unfold StepSite.body StepSite.spread
  rw [tr.eq_def]
  simp only [h.noWant (cx := cx),checked,Bind.bind,Except.bind,lay,h.record]
  have layouts : slots.mapM (fun x => cx.lay x.ty) = .ok types := rfl
  simp only [layouts]
  erw [base]
  simp only [here]
  erw [fs]
  cases i <;> rfl

theorem stepBlock (i : Port) (h : Layout cx.st) (u : cx.unit = 0)
    (self : cx.self = some "self") (r : StepReads cx.st a) :
    trBlockA (k+16) .empty Env cx _ (Alg.act .empty S) (Out.top S)
      [.require (a.guard i) a.stmt] (a.body i) = .ok i.action := by
  have test := asBool (guard (k := k+8) i h u self r)
  have hit := spread (k := k) i h u self r
  unfold StepSite.body StepSite.spread at hit
  have body := returnRecord hit
  rw [trBlockA.eq_def]
  change (do return Ta.req (← trAt (k+15) .empty Env cx .bool (a.guard i))
               (← trBlockA (k+15) .empty Env cx _ (Alg.act .empty S) (Out.top S) [] (a.body i))) = _
  rw [test]
  erw [body]; rfl

end Pipeline.Surface.Tr.Handshake
