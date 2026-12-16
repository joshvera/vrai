import Pipeline.Surface.Tr.Handshake.Layout

/-! The tested fields and the updated field are selected by their
position in the checked triple. Both updates use integer remainder. -/

namespace Pipeline.Surface.Tr.Handshake
open _root_.Surface TypedTLA
open RangeState (ident bin lit lookupTy asInt)

variable {cx : Cx} {env : TyEnv} {k : Nat} {s : Site} {a : StepSite}

theorem noBits {sp : Span} (h : Layout cx.st) (u : cx.unit = 0)
    (ty : lookupTy cx.st sp = some .int) : bvAt cx sp = none := by
  rw [bvAt,h.read u ty]; rfl

theorem literal {sp : Span} (n : Int) (h : Layout cx.st) (u : cx.unit = 0)
    (ty : lookupTy cx.st sp = some .int) :
    tr (k+1) .empty env cx (lit n sp) = .ok ⟨.int,Tm.intLit n⟩ := by
  simp only [tr,lit,h.noWant (cx := cx),noBits h u ty]; rfl

theorem receiver (h : Layout cx.st) (self : cx.self = some "self") (sp : Span) :
    tr (k+1) .empty Env cx (.mk .selfValue sp) = .ok ⟨S,here⟩ := by
  rw [tr.eq_def]
  simp only [h.noWant (cx := cx),self]; rfl

theorem baseRecord (h : Layout cx.st) (self : cx.self = some "self") (sp : Span) :
    trAt (k+2) .empty Env cx S (.mk .selfValue sp) = .ok here := by
  rw [trAt.eq_def]
  change (do let a ← tr (k+1) .empty Env cx (.mk .selfValue sp); a.at S "an expression") = _
  rw [receiver h self]; rfl

theorem projected (i : Port) (h : Layout cx.st) (u : cx.unit = 0) (self : cx.self = some "self")
    (r : Projection cx.st s) :
    tr (k+3) .empty Env cx (readPort i s) = .ok ⟨.int,i.value⟩ := by
  have checked : cx.checkTy (_root_.Surface.Expr.mk .selfValue s.base).sp = .ok (.def_ 0) := by
    change cx.checkTy s.base = _
    rw [Cx.checkTy,h.read u r.base]; rfl
  have lay : cx.lay .int = .ok .int := rfl
  unfold readPort
  rw [tr.eq_def]
  simp only [h.noWant (cx := cx),checked,Bind.bind,Except.bind,readsHandler,h.clear,
    List.contains_nil,Bool.false_eq_true,↓reduceIte,pure,Except.pure,Cx.structFields,h.record,
    slots,List.mapM_cons,List.mapM_nil,lay,ident]
  cases i
  · change (do let t ← trAt (k+2) .empty Env cx S (.mk .selfValue s.base)
               Tm.field types 0 t) = _
    rw [baseRecord h self]; rfl
  · change (do let t ← trAt (k+2) .empty Env cx S (.mk .selfValue s.base)
               Tm.field types 1 t) = _
    rw [baseRecord h self]; rfl

theorem guard (i : Port) (h : Layout cx.st) (u : cx.unit = 0)
    (self : cx.self = some "self") (r : StepReads cx.st a) :
    tr (k+6) .empty Env cx (a.guard i) = .ok ⟨.bool,i.condition⟩ := by
  have lhs := projected (k := k+1) .p h u self r.left
  have rhs := asInt (projected (k := k) .c h u self r.right)
  have l : bvAt cx (readPort .p a.left).sp = none := noBits h u r.left.ty
  have c : bvAt cx (readPort .c a.right).sp = none := noBits h u r.right.ty
  unfold StepSite.guard bin
  rw [tr.eq_def]
  simp only [h.noWant (cx := cx)]
  rw [trBinary.eq_def]
  cases i <;> simp only [Port.test,l,c,lhs,Bind.bind,Except.bind,rhs] <;> rfl

private theorem arithmetic {l r : SExpr} {v w : Term Env .int} (rem : Bool) (sp : Span)
    (h : Layout cx.st) (lt : bvAt cx l.sp = none) (rt : bvAt cx r.sp = none)
    (hl : trAt k .empty Env cx .int l = .ok v) (hr : trAt k .empty Env cx .int r = .ok w) :
    tr (k+2) .empty Env cx (bin (if rem then .rem else .add) l r sp) =
      .ok ⟨.int,if rem then Tm.mod v w else Tm.add v w⟩ := by
  unfold bin
  rw [tr.eq_def]
  simp only [h.noWant (cx := cx)]
  rw [trBinary.eq_def]
  simp only [lt,rt,hl,hr]
  cases rem <;> rfl

theorem increment (i : Port) (h : Layout cx.st) (u : cx.unit = 0)
    (self : cx.self = some "self") (r : StepReads cx.st a) :
    tr (k+9) .empty Env cx (a.update i) = .ok ⟨.int,i.changed⟩ := by
  have val := projected (k := k) i h u self r.value
  have one := literal (env := Env) (k := k+2) 1 h u r.one
  have two := literal (env := Env) (k := k+5) 2 h u r.two
  have add := arithmetic false a.add h (l := readPort i a.value) (r := lit 1 a.one)
    (noBits h u r.value.ty) (noBits h u r.one) (asInt val) (asInt one)
  exact arithmetic true a.rem h (l := bin .add (readPort i a.value) (lit 1 a.one) a.add)
    (r := lit 2 a.two) (noBits h u r.add) (noBits h u r.two) (asInt add) (asInt two)

end Pipeline.Surface.Tr.Handshake
