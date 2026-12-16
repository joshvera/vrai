import Pipeline.Surface.Tr.TideFerry.Layout

/-! Phase literals, projections and comparisons. Both the terminal
predicate and the guard of turn use the third constructor. -/

namespace Pipeline.Surface.Tr.TideFerry
open _root_.Surface TypedTLA
open RangeState (ident path bin branch lookupTy asBool block)
open Std.Do

variable {cx : Cx} {env : TyEnv} {k : Nat} {e : SExpr} {v : Term env S}

theorem Layout.noWant (h : Layout cx.st) (s : Span) : cx.wantAtRec cx.unit s = none := by
  rw [Cx.wantAtRec,h.want,h.meet]; simp

theorem Layout.read {s : Span} {c : Check.Ty} (h : Layout cx.st) (u : cx.unit = 0)
    (ty : lookupTy cx.st s = some c) : cx.tyAtRec cx.unit s = some c := by
  rw [Cx.tyAtRec,h.mono,u]
  unfold lookupTy at ty
  rw [ty]; simp

theorem Layout.res {s : Span} {r : Check.Res} (h : Layout cx.st) (u : cx.unit = 0)
    (hit : cx.st.resAt.get? (0,s.lo,s.hi) = some r) : cx.resAtRec cx.unit s = some r := by
  rw [Cx.resAtRec,h.monoRes,u,hit]; simp

theorem atPhase (hit : tr k .empty env cx e = .ok ⟨S,v⟩) :
    trAt (k+1) .empty env cx S e = .ok v := by
  rw [trAt.eq_def]
  change (do let a ← tr k .empty env cx e; a.at S "an expression") = _
  rw [hit]; rfl

theorem literal {i : Nat} (s : Span) (name : String) (h : Layout cx.st) (u : cx.unit = 0)
    (hit : cx.st.resAt.get? (0,s.lo,s.hi) = some (.ctor (.def_ 0) i))
    (image : nullary [.bool,.bool,.bool] i = .ok v) :
    tr (k+2) .empty env cx (tag name s) = .ok ⟨S,v⟩ := by
  simp only [tag,path,tr,h.noWant (cx := cx),trPath,Cx.res,h.res (s := s) u hit,
    Bind.bind,Except.bind,pure,Except.pure,h.payloads (cx := cx),image]
  rfl

theorem receiver (h : Layout cx.st) (self : cx.self = some "self") (s : Span) :
    tr (k+1) .empty Env cx (.mk .selfValue s) = .ok ⟨S,here⟩ := by
  rw [tr.eq_def]
  simp only [h.noWant (cx := cx),self]; rfl

theorem projected {s : Span} (h : Layout cx.st) (u : cx.unit = 0) (self : cx.self = some "self")
    (ty : lookupTy cx.st s = some (.def_ 1)) (f sp : Span) :
    tr (k+3) .empty Env cx (field s f sp) = .ok ⟨S,here⟩ := by
  have checked : cx.checkTy (_root_.Surface.Expr.mk .selfValue s).sp = .ok (.def_ 1) := by
    change cx.checkTy s = _
    rw [Cx.checkTy,h.read u ty]; rfl
  unfold field
  rw [tr.eq_def]
  simp only [h.noWant (cx := cx),checked,Bind.bind,Except.bind,readsHandler,h.clear,
    List.contains_nil,Bool.false_eq_true,↓reduceIte,pure,Except.pure,Cx.structFields,h.record,
    slots,List.mapM_cons,List.mapM_nil,h.phaseLay (cx := cx),ident,List.findIdx?_cons,beq_self_eq_true]
  change (do let t ← trAt (k+2) .empty Env cx S (.mk .selfValue s); Tm.field [S] 0 t) = _
  rw [atPhase (receiver (k := k) h self s)]; rfl

theorem compare {a b c : Span} {i : Nat} (ne : Bool) (f sp : Span) (name : String)
    (h : Layout cx.st) (u : cx.unit = 0) (self : cx.self = some "self")
    (r : Test cx.st a b c i) (val : Term Env S) (image : nullary [.bool,.bool,.bool] i = .ok val) :
    tr (k+5) .empty Env cx (bin (if ne then .ne else .eq) (field a f b) (tag name c) sp) =
      .ok ⟨.bool,if ne then Tm.not (Tm.eq here val) else Tm.eq here val⟩ := by
  have lhs := projected (k := k) h u self r.base f b
  have rhs := atPhase (literal (k := k) c name h u r.ctor image)
  have left : bvAt cx (field a f b).sp = none := by
    change bvAt cx b = none
    rw [bvAt,h.read u r.proj]
    simp only [Bind.bind,Option.bind,Front.layDepth,h.phase 995]
  have right : bvAt cx (tag name c).sp = none := by
    change bvAt cx c = none
    rw [bvAt,h.read u r.ty]
    simp only [Bind.bind,Option.bind,Front.layDepth,h.phase 995]
  unfold bin
  rw [tr.eq_def]
  simp only [h.noWant (cx := cx)]
  rw [trBinary.eq_def]
  cases ne <;> simp only [↓reduceIte,Bool.false_eq_true,left,right,lhs,Bind.bind,Except.bind,rhs] <;> rfl

private theorem spec {α : Type} {p : E α} {y : α} (hit : p = .ok y)
    (Q : PostCond α (.except String .pure)) : Triple p (Q.1 y) Q := by
  rw [hit]
  exact fun h => h

private theorem success {α : Type} {p : E α} {y : α}
    (wp : ⦃⌜True⌝⦄ p ⦃⇓ z => ⌜z = y⌝⦄) : p = .ok y := by
  cases p with
  | ok t => exact congrArg Except.ok (show t = y from wp trivial)
  | error _ => exact False.elim (wp trivial)

theorem choose {sp inside : Span} {l r : SExpr} {p : Term Env .bool} {x y : Term Env S}
    (h : Layout cx.st) (ty : cx.tyAt sp = .ok S)
    (test : trAt k .empty Env cx .bool e = .ok p)
    (yes : trBlockAt k .empty Env cx S [] l = .ok x)
    (other : trAt k .empty Env cx S r = .ok y) :
    tr (k+1) .empty Env cx (branch e l r inside sp) = .ok ⟨S,Tm.ite p x y⟩ := by
  unfold branch
  rw [tr.eq_def]
  simp only [h.noWant (cx := cx)]
  have checkTy := spec ty
  have cond := spec test
  have left := spec yes
  have right := spec other
  apply success
  mvcgen [checkTy,cond,left,right] <;> rfl

theorem flip (h : Reads cx.st) (u : cx.unit = 0) (self : cx.self = some "self") :
    tr (k+7) .empty Env cx toggle = .ok ⟨S,Tm.ite (Tm.eq here closedT) openT closedT⟩ := by
  have ty : cx.tyAt ⟨445,493⟩ = .ok S := by
    rw [Cx.tyAt,Cx.checkTy,h.toLayout.read u h.ite]; exact h.toLayout.phaseLay
  have test := asBool (compare (k := k) false ⟨453,458⟩ ⟨448,468⟩ "Closed"
    h.toLayout u self h.test closedT rfl)
  have yes := block (literal (k := k+2) (env := Env) (v := openT) ⟨471,475⟩ "Open"
    h.toLayout u h.yes rfl)
  have no := literal (k := k+1) (env := Env) (v := closedT) ⟨485,491⟩ "Closed"
    h.toLayout u h.no rfl
  have other : trAt (k+6) .empty Env cx S
      (.mk (.block (.mk [] (tag "Closed" ⟨485,491⟩) ⟨483,493⟩)) ⟨483,493⟩) = .ok closedT := by
    apply atPhase
    rw [tr.eq_def]
    simp only [h.toLayout.noWant (cx := cx),trBlock,no]
  exact choose (inside := ⟨469,477⟩) h.toLayout ty test yes other

end Pipeline.Surface.Tr.TideFerry
