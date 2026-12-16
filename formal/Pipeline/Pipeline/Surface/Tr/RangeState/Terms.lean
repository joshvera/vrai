import Pipeline.Surface.Tr.RangeState.Initial

/-! Translation rules used by both clock bodies. The checker records a range
at field projections and Int at arithmetic results. Neither is a bit vector. -/

namespace Pipeline.Surface.Tr.RangeState
open _root_.Surface TypedTLA Std.Do

structure Site where
  base : Span
  field : Span
  outer : Span

def Site.proj (s : Site) (b : Bounds) (e : SExpr) : SExpr :=
  .mk (.field e (ident b.field s.field)) s.outer

def Site.now (s : Site) (b : Bounds) := s.proj b (.mk .selfValue s.base)
def Site.after (s : Site) (b : Bounds) (x : String) := s.proj b (.mk (.path (path x s.base)) s.base)

def bin (op : _root_.Surface.BinaryOp) (l r : SExpr) (sp : Span) : SExpr := .mk (.binary op l r) sp

variable {cx : Cx} {b : Bounds} {id k : Nat} {env : TyEnv} {e l r : SExpr}
  {v w : T env .int} {s : Site}

theorem asInt (hit : tr k .empty env cx e = .ok ⟨.int,v⟩) :
    trAt (k+1) .empty env cx .int e = .ok v := by
  rw [trAt.eq_def]
  change (do let t ← tr k .empty env cx e; t.at .int "an expression") = _
  rw [hit]; rfl

theorem asBool {p : T env .bool} (hit : tr k .empty env cx e = .ok ⟨.bool,p⟩) :
    trAt (k+1) .empty env cx .bool e = .ok p := by
  rw [trAt.eq_def]
  change (do let t ← tr k .empty env cx e; t.at .bool "an expression") = _
  rw [hit]; rfl

theorem block {τ : Ty} {t : T env τ} (hit : tr k .empty env cx e = .ok ⟨τ,t⟩) :
    trBlockAt (k+2) .empty env cx τ [] e = .ok t := by
  simp only [trBlockAt,trBlock,hit,Bind.bind,Except.bind,STm.at,Tm.at?,↓reduceDIte]
  rfl

theorem projection (h : Layout cx.st b id) (u : cx.unit = 0)
    (ty : lookupTy cx.st e.sp = some (.def_ id)) (hit : trAt k .empty env cx .int e = .ok v) :
    tr (k+1) .empty env cx (s.proj b e) = .ok ⟨.int,v⟩ := by
  have checked : cx.checkTy e.sp = .ok (.def_ id) := by
    unfold lookupTy at ty
    rw [Cx.checkTy,h.read cx rfl u,ty]; rfl
  have lay : cx.lay b.range = .ok .int := by rfl
  unfold Site.proj
  rw [tr.eq_def]
  simp only [h.wantAt cx rfl,checked,Bind.bind,Except.bind,readsHandler,h.clear,
    List.contains_nil,Bool.false_eq_true,↓reduceIte,pure,Except.pure,Cx.structFields,h.slot,List.mapM_cons,List.mapM_nil,lay,ident,List.findIdx?_cons,
    beq_self_eq_true]
  change (do let t ← trAt k .empty env cx .int e; Tm.field [.int] 0 t) = _
  rw [hit]; rfl

theorem now (h : Layout cx.st b id) (u : cx.unit = 0) (recv : cx.self = some "self")
    (ok : env "self" = some .int) (ty : lookupTy cx.st s.base = some (.def_ id)) :
    tr (k+3) .empty env cx (s.now b) = .ok ⟨.int,⟨.var "self",.var ok⟩⟩ := by
  apply projection h u
  · exact ty
  apply asInt
  simp only [tr,h.wantAt cx rfl,recv]
  unfold Tm.var
  split <;> rename_i he <;> rw [ok] at he
  · cases he; rfl
  · contradiction

def future : T Δ .int := ⟨.var "next",.var rfl⟩
def present : T Δ .int := ⟨.var "self",.var rfl⟩

theorem after {x : String} (h : Layout cx.st b id) (u : cx.unit = 0)
    (ty : lookupTy cx.st s.base = some (.def_ id))
    (res : cx.resAtRec 0 s.base = some (.local_ x)) (localVar : cx.locals.lookup x = some "next") :
    tr (k+4) .empty Δ cx (s.after b x) = .ok ⟨.int,future⟩ := by
  apply projection h u
  · exact ty
  apply asInt
  simp only [tr,h.wantAt cx rfl]
  simp only [trPath,path,Cx.res,u,res,Bind.bind,Except.bind,
    pure,Except.pure,localVar]
  rfl

theorem noBits {sp : Span} {ty : Check.Ty} (h : Layout cx.st b id) (u : cx.unit = 0)
    (read : lookupTy cx.st sp = some ty) (kind : ty = b.range ∨ ty = .int) :
    bvAt cx sp = none := by
  unfold lookupTy at read
  rw [bvAt,h.read cx rfl u,read]
  rcases kind with rfl | rfl <;> rfl

theorem arithmetic (rem : Bool) (sp : Span) (h : Layout cx.st b id)
    (lt : bvAt cx l.sp = none) (rt : bvAt cx r.sp = none)
    (hl : trAt k .empty env cx .int l = .ok v) (hr : trAt k .empty env cx .int r = .ok w) :
    tr (k+2) .empty env cx (bin (if rem then .rem else .add) l r sp) =
      .ok ⟨.int, if rem then Tm.mod v w else Tm.add v w⟩ := by
  unfold bin
  rw [tr.eq_def]
  simp only [h.wantAt cx rfl]
  rw [trBinary.eq_def]
  simp only [lt,rt,hl,hr]
  cases rem <;> rfl

theorem compareInt (ne : Bool) (sp : Span) (h : Layout cx.st b id)
    (lt : bvAt cx l.sp = none) (rt : bvAt cx r.sp = none)
    (hl : tr k .empty env cx l = .ok ⟨.int,v⟩) (hr : trAt k .empty env cx .int r = .ok w) :
    tr (k+2) .empty env cx (bin (if ne then .ne else .eq) l r sp) =
      .ok ⟨.bool, if ne then Tm.not (Tm.eq v w) else Tm.eq v w⟩ := by
  unfold bin
  rw [tr.eq_def]
  simp only [h.wantAt cx rfl]
  rw [trBinary.eq_def]
  cases ne <;> simp only [↓reduceIte,Bool.false_eq_true,lt,rt,hl,Bind.bind,Except.bind,hr] <;> rfl

def branch (c yes no : SExpr) (inside outside : Span) : SExpr :=
  .mk (.if_ c (.mk [] yes inside) (some no)) outside

private theorem spec {α : Type} {p : E α} {y : α} (hit : p = .ok y)
    (Q : PostCond α (.except String .pure)) : Triple p (Q.1 y) Q := by
  rw [hit]
  exact fun h => h

private theorem success {α : Type} {p : E α} {y : α}
    (wp : ⦃⌜True⌝⦄ p ⦃⇓ z => ⌜z = y⌝⦄) : p = .ok y := by
  cases p with
  | ok t => exact congrArg Except.ok (show t = y from wp trivial)
  | error _ => exact False.elim (wp trivial)

theorem conditional {sp : Span} {p : T env .bool} (inside : Span)
    (h : Layout cx.st b id) (u : cx.unit = 0) (ty : lookupTy cx.st sp = some .int)
    (test : trAt k .empty env cx .bool e = .ok p)
    (yes : trBlockAt k .empty env cx .int [] l = .ok v)
    (no : trAt k .empty env cx .int r = .ok w) :
    tr (k+1) .empty env cx (branch e l r inside sp) = .ok ⟨.int,Tm.ite p v w⟩ := by
  have checked : cx.tyAt sp = .ok .int := by
    unfold lookupTy at ty
    rw [Cx.tyAt,Cx.checkTy,h.read cx rfl u,ty]; rfl
  unfold branch
  rw [tr.eq_def]
  simp only [h.wantAt cx rfl]
  have read := spec checked
  have cond := spec test
  have left := spec yes
  have right := spec no
  apply success
  mvcgen [read,cond,left,right] <;> rfl

end Pipeline.Surface.Tr.RangeState
