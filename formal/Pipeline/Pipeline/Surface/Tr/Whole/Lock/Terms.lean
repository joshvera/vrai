import Pipeline.Surface.Tr.Whole.Lock.Sites

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Lock
open _root_.Surface TypedTLA
open Witness (ident path ty)
open Threads (domain)

/-! Shared reads for the step, both quantifiers and the inlined helper. -/
def phase {Δ} (i : Nat) : Tm .empty Δ Pc :=
  let b := Tm.boolLit (Φ := .empty) (Γ := Δ) false
  match i with
  | 0 => Tm.inl _ b
  | 1 => Tm.inr .bool (Tm.inl _ b)
  | 2 => Tm.inr .bool (Tm.inr .bool (Tm.inl _ b))
  | _ => Tm.inr .bool (Tm.inr .bool (Tm.inr .bool b))

structure Scope (cx : Cx) (Δ : TyEnv) : Prop where
  sites : Sites cx.st
  unit : cx.unit = 0
  self : cx.self = some "self"
  state : Δ "self" = some State

variable {cx : Cx} {Δ : TyEnv} {k : Nat}

def Scope.base (c : Scope cx Δ) : Tm .empty Δ State := ⟨.var "self",.var c.state⟩
def key {v : Var} (p : Δ v = some .int) : Tm .empty Δ .int := ⟨.var v,.var p⟩

theorem Sites.phase (h : Sites cx.st) {x i} {v : String} (unit : cx.unit = 0)
    (site : resolutions.lookup (x,x+2) = some (some (.ctor (.def_ 0) i)))
    (width : v.utf8ByteSize = 2) (index : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) :
    tr (k+2) .empty Δ cx (tag v x) = .ok ⟨Pc,Lock.phase i⟩ := by
  have r : cx.res (path v x).span = .ok (.ctor (.def_ 0) i) := by
    rw [Cx.res,unit]
    simp only [path,ident,width,h.lookup site]; rfl
  rw [tag,tr,h.plain.want,trPath,r]
  simp only [pure,Except.pure,Bind.bind,Except.bind,Cx.payloadTys,Cx.ctors,h.tags]
  rcases index with rfl | rfl | rfl | rfl <;> rfl

theorem Sites.localVar (h : Sites cx.st) {x v w} (unit : cx.unit = 0)
    (site : resolutions.lookup (x,x+1) = some (some (.local_ v)))
    (width : v.utf8ByteSize = 1) (name : cx.locals.lookup v = some w) (p : Δ w = some .int) :
    tr (k+2) .empty Δ cx (Lock.localVar v x) = .ok ⟨.int,key p⟩ := by
  have r : cx.res (path v x).span = .ok (.local_ v) := by
    rw [Cx.res,unit]
    simp only [path,ident,width,h.lookup site]; rfl
  rw [Lock.localVar,tr,h.plain.want,trPath,r]
  simp only [pure,Except.pure,Bind.bind,Except.bind,name]
  exact Preservation.IntLayout.variable_term p

theorem Scope.receiver (c : Scope cx Δ) (x) :
    tr (k+1) .empty Δ cx (recv x) = .ok ⟨State,c.base⟩ := by
  rw [recv,tr,c.sites.plain.want,c.self]
  exact Preservation.IntLayout.variable_term c.state

theorem Scope.atSelf (c : Scope cx Δ) (x) :
    trAt (k+2) .empty Δ cx State (recv x) = .ok c.base := by
  rw [trAt.eq_def]
  change (do let v ← tr (k+1) .empty Δ cx (recv x); v.at State "an expression") = _
  rw [c.receiver]; rfl

theorem Scope.pc (c : Scope cx Δ) {x} (site : types.lookup (x,x+4) = some (.def_ 1)) :
    tr (k+3) .empty Δ cx (Lock.pc x) = .ok ⟨MapTy,Tm.fst c.base⟩ := by
  have t : cx.checkTy (recv x).sp = .ok (.def_ 1) := by
    rw [Cx.checkTy,c.unit]; erw [c.sites.read site]; rfl
  have fs : cx.structFields (.def_ 1) = .ok fields := by rw [Cx.structFields,c.sites.slot]; rfl
  have read : readsHandler cx (.def_ 1) = .ok () := by rw [readsHandler,c.sites.plain.clear]; rfl
  rw [Lock.pc,tr,c.sites.plain.want]
  simp only [t,read,fs,Tables.row (cx := cx) c.sites.toTables,Bind.bind,Except.bind]
  erw [c.atSelf (k := k)]; rfl

theorem Scope.index (c : Scope cx Δ) {x w} (site : types.lookup (x,x+4) = some (.def_ 1))
    (res : resolutions.lookup (x+8,x+8+1) = some (some (.local_ "p")))
    (name : cx.locals.lookup "p" = some w) (p : Δ w = some .int) :
    tr (k+4) .empty Δ cx (indexed x) = .ok ⟨Pc,Tm.mapIdx (Tm.fst c.base) (key p)⟩ := by
  have val : trAt (k+3) .empty Δ cx .int (localVar "p" (x+8)) = .ok (key p) := by
    rw [trAt.eq_def]
    change (do let v ← tr (k+2) .empty Δ cx (localVar "p" (x+8)); v.at .int "an expression") = _
    rw [c.sites.localVar c.unit res rfl name p]; rfl
  rw [indexed,tr,c.sites.plain.want]
  simp only [c.pc (k := k) site,Bind.bind,Except.bind]
  erw [val]; rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.Lock
