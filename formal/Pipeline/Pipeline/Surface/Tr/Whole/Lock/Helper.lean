import Pipeline.Surface.Tr.Whole.Lock.Initial

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Lock
open _root_.Surface TypedTLA
open Witness (ident path ty)
open Threads (domain)

/-! The body shared by all three calls to lock_cs. -/
variable {cx : Cx} {Δ : TyEnv} {k : Nat}

def holder {Δ} (s : Tm .empty Δ State) (p : Tm .empty Δ .int) :=
  Tm.mem (Tm.mapIdx (Tm.fst s) p) (setLit Pc [phase 2,phase 3])

theorem Sites.heldSet (h : Sites cx.st) (unit : cx.unit = 0) :
    tr (k+6) .empty Δ cx held = .ok ⟨.set Pc,setLit Pc [Lock.phase 2,Lock.phase 3]⟩ := by
  have lay : cx.lay (.set (.def_ 0)) = .ok (.set Pc) := by
    rw [Cx.lay,Front.layDepth,Front.lay,h.toTables.tag 993]; rfl
  have ty : cx.tyAt ⟨1055,1063⟩ = .ok (.set Pc) := by
    rw [Cx.tyAt,Cx.checkTy,unit,h.read (t := .set (.def_ 0)) rfl]; exact lay
  have fst : trAt (k+4) .empty Δ cx Pc (tag "Cs" 1056) = .ok (Lock.phase 2) := by
    rw [trAt.eq_def]
    change (do let a ← tr (k+3) .empty Δ cx (tag "Cs" 1056); a.at Pc "an expression") = _
    rw [h.phase unit (i := 2) rfl rfl (by decide)]; rfl
  have snd : trAt (k+3) .empty Δ cx Pc (tag "L2" 1060) = .ok (Lock.phase 3) := by
    rw [trAt.eq_def]
    change (do let a ← tr (k+2) .empty Δ cx (tag "L2" 1060); a.at Pc "an expression") = _
    rw [h.phase unit (i := 3) rfl rfl (by decide)]; rfl
  rw [held,tr,h.plain.want]
  simp only [ty,Bind.bind,Except.bind,trListAt,fst,snd]; rfl

theorem Scope.helper (c : Scope cx Δ) (name : cx.locals.lookup "p" = some "State::lock_cs.p")
    (p : Δ "State::lock_cs.p" = some .int) :
    tr (k+8) .empty Δ cx inCs = .ok ⟨.bool,holder c.base (key p)⟩ := by
  have l : bvAt cx (indexed 1041).sp = none := by
    rw [bvAt,c.unit]; erw [c.sites.read (i := 1041) (j := 1051) (t := .def_ 0) rfl]
    change (match Front.lay cx.st Front.layDepth (.def_ 0) with
      | some (.bv s w) => some (s,w) | _ => none) = none
    rw [Front.layDepth,c.sites.toTables.tag 994]
  have r : bvAt cx held.sp = none := by
    rw [bvAt,c.unit]; erw [c.sites.read (i := 1055) (j := 1063) (t := .set (.def_ 0)) rfl]
    change (match Front.lay cx.st Front.layDepth (.set (.def_ 0)) with
      | some (.bv s w) => some (s,w) | _ => none) = none
    rw [Front.layDepth,Front.lay,c.sites.toTables.tag 993]; rfl
  have val : trAt (k+6) .empty Δ cx Pc (indexed 1041) = .ok (Tm.mapIdx (Tm.fst c.base) (key p)) := by
    rw [trAt.eq_def]
    change (do let a ← tr (k+5) .empty Δ cx (indexed 1041); a.at Pc "an expression") = _
    rw [c.index (x := 1041) rfl rfl name p]; rfl
  rw [inCs,tr,c.sites.plain.want,trBinary] <;> try solve | simp [held]
  simp only [l,r]
  erw [c.sites.heldSet (Δ := Δ) (k := k) c.unit]
  simp only [Bind.bind,Except.bind]
  erw [val]; rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.Lock
