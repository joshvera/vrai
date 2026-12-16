import Pipeline.Surface.Tr.Whole.Lock.Calls

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Lock
open _root_.Surface TypedTLA
open Witness (ident path ty)
open Threads (domain)

variable {cx : Cx} {Δ : TyEnv} {k : Nat} {st : Check.St}

theorem booleanAt {e : SExpr} {b : Tm .empty Δ .bool}
    (hit : tr k .empty Δ cx e = .ok ⟨.bool,b⟩) :
    trAt (k+1) .empty Δ cx .bool e = .ok b := by
  rw [trAt.eq_def]
  change (do let a ← tr k .empty Δ cx e; a.at .bool "an expression") = _
  rw [hit]; rfl

def logic (conj : Bool) (p q : Tm .empty Δ .bool) :=
  if conj then Tm.and p q else Tm.imp p q

theorem Scope.logic (c : Scope cx Δ) {e f : SExpr} {p q : Tm .empty Δ .bool}
    (conj : Bool) (sp : Span)
    (l : types.lookup (e.sp.lo,e.sp.hi) = some .bool)
    (r : types.lookup (f.sp.lo,f.sp.hi) = some .bool)
    (a : tr k .empty Δ cx e = .ok ⟨.bool,p⟩) (b : tr k .empty Δ cx f = .ok ⟨.bool,q⟩) :
    tr (k+3) .empty Δ cx (.mk (.binary (if conj then .and else .implies) e f) sp) =
      .ok ⟨.bool,Lock.logic conj p q⟩ := by
  have left : bvAt cx e.sp = none := by rw [bvAt,c.unit]; erw [c.sites.read l]; rfl
  have right : bvAt cx f.sp = none := by rw [bvAt,c.unit]; erw [c.sites.read r]; rfl
  rw [tr,c.sites.plain.want]
  change trBinary (k+2) .empty Δ cx (if conj then .and else .implies) e f = _
  rw [trBinary.eq_def]
  cases conj <;> simp only [left,right,booleanAt a,booleanAt b] <;> rfl

abbrev One := Env.extend "lock_inv.i" .int
abbrev Two := One.extend "lock_inv.j" .int
abbrev Single := Env.extend "lock_inv.p" .int
def pairLocals := [("j","lock_inv.j"),("i","lock_inv.i")]
def singleLocal := [("p","lock_inv.p")]
def firstKey : Tm .empty Two .int := ⟨.var "lock_inv.i",.var rfl⟩
def secondKey : Tm .empty Two .int := ⟨.var "lock_inv.j",.var rfl⟩
def firstHeld := heldBy (Δ := Two) (w := "lock_inv.i") rfl rfl
def secondHeld := heldBy (Δ := Two) (w := "lock_inv.j") rfl rfl
def singleHeld := heldBy (Δ := Single) (w := "lock_inv.p") rfl rfl
def differs := Tm.not (Tm.eq firstKey secondKey)
def neitherPair := Tm.not (Tm.and firstHeld secondHeld)
def mutexTerm := Tm.imp differs neitherPair

theorem Sites.distinct (h : Sites st) :
    tr (k+5) .empty Two (checkCx st pairLocals) Lock.distinct = .ok ⟨.bool,differs⟩ := by
  let c := checkCx st pairLocals
  have sc : Scope c Two := ⟨h,rfl,rfl,rfl⟩
  have l : bvAt c (Lock.localVar "i" 1199).sp = none := by
    rw [bvAt,sc.unit]; erw [sc.sites.read (i := 1199) (j := 1200) (t := Proc) rfl]; rfl
  have r : bvAt c (Lock.localVar "j" 1204).sp = none := by
    rw [bvAt,sc.unit]; erw [sc.sites.read (i := 1204) (j := 1205) (t := Proc) rfl]; rfl
  have a : tr (k+3) .empty Two c (Lock.localVar "i" 1199) = .ok ⟨.int,firstKey⟩ :=
    sc.sites.localVar (k := k+1) (x := 1199) (v := "i") (w := "lock_inv.i") sc.unit rfl rfl rfl rfl
  have b : trAt (k+3) .empty Two c .int (Lock.localVar "j" 1204) = .ok secondKey := by
    rw [trAt.eq_def]
    change (do let t ← tr (k+2) .empty Two c (Lock.localVar "j" 1204); t.at .int "an expression") = _
    rw [sc.sites.localVar (x := 1204) sc.unit rfl rfl (w := "lock_inv.j") rfl (Δ := Two) rfl]; rfl
  change tr (k+5) .empty Two c _ = _
  rw [Lock.distinct,tr,sc.sites.plain.want,trBinary]
  simp only [l,r,a,Bind.bind,Except.bind]
  erw [b]; rfl

theorem Sites.mutex (h : Sites st) :
    tr (k+22) .empty Two (checkCx st pairLocals) Lock.mutex = .ok ⟨.bool,mutexTerm⟩ := by
  let c := checkCx st pairLocals
  have sc : Scope c Two := ⟨h,rfl,rfl,rfl⟩
  have i := h.call (k := k) (Δ := Two)
    (show Argument pairLocals 1212 "i" "lock_inv.i" from ⟨rfl,rfl,rfl,rfl,rfl⟩) rfl rfl rfl
  have j := h.call (k := k) (Δ := Two)
    (show Argument pairLocals 1231 "j" "lock_inv.j" from ⟨rfl,rfl,rfl,rfl,rfl⟩) rfl rfl rfl
  have pair : tr (k+17) .empty Two c both = .ok ⟨.bool,Tm.and firstHeld secondHeld⟩ :=
    sc.logic true ⟨1211,1247⟩ rfl rfl i j
  have neg : tr (k+19) .empty Two c (.mk (.unary .not both) ⟨1210,1247⟩) =
      .ok ⟨.bool,neitherPair⟩ := by
    rw [tr,sc.sites.plain.want]
    erw [booleanAt pair]; rfl
  exact sc.logic false ⟨1199,1247⟩ rfl rfl (h.distinct (k := k+14)) neg

end Pipeline.Surface.Tr.Fragment.Whole.Records.Lock
