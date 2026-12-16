import Pipeline.Surface.Tr.Whole.Lock.Terms

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Lock
open _root_.Surface TypedTLA
open Witness (ident path ty)
open Threads (domain)

variable {cx : Cx} {Δ : TyEnv} {k : Nat} {st : Check.St}

theorem Sites.literal (h : Sites cx.st) {x} (n : Int)
    (unit : cx.unit = 0) (site : types.lookup (x,x+1) = some .int) :
    trAt (k+2) .empty Δ cx .int (num n x) = .ok (Tm.intLit n) := by
  have bv : bvAt cx ⟨x,x+1⟩ = none := by rw [bvAt,unit,h.read site]; rfl
  simp only [num,trAt,tr,h.plain.want,bv]; rfl

theorem Sites.bit (h : Sites cx.st) {x} (n : Int)
    (unit : cx.unit = 0) (site : types.lookup (x,x+1) = some .int) :
    trDest (k+3) .empty Δ cx Bit .int (num n x) = .ok (Tm.intLit n) := by
  rw [trDest,h.plain.want]
  exact h.literal n unit site

theorem Scope.test (c : Scope cx Δ) {x y} (n : Int) (sp : Span)
    (base : types.lookup (x,x+4) = some (.def_ 1))
    (lhs : types.lookup (x,x+9) = some Bit) (rhs : types.lookup (y,y+1) = some .int) :
    tr (k+5) .empty Δ cx (.mk (.binary .eq (flag x) (num n y)) sp) =
      .ok ⟨.bool,Tm.eq (Tm.snd c.base) (Tm.intLit n)⟩ := by
  have t : cx.checkTy (recv x).sp = .ok (.def_ 1) := by
    rw [Cx.checkTy,c.unit]; erw [c.sites.read base]; rfl
  have fs : cx.structFields (.def_ 1) = .ok fields := by rw [Cx.structFields,c.sites.slot]; rfl
  have read : readsHandler cx (.def_ 1) = .ok () := by rw [readsHandler,c.sites.plain.clear]; rfl
  have a : tr (k+3) .empty Δ cx (flag x) = .ok ⟨.int,Tm.snd c.base⟩ := by
    rw [flag,tr,c.sites.plain.want]
    simp only [t,read,fs,Tables.row (cx := cx) c.sites.toTables,Bind.bind,Except.bind]
    erw [c.atSelf (k := k)]; rfl
  have l : bvAt cx (flag x).sp = none := by rw [bvAt,c.unit]; erw [c.sites.read lhs]; rfl
  have r : bvAt cx (num n y).sp = none := by rw [bvAt,c.unit]; erw [c.sites.read rhs]; rfl
  rw [tr,c.sites.plain.want,trBinary]
  simp only [l,r,a,Bind.bind,Except.bind]
  erw [c.sites.literal (Δ := Δ) (k := k+1) n c.unit rhs]; rfl

abbrev Closed : TyEnv := fun _ => none
def chart : Tm .empty Closed MapTy := Tm.mapOf "init.p" domain (phase 0)
def initAct : Ta .empty Closed State := Ta.ret (Tm.pair chart (Tm.intLit 1))

theorem Sites.initMap (h : Sites st) :
    trDest (k+9) .empty Closed (initRef.cx st) MapField MapTy initialMap = .ok chart := by
  let c := initRef.cx st
  have dom := Sites.binderDom (cx := c) (x := 465) (k := k) (Δ := Closed) h (by decide) rfl
  have tyMap : c.tyAt ⟨451,474⟩ = .ok MapTy := by
    rw [Cx.tyAt,Cx.checkTy]
    erw [Sites.read (cx := c) (i := 451) (j := 474) (t := MapField) h rfl]
    exact Tables.mapType (cx := c) h.toTables
  have value : trAt (k+6) .empty (Closed.extend "init.p" .int) (c.bind "p") Pc (tag "L0" 458) =
      .ok (Lock.phase 0) := by
    rw [trAt.eq_def]
    change (do let t ← tr (k+5) .empty (Closed.extend "init.p" .int) (c.bind "p") (tag "L0" 458)
               t.at Pc "an expression") = _
    erw [Sites.phase (cx := c.bind "p") (Δ := Closed.extend "init.p" .int)
      (k := k+3) (v := "L0") (x := 458) (i := 0) h rfl rfl rfl (.inl rfl)]
    rfl
  rw [trDest]; erw [h.plain.want (c := c) initialMap.sp]
  change trAt (k+8) .empty Closed c MapTy initialMap = _
  rw [trAt.eq_def]
  change (do let t ← tr (k+7) .empty Closed c initialMap; t.at MapTy "an expression") = _
  have term : tr (k+7) .empty Closed c initialMap = .ok ⟨MapTy,chart⟩ := by
    rw [initialMap,tr,h.plain.want (c := c)]
    simp only [tyMap,binder,Lock.localVar,path,ident,Bind.bind,Except.bind]
    erw [dom,value]; rfl
  rw [term]; rfl

theorem Sites.initBlock (h : Sites st) :
    trBlockA (k+13) .empty Closed (initRef.cx st) _ (Alg.act .empty State) (Out.top State) []
      initBody = .ok initAct := by
  let cx := initRef.cx st
  have layout := Sites.record (cx := cx) (i := 439) (j := 485) h rfl rfl
  have one := Sites.bit (cx := cx) (Δ := Closed) (k := k+6) (x := 482) h 1 rfl rfl
  have hit := Families.Records.construct (gs := initWrites) layout
    (.cons (.explicit (x := ident "pc" 447) rfl (h.initMap (k := k)))
      (.cons (.explicit (x := ident "lock" 476) rfl one) .nil)) (path "State" 439) []
  rw [trBlockA.eq_def]
  change trA (k+12) .empty Closed cx _ (Alg.act .empty State) (Out.top State) _ = _
  rw [trA.eq_def]
  dsimp only
  erw [hit]; rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.Lock
