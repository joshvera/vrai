import Pipeline.Surface.Tr.CarTalk.Arithmetic

/-! Translate the conditional once for both scopes. The recursive subterm
is supplied by the call rules, with the surrounding function environment. -/

namespace Pipeline.Surface.Tr.CarTalk
open _root_.Surface TypedTLA

variable {p : Power} {cx : Cx} {k : Nat} {Φ : FnTyEnv} {Γ : TyEnv}

structure Locals (cx : Cx) (Φ : FnTyEnv) (Γ : TyEnv) where
  base : Tm Φ Γ .int
  exp : Tm Φ Γ .int
  baseName : String
  expName : String
  unit : cx.unit = 0
  first : cx.locals.lookup "base" = some baseName
  second : cx.locals.lookup "exp" = some expName
  x : Tm.var (Φ := Φ) (Γ := Γ) baseName = .ok ⟨.int,base⟩
  y : Tm.var (Φ := Φ) (Γ := Γ) expName = .ok ⟨.int,exp⟩

def Power.step (p : Power) (base exp nested : Tm Φ Γ .int) :=
  Tm.ite (Tm.eq exp (Tm.intLit 0)) (Tm.intLit p.initial)
    (if p.multiply then Tm.mul base nested else Tm.add base nested)

def Power.args (p : Power) (base exp : Tm Φ Γ .int) :=
  Tm.pair base (Tm.sub exp (Tm.intLit p.decrement))

theorem Reads.packed (h : Reads p cx.st) (a : Locals cx Φ Γ) :
    trAt (k+5) Φ Γ cx .int (ref "base" ⟨1791,1795⟩) = .ok a.base ∧
    trAt (k+5) Φ Γ cx .int p.pred = .ok (Tm.sub a.exp (Tm.intLit p.decrement)) := by
  refine ⟨atInt (h.localAt (sp := ⟨1791,1795⟩) a.unit h.base a.first a.x),?_⟩
  have x := h.localAt (k := k) (sp := ⟨1797,1800⟩) a.unit h.exp a.second a.y
  have y := atInt (h.num (Φ := Φ) (Γ := Γ) (k := k) (sp := ⟨1803,1804⟩)
    (n := p.decrement) a.unit (by decide))
  exact atInt (h.minus (r := lit p.decrement ⟨1803,1804⟩) _ (h.scalar a.unit (by decide))
    (h.scalar (sp := ⟨1803,1804⟩) a.unit (by decide)) x y)

theorem Reads.body {nested : Tm Φ Γ .int} (h : Reads p cx.st) (a : Locals cx Φ Γ)
    (call : tr (k+5) Φ Γ cx p.again = .ok ⟨.int,nested⟩) :
    tr (k+12) Φ Γ cx p.body = .ok ⟨.int,p.step a.base a.exp nested⟩ := by
  have check : trAt (k+11) Φ Γ cx .bool test = .ok (Tm.eq a.exp (Tm.intLit 0)) := by
    have l := h.localAt (k := k+6) (sp := ⟨1758,1761⟩) a.unit h.cond a.second a.y
    have r := atInt (h.num (Φ := Φ) (Γ := Γ) (k := k+6) (sp := ⟨1765,1766⟩)
      (n := 0) a.unit (by decide))
    exact atBool (h.equal _ (h.scalar a.unit (by decide)) (h.scalar a.unit (by decide)) l r)
  have yes : trBlockAt (k+11) Φ Γ cx .int [] (lit p.initial ⟨1769,1770⟩) =
      .ok (Tm.intLit p.initial) := by
    have num := h.num (Φ := Φ) (Γ := Γ) (k := k+8) (sp := ⟨1769,1770⟩)
      (n := p.initial) a.unit (by decide)
    simp only [trBlockAt,trBlock,num]; rfl
  have no : trAt (k+11) Φ Γ cx .int
      (.mk (.block (.mk [] p.product ⟨1778,1807⟩)) ⟨1778,1807⟩) =
      .ok (if p.multiply then Tm.mul a.base nested else Tm.add a.base nested) := by
    have l := atInt (h.localAt (k := k+3) (sp := ⟨1780,1784⟩) a.unit h.factor a.first a.x)
    have op : tr (k+8) Φ Γ cx p.product =
        .ok ⟨.int,if p.multiply then Tm.mul a.base nested else Tm.add a.base nested⟩ :=
      h.arith (r := p.again) p.multiply _ (h.scalar a.unit (by decide))
        (h.scalar (sp := ⟨1787,1805⟩) a.unit (by decide)) l (atInt call)
    apply atInt
    rw [tr.eq_def]
    simp only [h.plain cx rfl,trBlock,op]
  have checked : cx.tyAt ⟨1755,1807⟩ = .ok .int := by
    rw [Cx.tyAt,Cx.checkTy,h.typeAt a.unit (h.numbers _ (by decide))]; rfl
  unfold Power.body
  rw [tr.eq_def]
  simp only [h.plain cx rfl,checked]
  change (do
    let c ← trAt (k+11) Φ Γ cx .bool test
    let y ← trBlockAt (k+11) Φ Γ cx .int [] (lit p.initial ⟨1769,1770⟩)
    let n ← trAt (k+11) Φ Γ cx .int (.mk (.block (.mk [] p.product ⟨1778,1807⟩)) ⟨1778,1807⟩)
    pure (⟨.int,Tm.ite c y n⟩ : STm Φ Γ)) = _
  rw [check,yes,no]; rfl

end Pipeline.Surface.Tr.CarTalk
