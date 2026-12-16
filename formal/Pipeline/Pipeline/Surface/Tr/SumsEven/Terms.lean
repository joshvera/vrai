import Pipeline.Surface.Tr.SumsEven.Source

/-! The two closed predicates, including the constant expansion, call-site
argument and separate binder scopes. -/

namespace Pipeline.Surface.Tr.SumsEven
open _root_.Surface TypedTLA RangeState

def root (st : Check.St) (name : String) : Cx :=
  { st, unit := 0, key := name, fn := name, stack := [name] }

def caller (st : Check.St) := (root st "t1").bind "x"
def helperCx (st : Check.St) := ({ root st "even" with stack := ["even","t1"] } : Cx).bind "x"

abbrev outer := RangeState.Closed.extend "t1.x" .int
abbrev inner := outer.extend "even.x" .int

def arg : T outer .int :=
  let x : T outer .int := ⟨.var "t1.x",.var rfl⟩
  Tm.add x x

def Inputs.body (p : Inputs) : T inner .bool :=
  let x : T inner .int := ⟨.var "even.x",.var rfl⟩
  Tm.eq (Tm.mod x (Tm.intLit p.divisor)) (Tm.intLit 0)

def Inputs.lower (p : Inputs) : T RangeState.Closed .bool := Tm.le (Tm.intLit 0) (Tm.intLit p.limit)
def Inputs.domain (p : Inputs) : T RangeState.Closed (.set .int) :=
  Tm.rangeSet (Tm.intLit 0) (Tm.intLit p.limit)
def Inputs.applied (p : Inputs) : T outer .bool := Tm.letIn "even.x" arg p.body
def Inputs.universal (p : Inputs) : T RangeState.Closed .bool := Tm.forallIn "t1.x" p.domain p.applied

variable {p : Inputs} {st : Check.St} {cx : Cx} {k : Nat} {env : TyEnv}
  {sp : Span} {n : Int}

theorem Tables.noWant (h : Tables p st) (cx : Cx) (eq : cx.st = st) (sp : Span) :
    cx.wantAtRec cx.unit sp = none := by
  rw [Cx.wantAtRec,eq]
  simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_of_isEmpty h.want,
    Std.HashMap.getElem?_of_isEmpty h.monoWant]
  rfl

theorem Tables.read (h : Tables p cx.st) (u : cx.unit = 0)
    (site : (sp.lo,sp.hi) ∈ integers) : cx.tyAtRec cx.unit sp = some .int := by
  rw [Cx.tyAtRec,u,h.ints _ site]
  simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_of_isEmpty h.monoTy]
  rfl

theorem Tables.noBits (h : Tables p cx.st) (u : cx.unit = 0)
    (site : (sp.lo,sp.hi) ∈ integers) : bvAt cx sp = none := by
  rw [bvAt,h.read u site]; rfl

theorem Tables.num (h : Tables p cx.st) (u : cx.unit = 0)
    (site : (sp.lo,sp.hi) ∈ integers) :
    trAt (k+2) .empty env cx .int (lit n sp) = .ok (Tm.intLit n) := by
  simp only [lit,trAt,tr,h.noWant cx rfl,h.noBits u site]
  rfl

theorem Tables.lookup {r : Check.Res} (h : Tables p cx.st) (u : cx.unit = 0)
    (hit : cx.st.resAt.get? (0,sp.lo,sp.hi) = some r) :
    cx.resAtRec cx.unit sp = some r := by
  rw [Cx.resAtRec,u,hit]
  simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_of_isEmpty h.monoRes]
  rfl

theorem Tables.variableAt {x : String} (h : Tables p cx.st) (u : cx.unit = 0)
    (hit : cx.st.resAt.get? (0,sp.lo,sp.hi) = some (.local_ "x"))
    (name : cx.locals.lookup "x" = some x) (v : T env .int)
    (ok : Tm.var (Φ := .empty) (Γ := env) x = .ok ⟨.int,v⟩) :
    trAt (k+3) .empty env cx .int (ref "x" sp) = .ok v := by
  apply asInt
  simp only [ref,tr,h.noWant cx rfl,path,trPath,Cx.res,h.lookup u hit,
    Bind.bind,Except.bind,pure,Except.pure,name]
  exact ok

theorem bindOk {α β : Type} (a : α) (f : α → E β) : (Except.ok a >>= f) = f a := rfl

theorem Tables.limitAt (h : Tables p cx.st) (u : cx.unit = 0) (clear : cx.consts = [])
    (site : (sp.lo,sp.hi) ∈ integers)
    (hit : cx.st.resAt.get? (0,sp.lo,sp.hi) = some (.const "MAX_NAT")) :
    trAt (k+6) .empty env cx .int (ref "MAX_NAT" sp) = .ok (Tm.intLit p.limit) := by
  let own := { cx with unit := 0, locals := [], self := none, consts := ["MAX_NAT"] }
  have num : trAt (k+2) .empty env own .int p.value = .ok (Tm.intLit p.limit) :=
    Tables.num (cx := own) h rfl (by decide)
  have dest : trDest (k+3) .empty env own .int .int p.value = .ok (Tm.intLit p.limit) := by
    rw [trDest.eq_def]
    simp only [h.noWant own rfl,num]
    rfl
  apply asInt
  simp only [ref,tr,h.noWant cx rfl,path]
  rw [trPath.eq_def]
  have resolved : cx.res sp = .ok (.const "MAX_NAT") := by rw [Cx.res,h.lookup u hit]; rfl
  have checked : cx.checkTy sp = .ok .int := by rw [Cx.checkTy,h.read u site]; rfl
  simp only [resolved,bindOk]
  rw [h.constant,clear,Cx.tyAt,checked]
  change (do let v ← trDest (k+3) .empty env own .int .int p.value; pure (⟨.int,v⟩ : STm .empty env)) = _
  rw [dest]; rfl

variable {l r : SExpr} {v w : T env .int}

private theorem binaryInt (op : _root_.Surface.BinaryOp) (sp : Span) (h : Tables p cx.st)
    (lt : bvAt cx l.sp = none) (rt : bvAt cx r.sp = none)
    (hl : trAt k .empty env cx .int l = .ok v) (hr : trAt k .empty env cx .int r = .ok w)
    (kind : op = .ge ∨ op = .add ∨ op = .rem) :
    tr (k+2) .empty env cx (bin op l r sp) =
      .ok (match op with
        | .ge => ⟨.bool,Tm.le w v⟩
        | .add => ⟨.int,Tm.add v w⟩
        | _ => ⟨.int,Tm.mod v w⟩) := by
  unfold bin
  rw [tr.eq_def]
  simp only [h.noWant cx rfl]
  rcases kind with rfl | rfl | rfl <;> unfold trBinary <;> rw [lt,rt,hl,hr] <;> rfl

private theorem equalInt (sp : Span) (h : Tables p cx.st)
    (lt : bvAt cx l.sp = none) (rt : bvAt cx r.sp = none)
    (hl : tr k .empty env cx l = .ok ⟨.int,v⟩) (hr : trAt k .empty env cx .int r = .ok w) :
    tr (k+2) .empty env cx (bin .eq l r sp) = .ok ⟨.bool,Tm.eq v w⟩ := by
  unfold bin
  rw [tr.eq_def]
  simp only [h.noWant cx rfl]
  unfold trBinary
  rw [lt,rt,hl]
  change (do let b ← trAt k .empty env cx .int r; pure (⟨.bool,Tm.eq v b⟩ : STm .empty env)) = _
  rw [hr]
  rfl

theorem Tables.nonnegative (h : Tables p st) :
    tr 998 .empty RangeState.Closed (root st "max_nat_is_natural") nonneg = .ok ⟨.bool,p.lower⟩ := by
  let c := root st "max_nat_is_natural"
  have a : Tables p c.st := h
  have l := a.limitAt (env := RangeState.Closed) (k := 990) (sp := ⟨448,455⟩)
    rfl rfl (by decide) h.bound
  have r := a.num (env := RangeState.Closed) (k := 994) (sp := ⟨459,460⟩) (n := 0) rfl (by decide)
  exact binaryInt .ge _ a (a.noBits rfl (by decide)) (a.noBits rfl (by decide)) l r (.inl rfl)

theorem Tables.rangeTerm (h : Tables p st) :
    tr 995 .empty RangeState.Closed (root st "t1") interval = .ok ⟨.set .int,p.domain⟩ := by
  let c := root st "t1"
  have a : Tables p c.st := h
  have l := a.num (env := RangeState.Closed) (k := 992) (sp := ⟨576,577⟩) (n := 0) rfl (by decide)
  have r := a.limitAt (env := RangeState.Closed) (k := 988) (sp := ⟨580,587⟩)
    rfl rfl (by decide) h.upper
  unfold interval
  rw [tr.eq_def]
  simp only [a.noWant (root st "t1") rfl]
  rw [show trAt 994 .empty RangeState.Closed (root st "t1") .int (lit 0 ⟨576,577⟩) = _ from l,
      show trAt 994 .empty RangeState.Closed (root st "t1") .int (ref "MAX_NAT" ⟨580,587⟩) = _ from r]
  rfl

def xBound : T outer .int := ⟨.var "t1.x",.var rfl⟩
def xParam : T inner .int := ⟨.var "even.x",.var rfl⟩

theorem Tables.argument (h : Tables p st) :
    tr (k+5) .empty outer (caller st) double = .ok ⟨.int,arg⟩ := by
  have a : Tables p (caller st).st := h
  have l := a.variableAt (k := k) (sp := ⟨595,596⟩) (x := "t1.x") rfl h.left rfl xBound rfl
  have r := a.variableAt (k := k) (sp := ⟨599,600⟩) (x := "t1.x") rfl h.right rfl xBound rfl
  exact binaryInt .add _ a (a.noBits rfl (by decide)) (a.noBits rfl (by decide)) l r (.inr (.inl rfl))

theorem Tables.helperBody (h : Tables p st) :
    tr (k+7) .empty inner (helperCx st) p.test = .ok ⟨.bool,p.body⟩ := by
  have a : Tables p (helperCx st).st := h
  have rem : tr (k+5) .empty inner (helperCx st)
      (bin .rem (ref "x" ⟨370,371⟩) (lit p.divisor ⟨374,375⟩) ⟨370,375⟩) =
      .ok ⟨.int,Tm.mod xParam (Tm.intLit p.divisor)⟩ := by
    have l := a.variableAt (k := k) (sp := ⟨370,371⟩) (x := "even.x") rfl h.param rfl xParam rfl
    have r := a.num (env := inner) (k := k+1) (sp := ⟨374,375⟩) (n := p.divisor) rfl (by decide)
    exact binaryInt (r := lit p.divisor ⟨374,375⟩) .rem _ a (a.noBits rfl (by decide))
      (a.noBits (sp := ⟨374,375⟩) rfl (by decide)) l r (.inr (.inr rfl))

  have zero := a.num (env := inner) (k := k+3) (sp := ⟨379,380⟩) (n := 0) rfl (by decide)
  exact equalInt _ a (a.noBits (sp := ⟨370,375⟩) rfl (by decide)) (a.noBits rfl (by decide)) rem zero

end Pipeline.Surface.Tr.SumsEven
