import Pipeline.Surface.Tr.RecordChoice.Arms

/-! Experimental #248. Construct derivations from syntax and checker reads.
These functions never call the translator. Depth bounds the search only. -/
namespace Pipeline.Surface.Tr.RecordChoice
open _root_.Surface TypedTLA Fragment.Calls

abbrev Evidence (P : Prop) := Option (PLift P)

def plain (cx : Cx) (s : Span) : Evidence (Plain cx s) :=
  match h : cx.wantAtRec cx.unit s with
  | none => some ⟨h⟩
  | _ => none

def scalar (cx : Cx) (s : Span) : Evidence (bvAt cx s = none) :=
  match bvAt cx s with
  | none => some ⟨rfl⟩
  | _ => none

def typed (Δ : TyEnv) (x : Var) (t : Ty) : Evidence (Δ x = some t) :=
  if h : Δ x = some t then some ⟨h⟩ else none

def receiver (cx : Cx) (Δ : TyEnv) (s : Span) : Evidence (SelfAt cx Δ s) :=
  match plain cx s, typed Δ "self" S with
  | some pl, some ty =>
    if h : cx.self = some "self" then some ⟨⟨pl.down,h,ty.down⟩⟩ else none
  | _, _ => none

def declared (p : Pair) (cx : Cx) (s : Span) :
    Evidence (cx.tyAtRec cx.unit s = some (.def_ p.id)) :=
  match cx.tyAtRec cx.unit s with
  | some (.def_ id) => if eq : id = p.id then some ⟨by rw [eq]⟩ else none
  | _ => none

def atom (cx : Cx) (Δ : TyEnv) : (k : Nat) → (e : SExpr) →
    Option { t : T Δ .int // Form cx Δ k e ⟨.int,t⟩ }
  | _+1, .mk (.int n) s => do
    let pl ← plain cx s
    let sc ← scalar cx s
    return ⟨_,.int n pl.down sc.down⟩
  | _+2, .mk (.path path) s => do
    let pl ← plain cx s
    match res : cx.resAtRec cx.unit path.span with
    | some (.local_ x) =>
      match name : cx.locals.lookup x with
      | some v =>
        let ty ← typed Δ v .int
        return ⟨_,.localVar pl.down res name ty.down⟩
      | _ => none
    | _ => none
  | _, _ => none

def number (p : Pair) (cx : Cx) (Δ : TyEnv) : Nat → (k : Nat) → (e : SExpr) →
    Option { t : T Δ .int // Num p cx Δ k e t }
  | _+1, k+3, .mk (.field (.mk .selfValue b) x) s => do
    let pl ← plain cx s
    let base ← receiver cx Δ b
    let ty ← declared p cx b
    let right := p.b.name == x.text
    if hit : p.fields.findIdx? (·.name == x.text) = some right.toNat then
      return ⟨_,.field pl.down base.down ty.down hit⟩
    else none
  | d+1, k+3, .mk (.binary op l r) s => do
    let pl ← plain cx s
    let lhs ← scalar cx l.sp
    let rhs ← scalar cx r.sp
    let b ← number p cx Δ d k r
    match ho : op with
    | .add =>
      let a ← number p cx Δ d k l
      return ⟨Tm.add a.val b.val,by rw [ho]; exact .arith false pl.down a.property b.property lhs.down rhs.down⟩
    | .sub =>
      let a ← number p cx Δ d (k+1) l
      return ⟨Tm.sub a.val b.val,by rw [ho]; exact .arith true pl.down a.property b.property lhs.down rhs.down⟩
    | _ => none
  | _, k, e => do
    let t ← atom cx Δ k e
    return ⟨_,.simple t.property⟩

private instance : DecidableEq Span := fun a b =>
  match a, b with
  | ⟨l,h⟩, ⟨i,j⟩ =>
    if eq : l = i ∧ h = j then Decidable.isTrue (by simp [eq.1,eq.2])
    else Decidable.isFalse (by simpa using eq)

/-- Pure comparisons with positional integer arguments, for instance
both min and max. Each branch retains its own resolution site. -/
def conditional (cx : Cx) (Δ : TyEnv) : (k : Nat) → (e : SExpr) →
    Option { t : T Δ .int // Form cx Δ k e ⟨.int,t⟩ }
  | k+5, .mk (.if_ (.mk (.binary .lt l r) c) (.mk [] yes _)
        (some (.mk (.block (.mk [] no inner)) q))) s => do
    let pl ← plain cx s
    let block ← plain cx q
    let cond ← plain cx c
    let lhs ← scalar cx l.sp
    let rhs ← scalar cx r.sp
    let a ← atom cx Δ k l
    let b ← atom cx Δ k r
    let y ← atom cx Δ (k+2) yes
    let n ← atom cx Δ (k+1) no
    match read : cx.tyAtRec cx.unit s with
    | some .int =>
      if eq : inner = q then
        return ⟨Tm.ite (Tm.lt a.val b.val) y.val n.val,by
          rw [eq]
          exact .chooseInt pl.down read block.down
            (.less cond.down lhs.down rhs.down a.property b.property) y.property n.property⟩
      else none
    | _ => none
  | _, _ => none

end Pipeline.Surface.Tr.RecordChoice
