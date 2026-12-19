import Production

/-! Declaration boundary for the M1 producer. A source selector reads raw
declarations only. Provenance is indexed by the selector and request, so a
body checked for another owner cannot serve as evidence for this one. -/
namespace F0029.Raw.Provider
open Surface Slice

structure Location where
  unit : Nat
  file : String
  item : Nat

def Location.read (q : Location) (g : Graph) : Option Item := do
  let f ← g.files[q.unit]?
  guard (f.path = q.file)
  f.ast.items[q.item]?

structure Body where
  params : List Param
  result : TypeExpr
  value : Expr

abbrev Select (K : Type) := K → Option Body

def scalar : TypeExpr → Option Scalar
  | .mk (.path ⟨[x], _⟩ []) _ =>
    match x.text with
    | "Bool" => some .bool
    | "Int" => some .int
    | "Nat" => some .nat
    | _ => none
  | _ => none

inductive Formals : List Param → Env → Prop where
  | nil : Formals [] empty
  | cons {x : Ident} : scalar ty = some k → Formals rest Γ → Γ x.text = none →
      Formals (.mk x ty p :: rest) (put Γ x.text k)

def scope : List Param → Option Env
  | [] => some empty
  | .mk x ty _ :: rest => do
    let k ← scalar ty
    let Γ ← scope rest
    guard (Γ x.text = none)
    return put Γ x.text k

theorem scope_iff : scope ps = some Γ ↔ Formals ps Γ := by
  constructor
  · induction ps generalizing Γ with
    | nil =>
      intro h
      cases Option.some.inj h
      exact .nil
    | cons p rest ih =>
      cases p with
      | mk x ty sp =>
        intro h
        obtain ⟨k, kt, next⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨Δ, hs, out⟩ := Option.bind_eq_some_iff.mp next
        by_cases fresh : Δ x.text = none
        · have eq : put Δ x.text k = Γ := by simpa [guard, fresh] using out
          exact eq ▸ Formals.cons kt (ih hs) fresh
        · simp [guard, fresh, failure] at out
  · intro h
    induction h with
    | nil => rfl
    | cons kt _ fresh ih => simp [scope, kt, ih, guard, fresh]

structure Context where
  body : Body
  env : Env
  dst : Scalar

variable {K : Type} {s : Select K} {q : K}

structure Origin (s : Select K) (q : K) (c : Context) : Prop where
  selected : s q = some c.body
  parameters : Formals c.body.params c.env
  result : scalar c.body.result = some c.dst

def prepare (s : Select K) (q : K) : Option Context := do
  let b ← s q
  return ⟨b, ← scope b.params, ← scalar b.result⟩

theorem prepare_iff : prepare s q = some c ↔ Origin s q c := by
  cases c with
  | mk b Γ dst =>
    constructor
    · intro h
      obtain ⟨_, sel, next⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, ps, next⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨_, ty, eq⟩ := Option.bind_eq_some_iff.mp next
      cases Option.some.inj eq
      exact ⟨sel, scope_iff.mp ps, ty⟩
    · rintro ⟨sel, ps, ty⟩
      simp [prepare, sel, scope_iff.mpr ps, ty]

/-- Both clients consume this exact producer, with no supplied environment,
checker trace, row callbacks, type table or depth argument. -/
def provide (s : Select K) (q : K) : Option (Ty × TypedTLA.Expr) := do
  let c ← prepare s q
  compile c.env (some (.scalar c.dst)) c.body.value

def Source (s : Select K) (q : K) (t : Ty) : Prop :=
  ∃ c i, Origin s q c ∧ Reads c.env (some (.scalar c.dst)) c.body.value t i

theorem provide_iff : (∃ code, provide s q = some (t, code)) ↔ Source s q t := by
  constructor
  · rintro ⟨code, ok⟩
    obtain ⟨c, sel, run⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨i, src⟩ := compile_iff.mp ⟨code, run⟩
    exact ⟨c, i, prepare_iff.mp sel, src⟩
  · rintro ⟨c, i, sel, src⟩
    obtain ⟨code, run⟩ := compile_iff.mpr ⟨i, src⟩
    exact ⟨code, by simp [provide, prepare_iff.mpr sel, run]⟩

-- A Nat read can still be Nat when the declaration wants Int. The two
-- types have the same core layout. Do not force equality of Surface types.
theorem fits_shape (ok : Fits t w) (h : w = some d) : t.shape = d.shape := by
  subst w
  rcases ok with bad | same | ⟨rfl, same⟩
  · contradiction
  · cases Option.some.inj same
    rfl
  · cases Option.some.inj same
    rfl

theorem declared_shape (src : Reads Γ w e t i) (h : w = some d) : t.shape = d.shape := by
  induction src with
  | int ok | neg ok _ _ | bool ok | localVar _ ok | one ok => exact fits_shape ok h
  | nat | negZero | narrow | nil => cases Option.some.inj h; rfl
  | block _ ih | bind _ _ _ ih => exact ih h
  | fork _ _ _ hints joined _ ia _ =>
    cases hints with
    | first =>
      have eq := ia h
      cases joined <;> exact eq
    | later late => rw [late.1] at h; contradiction

theorem provided (ok : provide s q = some (t, code)) :
    ∃ c, Origin s q c ∧
      (∃ i, Reads c.env (some (.scalar c.dst)) c.body.value t i) ∧
      TypedTLA.HasType (liftScope layout (locals c.env)) code (layout c.dst.kind) ∧
      ∀ ρ result,
        TypedTLA.evalM cfg TypedTLA.FnEnv.empty (liftScope encode ρ) code = result ↔
        ∃ r, Observes c.env (some (.scalar c.dst)) c.body.value t ρ r ∧
          outcome t.shape r = result := by
  obtain ⟨c, sel, run⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨i, src⟩, typed, meaning⟩ := compiled run
  rw [declared_shape src rfl] at typed
  exact ⟨c, prepare_iff.mp sel, ⟨i, src⟩, typed, meaning⟩

end F0029.Raw.Provider
