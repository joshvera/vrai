import Elaboration
import TypedTLA.Mode

namespace F0029
open TypedTLA

def layout : Kind → Ty
  | .int => .int
  | .bool => .bool
  | .window => .pair .int .int

def encode : Value → Val
  | .int z => .int z
  | .bool b => .bool b
  | .window lo hi => .pair (encode lo) (encode hi)

def result : Option Value → EvalRes
  | none => .err
  | some v => .ok (encode v)

def liftScope (f : α → β) (ρ : Scope α) : Scope β :=
  fun x => (ρ x).map f

theorem lift_put (f : α → β) (ρ : Scope α) (x : String) (v : α) :
    liftScope f (put ρ x v) = put (liftScope f ρ) x (f v) := by
  funext y
  by_cases h : y = x <;> simp [put, liftScope, h]

variable {Γ : Scope Kind} {e : Term} {t : Kind}

/-- No lookup in a final recording state. The fixed helper is inlined
with a strict parameter binding. The argument stays in caller scope. -/
def Evidence.emit {Γ e t} : Evidence Γ e t → Expr
  | @Evidence.num _ z => .intLit z
  | @Evidence.flag _ b => .boolLit b
  | @Evidence.localVar _ _ x _ => .var x
  | @Evidence.bind _ _ _ x _ _ a b => .letIn x a.emit b.emit
  | .window a b => .pair a.emit b.emit
  | .first w => .fst w.emit
  | .second w => .snd w.emit
  | .positive a => .letIn "x" a.emit (.lt (.intLit 0) (.var "x"))
  | .join c a b => .ite c.emit a.emit b.emit

theorem Evidence.typed (w : Evidence Γ e t) :
    HasType (liftScope layout Γ) w.emit (layout t) := by
  induction w with
  | num => exact .intLit
  | flag => exact .boolLit
  | localVar hit => exact .var (by simp [liftScope, hit])
  | bind _ _ a b =>
    rw [lift_put] at b
    exact .letIn a b
  | window _ _ a b => exact .pair a b
  | first _ h => exact .fst h
  | second _ h => exact .snd h
  | positive _ a => exact .letIn a (.lt .intLit (.var (by simp [TyEnv.extend, layout])))
  | join _ _ _ c a b => exact .ite c a b

abbrev cfg : Cfg := { ints := .checked64 }

/-- Both success and failure, for arbitrary open environments. -/
def Agrees (e : Term) (code : Expr) : Prop :=
  ∀ ρ, evalM cfg FnEnv.empty (liftScope encode ρ) code = result (observe ρ e)

theorem Evidence.preserves (w : Evidence Γ e t) : Agrees e w.emit := by
  induction w with
  | @num _ z =>
    intro ρ
    simp only [emit, observe, evalM, cfg, IntMode.chk, inI64b, Bool.and_eq_true,
      decide_eq_true_eq]
    split <;> split <;> first | rfl | omega
  | flag => intro ρ; rfl
  | @localVar _ _ x _ =>
    intro ρ
    simp only [emit, observe, evalM, liftScope]
    cases ρ x <;> rfl
  | @bind _ a _ x _ _ _ _ ia ib =>
    intro ρ
    simp only [emit, observe, evalM, ia ρ]
    cases observe ρ a with
    | none => rfl
    | some v =>
      have h := ib (put ρ x v)
      rw [lift_put] at h
      exact h
  | @window _ a b _ _ ia ib =>
    intro ρ
    simp only [emit, observe, evalM, ia ρ, ib ρ]
    cases observe ρ a <;> cases observe ρ b <;> rfl
  | @first _ a _ ih | @second _ a _ ih =>
    intro ρ
    simp only [emit, observe, evalM, ih ρ]
    cases observe ρ a with
    | none => rfl
    | some v => cases v <;> rfl
  | @positive _ a _ ih =>
    intro ρ
    simp only [emit, observe, evalM, ih ρ]
    cases observe ρ a with
    | none => rfl
    | some v => cases v <;> rfl
  | @join _ c _ _ _ _ _ _ ic ia ib =>
    intro ρ
    simp only [emit, observe, evalM, ic ρ, ia ρ, ib ρ]
    cases observe ρ c with
    | none => rfl
    | some v =>
      cases v with
      | bool b => cases b <;> rfl
      | _ => rfl

def translate (Γ : Scope Kind) (e : Term) : Option (Kind × Expr) := do
  let ⟨t, w⟩ ← elaborate Γ e
  return (t, w.emit)

/-- No translator, evidence, or target premise. -/
theorem endToEnd (h : Valid Γ e t) :
    ∃ code, translate Γ e = some (t, code) ∧
      HasType (liftScope layout Γ) code (layout t) ∧ Agrees e code := by
  obtain ⟨w, hw⟩ := h.complete
  exact ⟨w.emit, by simp [translate, hw], w.typed, w.preserves⟩

theorem accepted {code} (h : translate Γ e = some (t, code)) :
    Valid Γ e t ∧ HasType (liftScope layout Γ) code (layout t) ∧ Agrees e code := by
  cases he : elaborate Γ e with
  | none => simp [translate, he] at h
  | some p =>
    obtain ⟨u, w⟩ := p
    simp [translate, he] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨w.valid, w.typed, w.preserves⟩

end F0029
