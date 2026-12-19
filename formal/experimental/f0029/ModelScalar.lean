import Specialization
import RowAccount
import TypedTLA.TypingM
import Pipeline.Surface.Limits

abbrev F0029.machineCfg : TypedTLA.Cfg := { ints := .checked64, fuel := Pipeline.Surface.recDepth }

/- Raw scalar evaluation in an arbitrary model environment. A model can
supply a record or a fault even at a scalar lookup. Do not assume that
every starting state is well typed or project a bad value away. -/
namespace F0029.Raw
open TypedTLA

def natHint : Option Ty → Bool
  | some (.scalar .nat) => true
  | _ => false

def naturals (Γ : Env) (x : String) := decide (Γ x = some .nat)

def enter (ns : String → Bool) (x : String) (b : Bool) :=
  fun y => if y = x then b else ns y

/-- A let RHS has no destination. Only a Nat local, or two Nat arms,
can make its unannotated result a Nat in this fragment. -/
def natural (ns : String → Bool) : Surface.Expr → Bool
  | .mk (.path ⟨[x],_⟩) _ => ns x.text
  | .mk (.block (.mk [] a _)) _ => natural ns a
  | .mk (.block (.mk [.let_ (.mk (.path ⟨[x],_⟩) _) none a _] b _)) _ =>
    natural (enter ns x.text (natural ns a)) b
  | .mk (.if_ _ (.mk [] a _) (some b)) _ => natural ns a && natural ns b
  | _ => false

def literal (z : Int) : EvalRes :=
  if -9223372036854775808 ≤ z ∧ z ≤ 9223372036854775807 then .ok (.int z) else .err

def nonnegative : Val → EvalRes
  | .int z => if 0 ≤ z then .ok (.int z) else .err
  | _ => .err

/-- Directly on source syntax. No checker, conversion log or translated
expression. Destination narrowing happens only on the selected path. -/
def observeRaw (ns : String → Bool) (dst : Bool) (ρ : ValEnv) : Surface.Expr → EvalRes
  | .mk (.int z) _ => literal z
  | .mk (.unary .neg (.mk (.int z) _)) _ => literal (-z)
  | .mk (.bool b) _ => .ok (.bool b)
  | .mk (.path ⟨[x],_⟩) _ =>
    match ρ x.text with
    | none => .err
    | some v => if dst && !ns x.text then nonnegative v else .ok v
  | .mk (.block (.mk [] a _)) _ => observeRaw ns dst ρ a
  | .mk (.block (.mk [.let_ (.mk (.path ⟨[x],_⟩) _) none a _] b _)) _ =>
    match observeRaw ns false ρ a with
    | .ok v => observeRaw (enter ns x.text (natural ns a)) dst (ρ.extend x.text v) b
    | .err => .err
  | .mk (.if_ g (.mk [] a _) (some b)) _ =>
    match observeRaw ns false ρ g with
    | .ok (.bool true) => observeRaw ns dst ρ a
    | .ok (.bool false) => observeRaw ns dst ρ b
    | _ => .err
  | .mk (.seq []) _ => .ok (.seq [])
  | .mk (.seq [.mk (.int z) _]) _ =>
    match literal z with | .ok v => .ok (.seq [v]) | .err => .err
  | _ => .err

theorem enter_naturals (Γ : Env) (x : String) (k : Scalar) :
    enter (naturals Γ) x (natHint (some (.scalar k))) = naturals (put Γ x k) := by
  funext y
  by_cases h : y = x <;> cases k <;> simp [enter, naturals, put, h, natHint]

theorem sibling_nat (w : Option Ty) (t : Ty) : natHint (sibling w t) = natHint w := by
  cases w with
  | some => rfl
  | none => cases t with
    | seqInt => rfl
    | scalar k => cases k <;> rfl

theorem Order.nat (o : Order w a u v wa wb) :
    natHint wa = natHint w ∧ natHint wb = natHint w := by
  cases o with
  | first => exact ⟨rfl, sibling_nat _ _⟩
  | later => exact ⟨sibling_nat _ _, rfl⟩

theorem Checked.natural_type (c : Checked Γ w e t) (hw : natHint w = false) :
    natural (naturals Γ) e = natHint (some t) := by
  induction c with
  | int | bool | neg | nil | one => rfl
  | nat | negZero | narrow => contradiction
  | localVar x k h _ => cases k <;> simp [natural, path, naturals, h, natHint]
  | block _ ih => exact ih hw
  | bind _ _ _ a b =>
    rw [binding, natural, a rfl, enter_naturals]
    exact b hw
  | same _ _ _ o _ a b | left _ _ _ o _ a b | right _ _ _ o _ a b =>
    rw [branch, natural, a (o.nat.1.trans hw), b (o.nat.2.trans hw)] <;> simp [natHint]

theorem literal_correct (z : Int) : IntMode.checked64.chk z = literal z := by
  simp [IntMode.chk, inI64b, literal]

theorem narrowAt (ρ : ValEnv) (x : String) :
    evalM machineCfg δ ρ (Mark.narrow.emit (.var x)) =
      match ρ x with | some v => nonnegative v | none => .err := by
  rw [Mark.emit, evalM, evalM]
  cases ρ x with
  | none => rfl
  | some v =>
    cases v <;> try rfl
    rename_i z
    by_cases h : 0 ≤ z <;> simp [evalM, ValEnv.extend, nonnegative, h, IntMode.chk, inI64b] <;> rfl

theorem Checked.in_model (c : Checked Γ w e t) (ρ : ValEnv) :
    evalM machineCfg δ ρ (lower c) = observeRaw (naturals Γ) (natHint w) ρ e := by
  unfold lower
  induction c generalizing ρ with
  | int | nat | neg => exact literal_correct _
  | negZero | bool | nil => rfl
  | one z _ =>
    by_cases h : -9223372036854775808 ≤ z ∧ z ≤ 9223372036854775807 <;>
      simp [plan, Slice.Plan.emit, evalM, IntMode.chk, inI64b, literal, observeRaw, h]
  | @localVar Γ w _ _ x k h fit =>
    have ok : (natHint w && !naturals Γ x.text) = false := by
      rcases fit with rfl | rfl | ⟨eq,rfl⟩
      · rfl
      · cases k <;> simp [natHint, naturals, h]
      · rfl
    cases hx : ρ x.text <;> simp only [plan, Slice.Plan.emit, evalM, path, observeRaw, ok, hx] <;> rfl
  | narrow x h =>
    cases hx : ρ x.text <;> simp [hx, plan, Slice.Plan.emit, path, observeRaw, natHint, naturals, h, narrowAt]
  | block _ ih => exact ih ρ
  | bind _ a _ ia ib =>
    simp only [plan, Slice.Plan.emit, evalM, binding, observeRaw, a.natural_type rfl, enter_naturals]
    erw [ia]
    simp only [ib] <;> rfl
  | same _ _ _ o g a b | left _ _ _ o g a b | right _ _ _ o g a b =>
    simp only [plan, Slice.Plan.emit, evalM, branch, observeRaw]
    erw [g,a,b,o.nat.1,o.nat.2] <;> rfl

theorem Checked.unhinted (c : Checked Γ w e t) (h : natHint w = false)
    (ns ms : String → Bool) (ρ : ValEnv) :
    observeRaw ns false ρ e = observeRaw ms false ρ e := by
  induction c generalizing ns ms ρ with
  | int | bool | one | neg | nil | localVar => rfl
  | nat | narrow | negZero => contradiction
  | block _ ih => exact ih h ns ms ρ
  | bind _ _ _ ha hb =>
    rw [binding, observeRaw, observeRaw, ha rfl ns ms]
    split
    · exact hb h _ _ _
    · rfl
  | same _ _ _ o g a b | left _ _ _ o g a b | right _ _ _ o g a b =>
    rw [branch, observeRaw, observeRaw, g rfl ns ms,
      a (o.nat.1.trans h) ns ms, b (o.nat.2.trans h) ns ms]

end F0029.Raw

namespace F0029.Slice
open TypedTLA

/-- A model scope may carry state, atoms and staged actuals outside
the lexical scalar scope. Extra bindings cannot justify a free read. -/
theorem Plan.typedM (p : Plan t) (ok : p.Scoped Γ)
    (incl : ∀ x k, Γ x = some k → Δ x = some (layout k)) :
    HasTypeM Φ Δ p.emit (coreType t) := by
  induction p generalizing Γ Δ with
  | num => exact .intLit
  | flag => exact .boolLit
  | read x k => exact .var (incl x k ok)
  | nil => exact .seqEmpty
  | one _ ih => exact .seqSingle (ih ok incl)
  | bind x a b ha hb =>
    refine .letIn (ha ok.1 incl) (hb ok.2 ?_)
    intro y k hy
    by_cases eq : y = x
    · simp [put,eq] at hy
      simp [TyEnv.extend,eq,coreType,hy]
    · simp [put,eq] at hy
      simpa [TyEnv.extend,eq] using incl y k hy
  | branch _ _ _ hg ha hb =>
    exact .ite (hg ok.1 incl) (ha ok.2.1 incl) (hb ok.2.2 incl)
  | narrow _ ih =>
    have read : HasTypeM Φ (TyEnv.extend Δ "n" .int) (.var "n") .int :=
      .var (by simp [TyEnv.extend])
    exact .letIn (ih ok incl) (.ite (.le .intLit read) read (.choose .setEmpty .boolLit))

end F0029.Slice
