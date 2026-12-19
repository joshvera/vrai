import Surface.Syntax
import SliceProof

/-! M1 source rules. Indices are raw Surface occurrences, including their
spans. Source observations use Input.eval. No checker, emitted term, fuel
or historical tables occur in the judgment. -/
namespace F0029.Raw
open Surface Slice

inductive Scalar where
  | int | nat | bool
  deriving DecidableEq, Repr

inductive Ty where
  | scalar (s : Scalar)
  | seqInt
  deriving DecidableEq, Repr

abbrev Env := Scope Scalar

def Scalar.kind : Scalar → Kind
  | .int | .nat => .int
  | .bool => .bool

def Ty.shape : Ty → Shape
  | .scalar s => .scalar s.kind
  | .seqInt => .seqInt

def locals (Γ : Env) : Scope Kind := fun x => (Γ x).map Scalar.kind

-- A Nat at an Int use keeps its type and has no runtime conversion.
def Fits (t : Ty) (w : Option Ty) : Prop :=
  w = none ∨ w = some t ∨ (t = .scalar .nat ∧ w = some (.scalar .int))

instance (t w) : Decidable (Fits t w) := by unfold Fits; infer_instance

def sibling (w : Option Ty) (t : Ty) : Option Ty :=
  w.or (some (if t = .scalar .nat then .scalar .int else t))

-- Source-side characterization, independent of the executable probe.
inductive Contextual : Expr → Prop where
  | nil : Contextual (.mk (.seq []) s)
  | block : Contextual a → Contextual (.mk (.block (.mk [] a p)) s)
  | both : Contextual a → Contextual b →
      Contextual (.mk (.if_ g (.mk [] a p) (some b)) s)

def Deferred (w : Option Ty) (a : Expr) := w = none ∧ Contextual a

inductive Hints (w : Option Ty) (yes : Expr) (u v : Ty) :
    Option Ty → Option Ty → Prop where
  | first : ¬ Deferred w yes → Hints w yes u v w (sibling w u)
  | later : Deferred w yes → Hints w yes u v (sibling w v) w

/-- A source join keeps both children in lexical order. The only
heterogeneous join in this fragment is Int with Nat in either order. -/
inductive Join : (u v t : Ty) → Input u.shape → Input v.shape →
    Input t.shape → Input t.shape → Prop where
  | same : Join t t t a b a b
  | left : Join (.scalar .nat) (.scalar .int) (.scalar .int) a b a b
  | right : Join (.scalar .int) (.scalar .nat) (.scalar .int) a b a b

def path (x : Ident) (p s : Span) : Expr := .mk (.path ⟨[x], p⟩) s

def binding (x : Ident) (p q r : Span) (a b : Expr) (u s : Span) : Expr :=
  .mk (.block (.mk [.let_ (.mk (.path ⟨[x], p⟩) q) none a r] b u)) s

def branch (g a b : Expr) (p s : Span) : Expr :=
  .mk (.if_ g (.mk [] a p) (some b)) s

/-- Declarative interpretation from raw syntax into the independent
source semantics. A derivation covers the unselected arm as well. -/
inductive Reads : Env → Option Ty → Expr → (t : Ty) → Input t.shape → Prop where
  | int : Fits (.scalar .int) w →
      Reads Γ w (.mk (.int z) s) (.scalar .int) (.base .int (.num z))
  | nat : 0 ≤ z → Reads Γ (some (.scalar .nat)) (.mk (.int z) s)
      (.scalar .nat) (.base .int (.num z))
  | neg : Fits (.scalar .int) w → 0 ≤ z → z < 2^63 →
      Reads Γ w (.mk (.unary .neg (.mk (.int z) p)) s) (.scalar .int) (.base .int (.num (-z)))
  | negZero : Reads Γ (some (.scalar .nat)) (.mk (.unary .neg (.mk (.int 0) p)) s)
      (.scalar .nat) (.asNat (.base .int (.num 0)))
  | bool : Fits (.scalar .bool) w →
      Reads Γ w (.mk (.bool b) s) (.scalar .bool) (.base .bool (.flag b))
  | localVar {x : Ident} {k : Scalar} : Γ x.text = some k → Fits (.scalar k) w →
      Reads Γ w (path x p s) (.scalar k) (.base k.kind (.name x.text))
  | narrow {x : Ident} : Γ x.text = some .int →
      Reads Γ (some (.scalar .nat)) (path x p s) (.scalar .nat)
        (.asNat (.base .int (.name x.text)))
  | nil : Reads Γ (some .seqInt) (.mk (.seq []) s) .seqInt .nil
  | one : Fits .seqInt w → Reads Γ w (.mk (.seq [.mk (.int z) p]) s)
      .seqInt (.one (.base .int (.num z)))
  | block : Reads Γ w a t i → Reads Γ w (.mk (.block (.mk [] a p)) s) t i
  | bind {x : Ident} : Reads Γ none a (.scalar k) i →
      Reads (put Γ x.text k) w b t j →
      Reads Γ w (binding x p q r a b u s) t (.bind x.text i j)
  | fork : Reads Γ (some (.scalar .bool)) g (.scalar .bool) condSrc →
      Reads Γ wa a u i → Reads Γ wb b v j → Hints w a u v wa wb →
      Join u v t i j left right →
      Reads Γ w (branch g a b p s) t (.branch condSrc left right)

def Observes (Γ : Env) (w : Option Ty) (e : Expr) (t : Ty)
    (ρ : Scope Value) (r : Option (Meaning t.shape)) : Prop :=
  ∃ i, Reads Γ w e t i ∧ i.eval ρ = r

end F0029.Raw
