import Lia.Trie

/-!
# Problems over linear integer atoms

A `Problem` defines Boolean variables (a trie from variable to definition): free variables,
atoms `∑ c·x ≤ k` over integer variables, and AND gates over literals. A literal `l` is variable `l / 2`, negated when
`l` is odd. `Models P x σ` says the integer assignment `x` and Boolean valuation `σ` agree with
every definition and make every root literal true. A certificate proves `∀ x σ, ¬ Models P x σ`.
-/

namespace Lia

structure Atom where
  lin : List (Nat × Int)
  k : Int
  deriving Repr

inductive Def where
  | free
  | atom (a : Atom)
  | and (args : List Nat)
  deriving Repr

structure Problem where
  defs : Trie Def
  /-- Defined variables are below `n` (the checker relies only on what it checks). -/
  n : Nat
  /-- Literals asserted true, keyed by index. -/
  roots : Trie Nat

def linVal (x : Nat → Int) : List (Nat × Int) → Int
  | [] => 0
  | (v, c) :: r => c * x v + linVal x r

def litVal (σ : Nat → Bool) (l : Nat) : Bool :=
  if l % 2 = 1 then !σ (l / 2) else σ (l / 2)

def DefOk (x : Nat → Int) (σ : Nat → Bool) (i : Nat) : Def → Prop
  | .free => True
  | .atom a => σ i = decide (linVal x a.lin ≤ a.k)
  | .and args => σ i = args.all (litVal σ)

def Models (P : Problem) (x : Nat → Int) (σ : Nat → Bool) : Prop :=
  (∀ i d, P.defs.get i = some d → DefOk x σ i d) ∧
    (∀ i r, P.roots.get i = some r → litVal σ r = true)

/-- `Q` keeps some of `P`'s definitions and roots. Certificates refute such a slice of the solver's
problem; `Models.slice` carries the refutation back. -/
def Slice (Q P : Problem) : Prop :=
  Q.n = P.n ∧ (∀ i d, Q.defs.get i = some d → P.defs.get i = some d) ∧
    ∀ i r, Q.roots.get i = some r → ∃ j, P.roots.get j = some r

theorem Models.slice {P Q : Problem} {x σ} (h : Slice Q P) (hm : Models P x σ) : Models Q x σ :=
  ⟨fun i d hd => hm.1 i d (h.2.1 i d hd), fun i r hr =>
    let ⟨j, hj⟩ := h.2.2 i r hr
    hm.2 j r hj⟩

end Lia
