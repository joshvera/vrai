import Pipeline.Surface.Tr.FragmentBoolFormula

/-! # Experimental F0019 / #248, the checker's left-associated && chain -/

namespace Pipeline.Surface.Tr.Fragment.BoolFormula
open _root_.Surface _root_.Surface.Check

abbrev Operands := List (_root_.Surface.Expr × Span)

def rest (d : Nat) (tail : Operands) : Check.M V := do
  for (r, _) in tail do let _ ← exprAt d r (some .bool)
  return {ty := .bool}

def scan (d : Nat) (pair : _root_.Surface.Expr × Operands) : Check.M V := do
  let _ ← exprAt d pair.1 (some .bool)
  rest d pair.2

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

theorem rest_cons {d e st t} (sp : Span) (tail : Operands)
    (run : (exprAt d e (some .bool)).run st = .ok ({ty := .bool}, t)) :
    (rest d ((e,sp) :: tail)).run st = (rest d tail).run t := by
  simp only [rest, List.forIn_cons, StateT.run_bind, run, ok_bind, StateT.run_pure, pure_bind]

/-- The equality is for every continuation, so it can consume another
right operand without rebuilding or reassociating the checker term. -/
def Flat (e : _root_.Surface.Expr) (qs : List Span) (n : Nat) : Prop :=
  ∀ {st key d}, (∀ p ∈ qs, BoolSlot st key p) → 6 * n ≤ d → ∀ tail,
    (scan (d+3) (chain.go .and e tail)).run st =
      (rest (d+3) tail).run (saveBools st key qs)

def Direct (e : _root_.Surface.Expr) (ps : List Span) (n : Nat) : Prop :=
  ∀ {st key d want}, (∀ p ∈ ps, BoolSlot st key p) → 6 * n ≤ d →
    (want = none ∨ want = some Check.Ty.bool) →
    (exprAt (d+3) e want).run st = .ok ({ty := .bool}, saveBools st key ps) ∧
    (exprInnerAt (d+2) e want).run st = .ok ({ty := .bool}, saveBools st key ps)

theorem terminal {e ps n} (stop : ∀ tail, chain.go .and e tail = (e,tail))
    (direct : Direct e ps n) : Direct e ps n ∧ Flat e ps n := by
  refine ⟨direct, ?_⟩
  intro st key d slots fuel tail
  rw [stop, scan, StateT.run_bind, (direct slots fuel (.inr rfl)).1, ok_bind]

theorem scan_conj {l r lf rs a b} (left : Flat l lf a) (right : Direct r rs b)
    (sp : Span) {st key d} (slots : ∀ p ∈ rs ++ lf, BoolSlot st key p)
    (fuel : 6 * max a b ≤ d) (tail : Operands) :
    (scan (d+3) (chain.go .and (.mk (.binary .and l r) sp) tail)).run st =
      (rest (d+3) tail).run (saveBools st key (rs ++ lf)) := by
  obtain ⟨sr,sl⟩ := List.forall_mem_append.mp slots
  have run := (right (d := d) (fun p hp => (sr p hp).after lf) (by omega) (.inr rfl)).1
  rw [chain.go.eq_def]
  change (scan (d+3) (chain.go .and l ((r,sp)::tail))).run st = _
  rw [left sl (by omega), rest_cons sp tail run]
  simp only [saveBools, List.foldr_append]

theorem and_body {l r lf rs a b} (left : Flat l lf a) (right : Direct r rs b)
    (sp : Span) {st key d want} (slots : ∀ p ∈ rs ++ lf, BoolSlot st key p)
    (fuel : 6 * max a b ≤ d) (context : want = none ∨ want = some Check.Ty.bool) :
    (exprBodyAt (d+5) (.mk (.binary .and l r) sp) want).run st =
      .ok ({ty := .bool}, saveBools st key (rs ++ lf)) := by
  have run := scan_conj left right sp slots fuel []
  rw [chain.go.eq_def] at run
  rw [exprBodyAt] <;> try solve | rcases context with rfl | rfl <;> simp
  simp only [Expr.k]
  rw [binaryAt] <;> try solve | simp
  exact run

theorem conjunction {l r lf rs a b} (left : Flat l lf a) (right : Direct r rs b) (sp : Span) :
    Direct (.mk (.binary .and l r) sp) (sp :: (rs ++ lf)) (max a b + 1) ∧
    Flat (.mk (.binary .and l r) sp) (rs ++ lf) (max a b + 1) := by
  constructor
  · intro st key d want slots fuel context
    obtain ⟨d,rfl⟩ : ∃ j, d = j+4 := ⟨d-4, by omega⟩
    obtain ⟨here,sub⟩ := List.forall_mem_cons.mp slots
    exact here.step (by simp) context (and_body left right sp sub (by omega) context)
  · intro st key d slots fuel tail
    exact scan_conj left right sp slots (by omega) tail

end Pipeline.Surface.Tr.Fragment.BoolFormula
