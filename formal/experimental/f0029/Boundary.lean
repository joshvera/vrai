import Surface.Check.Expr
import SliceProof

namespace F0029.Boundary
open Surface Surface.Check Slice

def localExpr (x : String) (sp : Span) : Expr := .mk (.path ⟨[⟨x, sp⟩], sp⟩) sp

def natLocal (x : String) : V := { ty := .nat, plan := some ⟨_, .read x .int⟩ }

-- Exactly the final two steps of exprAt after an intrinsic visit.
def finish (e : Expr) (v : V) (w : Option Ty) : M V := do
  let result ← expectedV e v w
  capture e v result w

-- Widening in a mixed join does not install a runtime conversion. The two
-- tables are unchanged even with pre-existing keys or in an instance.
theorem noConversion (s : St) (x : String) (p : Span) :
    ∃ z, (finish (localExpr x p) (natLocal x) (some .int)).run s = .ok (natLocal x, z) ∧
      z.wantAt = s.wantAt ∧ z.monoWant = s.monoWant ∧
      (z.visits.back?.map Visit.conversion) = some .absent := by
  let owner := if s.inMono || s.synthetic then s.within else none
  let entry : Visit := ⟨owner, s.cur, p, .nat, some .int, .nat, .absent, none, ⟨_, .read x .int⟩⟩
  refine ⟨{s with visits := s.visits.push entry}, ?_, rfl, rfl, ?_⟩
  · have h (r m y : Bool) (k : Option String) :
        let st := { s with record := r, inMono := m, synthetic := y, within := k }
        (expectedV (localExpr x p) (natLocal x) (some .int)).run st = .ok (natLocal x, st) := by
      cases r <;> cases m <;> cases y <;> cases k <;> rfl
    have eq : (expectedV (localExpr x p) (natLocal x) (some .int)).run s =
        .ok (natLocal x, s) := h s.record s.inMono s.synthetic s.within
    rw [finish, StateT.run_bind, eq]
    rfl
  · simp [entry]

theorem negative :
    ∀ s : St, ∃ d, (finish (.mk (.int (-1)) default)
      { ty := .int, lit := some (-1), plan := some ⟨_, .num (-1)⟩ } (some .nat)).run s =
        .error d := by
  intro s
  exact ⟨{ span := default, msg := "expected `Nat`, found -1: a `Nat` is never negative" }, rfl⟩

-- A specialized dynamic conversion uses the production first-write rule.
-- The decision at this occurrence is narrow even when the slot was occupied.
theorem specialized (s : St) (k x : String) (p : Span) :
    let st := {s with record := true, inMono := true, within := some k}
    let a : Plan (.scalar .int) := .read x .int
    let v : V := { ty := .int, plan := some ⟨_, a⟩ }
    let visit : Visit := ⟨some k, s.cur, p, .int, some .nat, .nat, .narrow, none, ⟨_, .narrow a⟩⟩
    (finish (localExpr x p) v (some .nat)).run st =
      .ok ({ ty := .nat, plan := some ⟨_, .narrow a⟩ },
        {st with monoWant := s.monoWant.insertIfNew (k, s.cur, p.lo, p.hi) .nat,
                 visits := s.visits.push visit}) := by rfl

-- Translation only needs the checker output. The independent comparison
-- is a separate client, never consulted by Surface.
def translate (e : Expr) (w : Option Ty) (s : St) : Option Packed := do
  let (v, _) ← ((expr e w).run s).toOption
  v.plan

def emit (r : Packed) : TypedTLA.Expr := r.2.emit

def compareSource (e : Expr) (w : Option Ty) (s : St) (src : Input t) : Option TypedTLA.Expr := do
  let p ← getPlan t (translate e w s)
  if p.source = src then some (emit ⟨_, p⟩) else none

theorem compiled {t : Shape} {src : Input t} {e w s code}
    (ok : compareSource e w s src = some code) :
    (∀ ρ, TypedTLA.evalM cfg TypedTLA.FnEnv.empty (liftScope encode ρ) code =
        outcome t (src.eval ρ)) ∧
    ∃ p : Plan t, p.source = src ∧
      ∀ Γ, p.Scoped Γ → TypedTLA.HasType (liftScope layout Γ) code (coreType t) := by
  cases hp : getPlan t (translate e w s) with
  | none => simp [compareSource, hp] at ok
  | some p =>
    by_cases he : p.source = src
    · simp [compareSource, hp, he, emit] at ok
      subst code
      subst src
      exact ⟨p.preserves, p, rfl, fun _ g => p.typed g⟩
    · simp [compareSource, hp, he, emit] at ok

#print axioms specialized
#print axioms noConversion
#print axioms negative
#print axioms compiled
end F0029.Boundary
