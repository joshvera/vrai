import Pipeline.Ledger.TemporalSafety

/-! Experimental F0023. Check an untrusted finite cover of the translated model.
Each request gets its own product. No enumeration order or bound is trusted. -/

namespace Pipeline.Ledger.Temporal
open TypedTLA

structure System (S : Type) where
  starts : List S
  next : S → List S

namespace System

variable {S α : Type} (g : System S)

def ts : TransitionSystem S := ⟨(· ∈ g.starts), fun s t => t ∈ g.next s⟩

variable [DecidableEq S]

def changes (s : S) := (g.next s).filter fun t => decide (t ≠ s)

theorem mem_changes (s t : S) : t ∈ g.changes s ↔ NonStutterStep g.ts.next s t := by
  simp [changes, NonStutterStep, ts]

/-- A pending deadline cannot pass at an exhausted budget or an unchanged
dead end. A goal already reached needs no changes. -/
def within (goal : S → Bool) : Nat → S → Bool
  | 0, s => goal s
  | k+1, s => goal s || (!(g.changes s).isEmpty && (g.changes s).all (within goal k))

theorem within_iff (goal : S → Bool) (k : Nat) (s : S) :
    g.within goal k s ↔ boundedAF g.ts (fun t => goal t) k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have en : (!(g.changes s).isEmpty) = true ↔ Enabled g.ts.next s := by
      simp only [Enabled, ← mem_changes]
      cases g.changes s <;> simp
    simp only [within, boundedAF, Bool.or_eq_true, Bool.and_eq_true, en,
      List.all_eq_true, mem_changes, ih]

end System

variable {S α : Type} [DecidableEq S]

/-- The second component is the truth of the past subformula through
this state. A deadline needs only the base graph. -/
abbrev Cover (S : Type) := List (S × Bool)

namespace Request

variable (r : Request α) (test : α → S → Bool)

def seed (s : S) : Bool :=
  match r with
  | .past _ h => h.initial test s
  | .deadline .. => false

def update (x : S × Bool) (t : S) : Bool :=
  match r with
  | .past _ h => h.advance test x.1 t x.2
  | .deadline .. => false

def localOK (g : System S) (x : S × Bool) : Bool :=
  match r with
  | .past p _ => !test p x.1 || x.2
  | .deadline k p q => !test p x.1 || g.within (test q) k x.1

/-- Require closure even under implicit stuttering. In particular, a
single bit picked independently for each reachable state does not suffice. -/
def verify (g : System S) (c : Cover S) : Bool :=
  (g.starts.all fun s => decide ((s, r.seed test s) ∈ c)) &&
  c.all fun x => r.localOK test g x &&
    (x.1 :: g.next x.1).all fun t => decide ((t, r.update test x t) ∈ c)

theorem closed {g : System S} {c : Cover S} (ok : r.verify test g c) :
    (∀ s ∈ g.starts, (s, r.seed test s) ∈ c) ∧
    ∀ x ∈ c, r.localOK test g x ∧
      ∀ t, t = x.1 ∨ t ∈ g.next x.1 → (t, r.update test x t) ∈ c := by
  simpa only [verify, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_cons] using ok

theorem covers {g : System S} {c : Cover S} (ok : r.verify test g c) {s t : S}
    (init : g.ts.init s) (path : ReachableFrom g.ts.next s t) :
    ∃ b, (t, b) ∈ c := by
  obtain ⟨base, step⟩ := r.closed test ok
  suffices ∀ b, (s, b) ∈ c → ∃ b, (t, b) ∈ c from this _ (base _ init)
  clear init
  induction path with
  | refl => exact fun b mem => ⟨b, mem⟩
  | step edge _ ih =>
    intro b mem
    exact ih _ ((step _ mem).2 _ (.inr edge))

theorem sound {g : System S} {c : Cover S} (ok : r.verify test g c) :
    Meaning g.ts test r := by
  apply (preservation _ _ _).mp
  obtain ⟨base, step⟩ := r.closed test ok
  cases r with
  | past p h =>
    intro σ init path i trigger
    have seen : ∀ n, (σ n, h.run test σ n) ∈ c := by
      intro n
      induction n with
      | zero => exact base _ init
      | succ n ih => exact (step _ ih).2 _ (path n).symm
    have good := (step _ (seen i)).1
    simpa [localOK, trigger] using good
  | deadline k p q =>
    intro s init t path trigger
    obtain ⟨b, mem⟩ := (deadline k p q).covers test ok init path
    have good := (step _ mem).1
    exact (g.within_iff (test q) k t).mp (by simpa [localOK, trigger] using good)

end Request
end Pipeline.Ledger.Temporal
