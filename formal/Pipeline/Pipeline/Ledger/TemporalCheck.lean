import Pipeline.Ledger.TemporalCover
import Pipeline.Model

/-! Experimental F0023. Executable discharge over the unquotiented translated
model. No temporal success can hide a failed evaluator or an incomplete cover.
This answers the requested formula only. Model safety remains a separate claim. -/

namespace Pipeline.Ledger.Temporal
open TypedTLA

def system (m : Model) : System Val :=
  ⟨(m.evA (fun _ => none) m.init).1, fun s => (m.evA (Model.env s) m.next).1⟩

variable {α : Type} (m : Model) (atom : α → Expr)

def evaluate (p : α) (s : Val) : Option Bool :=
  match m.ev (Model.env s) (atom p) with
  | .ok (.bool b) => some b
  | _ => none

def test (p : α) (s : Val) : Bool := evaluate m atom p s == some true

def Request.atoms : Request α → List α
  | .past p (.since a b) => [p, a, b]
  | .past p (.once a) | .past p (.historically a) | .past p (.prevDistinct a)
  | .deadline _ p a => [p, a]

def readable (r : Request α) (s : Val) : Bool :=
  !(m.evA (Model.env s) m.next).2 && r.atoms.all fun p => (evaluate m atom p s).isSome

def check (r : Request α) (c : Cover Val) : Bool :=
  (!(system m).starts.isEmpty && !(m.evA (fun _ => none) m.init).2) &&
  (c.all fun x => readable m atom r x.1) && r.verify (test m atom) (system m) c

/-- Truth of the requested formula *and* definedness, including atoms under
false triggers. A failed trigger evaluation must never discharge an implication. -/
def Established (r : Request α) : Prop :=
  (∃ s, m.Init s) ∧ (m.evA (fun _ => none) m.init).2 = false ∧
  (∀ s, m.Init s → ∀ t, ReachableFrom m.Next s t →
    (m.evA (Model.env t) m.next).2 = false ∧
    ∀ p ∈ r.atoms, m.ev (Model.env t) (atom p) = .ok (.bool (test m atom p t))) ∧
  Meaning (system m).ts (test m atom) r

theorem check_sound {r : Request α} {c : Cover Val} (ok : check m atom r c) :
    Established m atom r := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨⟨nonempty, init⟩, ready⟩, cover⟩ := ok
  refine ⟨?_, by simpa using init, ?_, r.sound _ cover⟩
  · change ∃ s, s ∈ (system m).starts
    cases h : (system m).starts <;> simp_all
  intro s hs t ht
  obtain ⟨b, hb⟩ := r.covers _ cover hs ht
  have valid := ready (t, b) hb
  simp only [readable, Bool.and_eq_true, List.all_eq_true] at valid
  refine ⟨by simpa using valid.1, ?_⟩
  intro p hp
  have present := valid.2 p hp
  unfold test evaluate at ⊢; unfold evaluate at present
  cases h : m.ev (Model.env t) (atom p) with
  | err => simp [h] at present
  | ok v =>
    cases v <;> simp [h] at present ⊢

/-- Untrusted breadth-first proposal. Hitting the depth bound never
constitutes evidence of closure. The checker recomputes all edges. -/
def propose (r : Request α) (fuel : Nat) : Cover Val :=
  let g := system m
  let value := test m atom
  let start := g.starts.map fun s => (s, r.seed value s)
  let rec go : Nat → Cover Val → Cover Val → Cover Val
    | 0, _, seen => seen
    | _+1, [], seen => seen
    | k+1, pending, seen =>
      let ys := pending.flatMap fun x =>
        (x.1 :: g.next x.1).map fun t => (t, r.update value x t)
      let fresh := ys.foldl (fun acc y =>
        if y ∈ seen ∨ y ∈ acc then acc else y :: acc) []
      go k fresh (fresh ++ seen)
  go fuel start start

end Pipeline.Ledger.Temporal
