import Pipeline.Surface.Tr.Domains.Interval
import Std.Do
import Std.Tactic.Do

/-! Experimental F0019 / #249. The source computes ordered integer images before
any collection-specific normalization. A failed filter or selected body fails
the whole image. An unselected body need not have a value. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Collections
open _root_.Surface TypedTLA Pipeline.SymEval Std.Do Domains
variable {s : Schema} {id d k : Nat} {cx : Cx} {key : String} {b : Interval} {Δ : TyEnv}
  {e : SExpr} {f : Option SExpr}
  {t : Tm .empty (Δ.extend (cx.name b.name.text) .int) .int}
  {p : Tm .empty (Δ.extend (cx.name b.name.text) .int) .bool}

def result {α : Type} (encode : α → Val) : Option α → EvalRes
  | none => .err
  | some a => .ok (encode a)

/-- Reusable conclusion for an expression and its independent source meaning.
The translator call is at the fuel available to an enclosing observation. -/
structure Built {α : Type} (key : String) (cx : Cx) (Δ : TyEnv) (fuel : Nat) (e : SExpr)
    {ty : Ty} (u : Tm .empty Δ ty) (source : Locals → Option α) (encode : α → Val) : Prop where
  translate : ∀ Q : PostCond (STm .empty Δ) (.except String .pure),
    Triple (tr fuel .empty Δ cx e) (Q.1 ⟨ty, u⟩) Q
  evaluate : ∀ {ρ η}, RelatedEnv key cx ρ η →
    evalM elabCfg .empty η u.e = result encode (source ρ)

def number (s : Schema) (d : Nat) (e : SExpr) (ρ : Locals) : Option Int :=
  match value s true d ρ (some .int) e with
  | some (.scalar (.int i)) => some i
  | _ => none

theorem readNumber {u : Tm .empty Δ .int} (h : Number id cx key Δ d k e u)
    {ρ η} (env : RelatedEnv key cx ρ η) :
    evalM elabCfg .empty η u.e = result Val.int (number s d e ρ) := by
  unfold number
  rcases (h.evaluate s env (some .int)).casesOf with ⟨a,c⟩ | ⟨i,a,c⟩ <;> rw [a,c] <;> rfl

theorem numberWP {u : Tm .empty Δ .int} (h : Number id cx key Δ d k e u)
    (layout : Layout s id cx key) (Q : PostCond (Tm .empty Δ .int) (.except String .pure)) :
    Triple (trAt (k+1) .empty Δ cx .int e) (Q.1 u) Q := by
  rw [trAt.eq_def]
  simp only [h.term layout]
  exact fun hp => hp

def select (s : Schema) (d : Nat) (ρ : Locals) : Option SExpr → Option Bool
  | none => some true
  | some test =>
    match value s true d ρ (some .bool) test with
    | some (.scalar (.bool v)) => some v
    | _ => none

def image (s : Schema) (d : Nat) (b : Interval) (f : Option SExpr) (e : SExpr)
    (ρ : Locals) : List Int → Option (List Int)
  | [] => some []
  | i :: is =>
    match select s d (b.push ρ i) f with
    | none => none
    | some false => image s d b f e ρ is
    | some true =>
      match number s d e (b.push ρ i), image s d b f e ρ is with
      | some n, some ns => some (n :: ns)
      | _, _ => none

inductive Filter (id : Nat) (cx : Cx) (key : String) (Δ : TyEnv) (d k : Nat) :
    Option SExpr → Tm .empty Δ .bool → Prop where
  | all : Filter id cx key Δ d k none (Tm.boolLit true)
  | test {g u} (guard : Guard id cx key Δ d k g u) : Filter id cx key Δ d k (some g) u

/-- The same binder and scalar proofs serve all consumers of the ordered image. -/
structure Image (s : Schema) (id : Nat) (key : String) (cx : Cx) (Δ : TyEnv)
    (d k : Nat) (b : Interval) (f : Option SExpr) (e : SExpr)
    (p : Tm .empty (Δ.extend (cx.name b.name.text) .int) .bool)
    (t : Tm .empty (Δ.extend (cx.name b.name.text) .int) .int) : Prop where
  binder : Derivation s id key cx Δ k b
  body : ∀ Q : PostCond _ (.except String .pure),
    Triple (trAt (k+4) .empty (Δ.extend (cx.name b.name.text) .int) (cx.bind b.name.text) .int e)
      (Q.1 t) Q
  predicate : ∀ g, f = some g →
    trAt (k+4) .empty (Δ.extend (cx.name b.name.text) .int) (cx.bind b.name.text) .bool g = .ok p
  omitted : f = none → p = Tm.boolLit true
  ordered : ∀ {ρ η}, RelatedEnv key cx ρ η →
    evalCompList (fun v => evalM elabCfg .empty (η.extend (cx.name b.name.text) v) p.e)
      (fun v => evalM elabCfg .empty (η.extend (cx.name b.name.text) v) t.e)
      (b.values.map Val.int) = (image s d b f e ρ b.values).map (List.map Val.int)

theorem project (h : Derivation s id key cx Δ k b)
    (test : Filter id (cx.bind b.name.text) key (Δ.extend (cx.name b.name.text) .int)
      d (k+3) f p)
    (body : Number id (cx.bind b.name.text) key (Δ.extend (cx.name b.name.text) .int)
      d (k+3) e t) : Image s id key cx Δ d k b f e p t := by
  refine ⟨h, numberWP body h.layout, ?_, ?_, ?_⟩
  · intro g eq
    cases test with
    | all => contradiction
    | test guard =>
      cases eq
      rw [trAt.eq_def]
      simp only [guard.term h.layout]
      rfl
  · intro eq
    cases test <;> first | rfl | contradiction
  · intro ρ η env
    have selected (i : Int) :
        evalM elabCfg .empty (η.extend (cx.name b.name.text) (.int i)) p.e =
          result Val.bool (select s d (b.push ρ i) f) := by
      cases test with
      | all => rfl
      | test guard =>
        simp only [select]
        rcases (guard.evaluate s (h.extend env i)).casesOf with ⟨a,c⟩ | ⟨v,a,c⟩ <;>
          rw [a,c] <;> rfl
    induction b.values with
    | nil => rfl
    | cons i is ih =>
      rw [List.map_cons, evalCompList, selected, image]
      cases select s d (b.push ρ i) f with
      | none => rfl
      | some v =>
        cases v with
        | false => exact ih
        | true =>
          rw [readNumber (s := s) body (h.extend env i), ih]
          cases number s d e (b.push ρ i) <;> cases image s d b f e ρ is <;> rfl

end Pipeline.Surface.Tr.Fragment.Preservation.Collections
