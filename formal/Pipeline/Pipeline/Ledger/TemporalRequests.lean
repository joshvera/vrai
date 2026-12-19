import Pipeline.Ledger.TemporalCheck
import Pipeline.Surface.Tr.Full

/-! Experimental F0019 / F0023. A parallel reading of the effective
`properties` list. No production admission, ignored key or verdict changes.
See TemporalInventory.md for the supported fragment and dispatch evidence. -/

namespace Pipeline.Ledger.Temporal
open Pipeline.Surface.Tr
open _root_.Surface.Check (St)

abbrev Atom (S : TypedTLA.Ty) := Tm .empty (Model.selfTy S) .bool

/-- Read only the outermost temporal operators. Never extract a matching
subterm from a larger (possibly live) formula. -/
def shape (body : SExpr) : E (Request SExpr) := do
  if let some [.mk (.binary .implies guard rhs) _] := callArgs "always" body then
    if let some [a] := callArgs "once" rhs then return .past guard (.once a)
    if let some [a] := callArgs "historically" rhs then return .past guard (.historically a)
    if let some [a, b] := callArgs "since" rhs then return .past guard (.since a b)
    if let some [a] := callArgs "prev_distinct" rhs then return .past guard (.prevDistinct a)
  if let .mk (.within k (.mk [] e _)) _ := body then
    if let some [p, q] := callArgs "leads_to" e then return .deadline k p q
    throw "bounded branching or fair witness outside universal response safety"
  throw "requires a different temporal check (liveness, branching, fairness or probability)"

/-- The source must have the indicated outer operators, arities, operand
order and deadline. Merely finding a supported subterm is insufficient. -/
def SyntaxOf (body : SExpr) : Request SExpr → Prop
  | .past p h => ∃ rhs sp, callArgs "always" body = some [.mk (.binary .implies p rhs) sp] ∧
    match h with
    | .once a => callArgs "once" rhs = some [a]
    | .historically a => callArgs "historically" rhs = some [a]
    | .since a b => callArgs "since" rhs = some [a, b]
    | .prevDistinct a => callArgs "prev_distinct" rhs = some [a]
  | .deadline k p q => ∃ e i o, body = .mk (.within k (.mk [] e i)) o ∧
      callArgs "leads_to" e = some [p, q]

theorem shape_exact (body : SExpr) (r : Request SExpr) (ok : shape body = .ok r) :
    SyntaxOf body r := by
  simp only [shape, pure, Except.pure] at ok
  repeat' split at ok
  all_goals try contradiction
  all_goals have h := Except.ok.inj ok; subst r
  all_goals simp only [SyntaxOf]
  all_goals repeat' apply Exists.intro
  all_goals constructor <;> first | assumption | rfl

def Request.resolve {α β : Type} (get : α → E β) : Request α → E (Request β)
  | .past p (.once a) => do return .past (← get p) (.once (← get a))
  | .past p (.historically a) => do return .past (← get p) (.historically (← get a))
  | .past p (.since a b) => do return .past (← get p) (.since (← get a) (← get b))
  | .past p (.prevDistinct a) => do return .past (← get p) (.prevDistinct (← get a))
  | .deadline k p q => do return .deadline k (← get p) (← get q)

/-- Entry-unit declarations only. Resolve each atom at its own source
span through the same checked state and typed translation as invariants. -/
def bodyOf (st : St) (ref : SExpr) : E SExpr := do
  let (f, u, _) ← refFn st ref
  unless u == 0 && f.selfParam.isNone && f.params.isEmpty && f.typeParams.isEmpty do
    throw "expected a local, parameterless temporal declaration"
  let .mk [] body _ := f.body | throw "statements in temporal declaration"
  for key in ["constraints", "step_constraints", "symmetry", "view", "fairness"] do
    if (setting st key).isSome then throw s!"requires an unrestricted graph without {key}"
  return body

def parse (st : St) (ref : SExpr) : E (Request SExpr) := bodyOf st ref >>= shape

def resolveAtom (st : St) (S : TypedTLA.Ty) (a : SExpr) : E (Atom S) := do
  let .mk (.path _) _ := a | throw "expected a state predicate name"
  statePred st S a

def translate (st : St) (S : TypedTLA.Ty) (ref : SExpr) : E (Request (Atom S)) := do
  (← parse st ref).resolve (resolveAtom st S)

def refs (st : St) : List SExpr := ((setting st "properties").map listOf).getD []

structure Batch where
  translation : TFull
  rows : List (SExpr × E (Request (Atom translation.model.S)))

def classify (st : St) (t : TFull) : Batch :=
  ⟨t, (refs st).map fun e => (e, translate st t.model.S e)⟩

def read (g : _root_.Surface.Graph) (name : String) : E Batch := do
  let st ← Pipeline.Surface.Front.run g name
  return classify st (← trFull st)

theorem projection (g : _root_.Surface.Graph) (name : String) :
    (read g name).map Batch.translation = (Pipeline.Surface.Front.run g name >>= trFull) := by
  unfold read
  cases Pipeline.Surface.Front.run g name <;> simp only [Bind.bind, Except.bind, Except.map]
  rename_i st
  cases trFull st <;> rfl

/-- No sorting by unqualified name, deduplication or dropping unsupported siblings. -/
theorem exact_requests (st : St) (t : TFull) :
    (classify st t).rows.map Prod.fst = refs st := by
  simp [classify, Function.comp_def]

/-- False means no certificate, including unsupported shapes, atom
evaluation errors and insufficient proposal depth. It is not a violation. -/
def discharge (t : TFull) (fuel : Nat) : E (Request (Atom t.model.S)) → Bool
  | .error _ => false
  | .ok r =>
    check t.model.M Tm.e r (propose t.model.M Tm.e r fuel)

def Batch.accepts (b : Batch) (fuel : Nat) : Bool :=
  !b.rows.isEmpty && b.rows.all fun row => discharge b.translation fuel row.2

theorem every_request (st : St) (t : TFull) (fuel : Nat)
    (ok : (classify st t).accepts fuel) (ref : SExpr) (member : ref ∈ refs st) :
    ∃ r, translate st t.model.S ref = .ok r ∧ Established t.model.M Tm.e r := by
  have all := (Bool.and_eq_true _ _).mp ok |>.2
  have good : discharge t fuel (translate st t.model.S ref) :=
    List.all_eq_true.mp all _ (List.mem_map_of_mem member)
  cases h : translate st t.model.S ref with
  | error => simp [h, discharge] at good
  | ok r =>
    rw [h] at good
    exact ⟨r, rfl, check_sound _ _ good⟩

/-- Interpret the recognized source shape using the existing state predicate
translator. No source-to-state-expression preservation is assumed proved here. -/
def sourceTest (st : St) (t : TFull) (e : SExpr) (x : TypedTLA.Val) : Bool :=
  match resolveAtom st t.model.S e with
  | .error _ => false
  | .ok a => test t.model.M Tm.e a x

/-- Resolution preserves all temporal operators, operand order and bounds.
An unsuccessful lookup cannot exploit sourceTest's default. -/
theorem resolve_exact (st : St) (t : TFull) (raw : Request SExpr)
    (r : Request (Atom t.model.S))
    (ok : raw.resolve (resolveAtom st t.model.S) = .ok r) :
    (∀ p ∈ raw.atoms, ∃ a ∈ r.atoms, resolveAtom st t.model.S p = .ok a) ∧
    (Meaning (system t.model.M).ts (sourceTest st t) raw ↔
      Meaning (system t.model.M).ts (test t.model.M Tm.e) r) := by
  have value : ∀ p a, resolveAtom st t.model.S p = .ok a →
      sourceTest st t p = test t.model.M Tm.e a := by
    intro p a h
    funext x
    simp [sourceTest, h]
  have bind_ok {α β : Type} {x : E α} {f : α → E β} {y : β} :
      (x >>= f) = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
    cases x <;> simp [Bind.bind, Except.bind]
  cases raw
  case' past p h => cases h
  all_goals
    simp only [Request.resolve, bind_ok, pure, Except.pure, Except.ok.injEq] at ok
    first
    | obtain ⟨_, a, _, b, _, c, rfl⟩ := ok
      simp [Meaning, History.formula, Request.atoms, value _ _ a, value _ _ b, value _ _ c,
        a, b, c]
    | obtain ⟨_, a, _, b, rfl⟩ := ok
      simp [Meaning, History.formula, Request.atoms, value _ _ a, value _ _ b, a, b]

/-- The effective source list is checked in full. For each recognized
source shape, its indexed formula holds on the translated behavior. -/
theorem source_sound (st : St) (t : TFull) (fuel : Nat)
    (ok : (classify st t).accepts fuel) (ref : SExpr) (member : ref ∈ refs st) :
    ∃ raw, parse st ref = .ok raw ∧
      Meaning (system t.model.M).ts (sourceTest st t) raw := by
  obtain ⟨r, hr, established⟩ := every_request st t fuel ok ref member
  cases hp : parse st ref with
  | error => simp [translate, hp, Bind.bind, Except.bind] at hr
  | ok raw =>
    have h : raw.resolve (resolveAtom st t.model.S) = .ok r := by
      simpa [translate, hp, Bind.bind, Except.bind] using hr
    exact ⟨raw, rfl, (resolve_exact st t raw r h).2.mpr established.2.2.2⟩

/-- Connect the checker to the actual front end, without a caller-supplied
translation or a premise that the monitor has already been proved correct. -/
theorem read_sound (g : _root_.Surface.Graph) (name : String) (b : Batch) (fuel : Nat)
    (hr : read g name = .ok b) (ok : b.accepts fuel) :
    ∃ st, Pipeline.Surface.Front.run g name = .ok st ∧ trFull st = .ok b.translation ∧
      b.rows.map Prod.fst = refs st ∧
      ∀ ref ∈ refs st, ∃ body raw, bodyOf st ref = .ok body ∧ SyntaxOf body raw ∧
        Meaning (system b.translation.model.M).ts (sourceTest st b.translation) raw := by
  cases hs : Pipeline.Surface.Front.run g name with
  | error => simp [read, hs, Bind.bind, Except.bind] at hr
  | ok st =>
    cases ht : trFull st with
    | error => simp [read, hs, ht, Bind.bind, Except.bind] at hr
    | ok t =>
      have hb : classify st t = b := by
        simpa [read, hs, ht, Bind.bind, Except.bind, pure, Except.pure] using hr
      subst b
      refine ⟨st, rfl, ht, exact_requests st t, ?_⟩
      intro ref mem
      obtain ⟨raw, parsed, meaning⟩ := source_sound st t fuel ok ref mem
      cases hd : bodyOf st ref with
      | error => simp [parse, hd, Bind.bind, Except.bind] at parsed
      | ok body =>
        have h : shape body = .ok raw := by
          simpa [parse, hd, Bind.bind, Except.bind] using parsed
        exact ⟨body, raw, rfl, shape_exact _ _ h, meaning⟩

end Pipeline.Ledger.Temporal
