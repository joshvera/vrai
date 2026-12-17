import Pipeline.Surface.Tr.Full

/-!
# Experimental F0019 / F0023. Expectation metadata at the translation boundary

The suite grades a report. It cannot discharge a request. Keep the original
translation, including every ignored key and property error, and give a
separate view of the remaining backlog. This does not change Ledger.checkModel.
-/

namespace Pipeline.Ledger.Expectation
open Pipeline.Surface.Tr _root_.Surface _root_.Surface.Check

/-- The translator's two ways of finding an expectation agree, independently
of the fairness translation and of which properties failed. -/
theorem ignoredOf_expect (st : St) (fair : Bool) (errs : List (String × String)) :
    "expect" ∈ ignoredOf st fair errs ↔ (setting st "expect").isSome := by
  rw [ignoredOf, List.mem_eraseDups, List.mem_filterMap, setting, settingIn,
    Option.isSome_iff_ne_none, Ne, List.findSome?_eq_none_iff]
  simp only [List.mem_reverse, Classical.not_forall, exists_prop]
  apply exists_congr
  intro e
  apply and_congr_right
  intro _
  cases e with
  | set k v sp =>
    by_cases h : k.text = "expect"
    · simp [h, ignoredKeys]
    · simp only [beq_iff_eq, h, ↓reduceIte]
      repeat' first | split | simp [h]
  | _ => simp

private theorem bind_ok {α β : Type} {x : E α} {f : α → E β} {v : β} :
    (x >>= f) = .ok v ↔ ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x <;> simp [Bind.bind, Except.bind]

/-- Both the assumptions-only and the stateful path of the actual translator. -/
theorem full_expect {st : St} {t : TFull} (h : trFull st = .ok t) :
    "expect" ∈ t.ignored ↔ (setting st "expect").isSome := by
  cases hs : stateless st <;>
    simp only [trFull,trFullFrom, hs, Bool.false_eq_true, ↓reduceIte, bind_ok, pure, Except.pure,
      Except.ok.injEq] at h
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
    exact ignoredOf_expect st _ _
  · obtain ⟨_, _, rfl⟩ := h
    simp

/-- Four distinct named outcomes. In particular a step failure is not a
temporal failure, even for the same spelling. -/
inductive Kind where
  | assumption | invariant | stepProperty | property
  deriving DecidableEq, Repr

inductive Want where
  | ok | emptyInit | deadlock | violation (kind : Kind) (target : Option String)
  deriving DecidableEq, Repr

inductive Outcome where
  | ok | emptyInit | deadlock | violation (kind : Kind) (name : String) | error (message : String)
  deriving DecidableEq, Repr

inductive Grade where
  | matched | mismatch | incomplete | error
  deriving DecidableEq, Repr

/-- Carry any associated evidence (in particular the trace) verbatim. -/
structure Report (α : Type) where
  outcome : Outcome
  unchecked : List String
  evidence : α

/-- The explicit check arm of spock/src/suite/assess.rs, not a proof or
bounded search verdict. Error takes precedence even over unchecked requests. -/
def grade {α : Type} (want : Want) (r : Report α) : Grade :=
  match r.outcome with
  | .error _ => .error
  | .emptyInit => if want = .emptyInit ∧ r.unchecked = [] then .matched else .error
  | actual =>
    if !r.unchecked.isEmpty then .incomplete
    else match want, actual with
      | .ok, .ok | .deadlock, .deadlock => .matched
      | .violation k target, .violation actualKind name =>
        if k = actualKind ∧ (target = none ∨ target = some name) then .matched else .mismatch
      | _, _ => .mismatch

/-- St.expect alone forgets the optional name. Reuse the entry-unit checker
and its ModelInfo. Temporal names use the first raw or qualified match in
model order, as in spock_types/src/lower.rs. -/
def decode (st : St) (info : ModelInfo) (source : Option SExpr) : E Want := do
  let some value := source | return .ok
  let entry := { st with cur := 0 }
  let (kind, _) ← ((expectSetting value info (stateless st)).run entry).mapError (·.msg)
  let target ← match value.k with
    | .path _ => pure none
    | .call _ [.mk none (.mk (.path p) _)] => do
      let (q, _) ← ((qualify p).run entry).mapError (·.msg)
      if kind != "property" then pure (some q)
      else
        let some name := info.properties.find? (fun n => n == pathText p || n == q)
          | throw "unresolved temporal expectation"
        pure (some name)
    | _ => throw "unrecognized expectation"
  match kind with
  | "ok" => return .ok
  | "empty_init" => return .emptyInit
  | "deadlock" => return .deadlock
  | "assumption" => return .violation .assumption target
  | "invariant" => return .violation .invariant target
  | "step_property" => return .violation .stepProperty target
  | "property" => return .violation .property target
  | _ => throw "unrecognized expectation kind"

structure Classified where
  translation : TFull
  source : Option SExpr
  expected : E Want

def classify (st : St) (info : ModelInfo) (t : TFull) : Classified :=
  let source := setting st "expect"
  ⟨t, source, decode st info source⟩

def Classified.backlog (c : Classified) := c.translation.ignored.filter (· != "expect")

/-- An empty backlog view grants no coverage. Even when decoding fails,
the source expression, the full translation and its raw gaps remain. -/
theorem classification {st : St} {t : TFull} (h : trFull st = .ok t) (info : ModelInfo) :
    let c := classify st info t
    c.translation = t ∧ c.source = setting st "expect" ∧
    ("expect" ∈ t.ignored ↔ c.source.isSome) ∧
    ∀ key, key ∈ c.backlog ↔ key ∈ t.ignored ∧ key ≠ "expect" := by
  refine ⟨rfl, rfl, full_expect h, ?_⟩
  simp [Classified.backlog, classify]

/-- Use a single checked graph for the translation, target lookup and raw
metadata. A failed translation is still a failure. -/
def read (g : Graph) (m : String) : E Classified := do
  let (info, st) ← (checkModelInfo g m true false).mapError (·.msg)
  return classify st info (← trFull st)

/-- Projecting away the classification gives exactly the existing front-end
and typed translation, on failures as well as successes. -/
theorem projection (g : Graph) (m : String) :
    (read g m).map Classified.translation = (Pipeline.Surface.Front.run g m >>= trFull) := by
  unfold read Pipeline.Surface.Front.run checkModel
  cases checkModelInfo g m true false with
  | error => rfl
  | ok p =>
    rcases p with ⟨info, st⟩
    simp only [Except.map, Except.mapError, Bind.bind, Except.bind]
    cases trFull st <;> rfl

structure Assessment (α : Type) where
  subject : Classified
  report : Report α
  verdict : E Grade

def assess {α : Type} (c : Classified) (r : Report α) : Assessment α :=
  ⟨c, r, c.expected.map (grade · r)⟩

/-- Every assessment keeps even an incomplete or erroneous report intact. -/
theorem retained {α : Type} (c : Classified) (r : Report α) :
    (assess c r).subject = c ∧ (assess c r).report = r := ⟨rfl, rfl⟩

/-- A violation remains a violation under *every* expectation. A match
requires a complete report, the right kind and either no target or this name. -/
theorem violation {α : Type} (c : Classified) (want : Want) (h : c.expected = .ok want)
    (k : Kind) (name : String) (missing : List String) (evidence : α) :
    let a := assess c ⟨.violation k name, missing, evidence⟩
    a.report.outcome = .violation k name ∧
    (a.verdict = .ok .matched ↔ missing = [] ∧
      (want = .violation k none ∨ want = .violation k (some name))) := by
  refine ⟨rfl, ?_⟩
  cases missing <;> cases want <;> simp [assess, h, Except.map, grade]
  rename_i _ target
  cases target <;> simp

end Pipeline.Ledger.Expectation
