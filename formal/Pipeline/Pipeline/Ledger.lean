import Pipeline.Surface.Tr.Census
import Pipeline.Surface.Cli
import Lean.PrivateName

/-! F0023. Requests precede acceptance. No report or engine answer is a
premise. Keys are local to the graph and bound model (g,m). -/
namespace Pipeline.Ledger
open Pipeline.Surface Pipeline.Surface.Tr
open Lean (Json)
abbrev Graph := _root_.Surface.Graph

-- #178 exposes this through trcensus only. A rename or type change fails
-- compilation. Replace this single bridge when Census exports a public API.
local macro "censusInventory" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `Pipeline.Surface.Tr.Census
    `Pipeline.Surface.Tr.inventory)

def inventory : Graph → Except String Json := censusInventory

inductive Kind where
  | invariant | step_property | temporal | law | refinement
  deriving DecidableEq, Lean.FromJson, Lean.ToJson

structure Request where
  kind : Kind
  file : String
  name : String
  offset : Nat
  alias : String
  index : Nat
  emitted : Bool

def Request.key (p : Request) := (p.kind, p.file, p.name)

abbrev Setting := String × String × Nat × Nat
abbrev Checked := _root_.Surface.Check.St

/-- Inspect the inherited model *before* Tr.entriesOf can erase a spec. -/
def sourceStateless (st : Checked) : Bool :=
  !st.model.entries.any fun
    | .spec .. => true
    | .set k _ _ => k.text == "init" || k.text == "next"
    | _ => false

/-- Resolve specs in the checker's scope. Tr.entriesOf looks up the literal
path and Tr.refFn reads action references in unit zero. Neither fallback may
supply evidence for a different spec or a different pair of actions. -/
def sourceSettings (st : Checked) : Except String (List Setting × Bool) := do
  let mut settings := []
  let mut aligned := true
  for entry in st.model.entries do
    let (entries, u, matched) ← match entry with
      | .spec p _ => do
        let ((sp, u), _) ← ((_root_.Surface.Check.findSpec p).run { st with cur := 0 }).mapError (·.msg)
        let literal := "::".intercalate (p.segments.map (·.text))
        let some unit := st.units[u]? | throw "missing spec unit"
        pure (sp.entries, u, literal == unit.pre ++ sp.name.text)
      | e => pure ([e], 0, true)
    aligned := aligned && matched
    let some unit := st.units[u]? | throw "missing setting unit"
    for e in entries do
      let .set k v _ := e | continue
      settings := (k.text, unit.path, v.sp.lo, v.sp.hi) :: settings
      if u != 0 && (k.text == "init" || k.text == "next") then
        let .path p := v.k | throw "unresolved imported action"
        aligned := aligned && pathKey st u p == pathKey st 0 p
  return (settings.reverse, aligned)

structure Plan where
  claims : List Request
  fairness : Bool
  stateless : Bool
  settings : List Setting
  aligned : Bool

private def readClaims (g : Graph) (m : String) : Except String (List Request) := do
  let src ← inventory g
  let rows : List Json ← src.getObjValAs? _ "requests"
  let [row] := rows.filter fun r => (r.getObjValAs? String "model").toOption == some m
    | throw s!"missing or duplicate inventory for {m}"
  let claims ← (← row.getObjValAs? (List Json) "claims").mapM fun j => do
    let kind : Kind ← j.getObjValAs? _ "kind"
    let ref := kind == .refinement
    return Request.mk kind (← j.getObjValAs? _ "file") (← j.getObjValAs? _ "name")
      (← j.getObjValAs? _ "offset") (← if ref then pure "" else j.getObjValAs? _ "alias")
      (← if ref then j.getObjValAs? _ "index" else pure 0) true
  let laws ← if (← src.getObjValAs? (List String) "declared").contains m then
      (← src.getObjValAs? (List Json) "laws").mapM fun j => do
        return Request.mk .law g.entry (← j.getObjValAs? _ "name") (← j.getObjValAs? _ "offset")
          (← j.getObjValAs? _ "alias") 0 ((← j.getObjValAs? (List String) "included").contains m)
    else pure []
  return claims ++ laws

def requests (g : Graph) (m : String) : Except String Plan :=
  match readClaims g m, Front.run g m with
  | .error e, _ | _, .error e => .error e
  | .ok claims, .ok st =>
    match sourceSettings st with
    | .error e => .error e
    | .ok (settings, aligned) =>
      let stateless := sourceStateless st
      .ok ⟨claims, settings.any (·.1 == "fairness"), stateless, settings,
        aligned && stateless == Tr.stateless st⟩

def Resolved (g : Graph) (m : String) (r : Plan) : Prop :=
  ∃ st, Front.run g m = .ok st ∧ sourceSettings st = .ok (r.settings, true) ∧
    r.stateless = sourceStateless st ∧ r.stateless = Tr.stateless st

theorem resolved_of_requests {g : Graph} {m : String} {r : Plan}
    (hr : requests g m = .ok r) (ha : r.aligned = true) : Resolved g m r := by
  unfold requests at hr
  split at hr <;> try contradiction
  next claims st _ hst =>
    split at hr <;> try contradiction
    next settings aligned hs =>
      cases hr
      simp at ha
      exact ⟨st, hst, ha.1 ▸ hs, rfl, ha.2⟩

def admissible (M : Model) := !(initsC M).isEmpty && verifyCN M

def safety (r : Plan) (t : TFull) :=
  if r.stateless then !t.model.M.assumes.isEmpty && verifyAssumed t.model.M
  else admissible t.model.M

def Mandatory (r : Plan) (t : TFull) : Prop :=
  if r.stateless then t.model.M.assumes ≠ [] ∧ Assumed t.model.M
  else (∃ s, t.model.M.InitC s) ∧ SafeC t.model.M

theorem empty_sound {M : Model} (h : (initsC M).isEmpty = true) : ¬ ∃ s, M.InitC s := by
  rintro ⟨s, hs⟩
  have mem : s ∈ initsC M := by
    simp only [initsC, List.mem_filter, beq_iff_eq]
    exact True.intro
  simp [List.isEmpty_iff.mp h] at mem

theorem admissible_sound {M : Model} (h : admissible M = true) :
    (∃ s, M.InitC s) ∧ SafeC M := by
  simp [admissible] at h
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ h.1
  exact ⟨⟨s, mem_initsC hs⟩, verifyCN_sound h.2⟩

theorem safety_sound {r : Plan} {t : TFull} (h : safety r t = true) : Mandatory r t := by
  unfold safety at h
  unfold Mandatory
  split at h <;> rename_i he
  · simp [he] at h ⊢
    exact ⟨h.1, verifyAssumed_sound h.2⟩
  · simp only [he]
    exact admissible_sound h

def lawCheck (g : Graph) (m : String) (p : Request) : Bool :=
  match accept g (m ++ "_laws") with
  | .error _ => false
  | .ok u => p.emitted && (u.invNames.any fun n => "Laws::" ++ n == p.alias) &&
      admissible u.model.M

def checkOne (g : Graph) (m : String) (r : Plan) (t : TFull) (p : Request) : Bool :=
  match p.kind with
  | .invariant => !r.stateless && (t.invNames.zip t.model.M.invs).any (·.1 == p.alias)
  | .step_property => !r.stateless && (t.stepPropNames.zip t.model.M.stepProps).any (·.1 == p.alias)
  | .temporal => t.meaning.props.any fun q => q.1 == p.alias
  | .law => lawCheck g m p
  | .refinement => checkElabRefine (Tr.Frontend.tr g) m p.index (plainly2 verifyRefineN)

def needsLive (r : Plan) := r.fairness || r.claims.any (·.kind == .temporal)

def ExactCoverage (r : Plan) (t : TFull) : Prop :=
  (r.claims.map Request.key).Nodup ∧
  ((r.claims.filter (·.kind == .refinement)).map Request.index).Nodup ∧
  ((r.claims.filter (·.kind == .law)).map Request.alias).Nodup ∧
  ((r.claims.filter (·.kind == .temporal)).map Request.alias).Nodup ∧
  (r.claims.filter (·.kind == .temporal)).map Request.alias = t.meaning.props.map Prod.fst ∧
  (r.claims.filter (·.kind == .step_property)).map Request.alias = t.stepPropNames ∧
  (r.claims.filter (·.kind == .invariant)).map Request.alias = t.invNames.filter (· != typesName)

instance (r : Plan) (t : TFull) : Decidable (ExactCoverage r t) := by
  unfold ExactCoverage
  infer_instance

def checkModel (g : Graph) (m : String) : Bool :=
  match requests g m, accept g m with
  | .ok r, .ok t =>
    r.aligned && !(r.settings.any (·.1 == "view")) && safety r t && decide (ExactCoverage r t) &&
    (!needsLive r || checkElabProps (Tr.Frontend.tr g) m) &&
    r.claims.all (checkOne g m r t)
  | _, _ => false

/-- Safety is joint. No negative aggregate identifies a predicate. -/
def Satisfied (g : Graph) (m : String) (t : TFull) (p : Request) : Prop :=
  match p.kind with
  | .invariant => ∃ φ, (p.alias, φ) ∈ t.invNames.zip t.model.M.invs ∧ SafeC t.model.M
  | .step_property => ∃ φ, (p.alias, φ) ∈ t.stepPropNames.zip t.model.M.stepProps ∧ SafeC t.model.M
  | .temporal => ∃ q ∈ t.meaning.props, q.1 = p.alias ∧ q.2.Holds t.model.M
  | .law => ∃ u, accept g (m ++ "_laws") = .ok u ∧ p.emitted = true ∧
      (∃ n ∈ u.invNames, "Laws::" ++ n = p.alias) ∧ SafeC u.model.M
  | .refinement => ElabRefines (Tr.Frontend.tr g) m p.index

theorem checkModel_sound {g : Graph} {m : String} (h : checkModel g m = true) :
    ∃ r t, requests g m = .ok r ∧ accept g m = .ok t ∧
      Resolved g m r ∧ Mandatory r t ∧
      (∀ x ∈ r.settings, x.1 ≠ "view") ∧ ExactCoverage r t ∧
      (needsLive r = true → ElabProps (Tr.Frontend.tr g) m) ∧
      ∀ p ∈ r.claims, Satisfied g m t p := by
  unfold checkModel at h
  split at h
  · next r t hr ht =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨ha, hv⟩, hs⟩, hc⟩, hl⟩, hall⟩ := h
    have live : needsLive r = true → ElabProps (Tr.Frontend.tr g) m := by
      intro hn
      simp [hn] at hl
      exact checkElabProps_sound hl
    have safe (hn : r.stateless = false) : SafeC t.model.M := by
      simp [safety, hn] at hs
      exact (admissible_sound hs).2
    refine ⟨r, t, hr, ht, resolved_of_requests hr ha, safety_sound hs,
      by simpa using hv, hc, live, ?_⟩
    intro p hp
    have a := hall p hp
    unfold checkOne at a
    unfold Satisfied
    cases hk : p.kind <;> simp [hk] at a ⊢
    · exact ⟨a.2, safe a.1⟩
    · exact ⟨a.2, safe a.1⟩
    · obtain ⟨q, hq⟩ := a
      obtain ⟨u, hu, _, _, _, _, _, _, _, hold⟩ :=
        live (by simp [needsLive]; exact Or.inr ⟨p, hp, hk⟩)
      change (TFull.meaning <$> accept g m) = .ok u at hu
      rw [ht] at hu
      cases hu
      exact ⟨p.alias, q, hq, rfl, hold _ hq⟩
    · unfold lawCheck at a
      split at a
      · cases a
      · next u hu =>
        simp at a
        exact ⟨u, hu, a.1.1, a.1.2, (admissible_sound a.2).2⟩
    · exact elabRefinesN a
  · cases h

end Pipeline.Ledger
