import Pipeline.Ledger.Expectation
import Lean.CoreM
import Lean.Util.CollectAxioms

/-! Experimental F0019 / F0023. A false assumption with different suite expectations. -/

namespace Pipeline.Ledger.Expectation.Controls
open Pipeline.Surface.Tr _root_.Surface _root_.Surface.Check

def assumptions (s : St) :=
  (((setting s "assumptions").map Pipeline.Surface.Tr.listOf).getD []).mapM (assumption s)

/-- The assumptions-only translator reads presence, never the expectation
payload, once the assumption terms and deadlock setting are fixed. -/
theorem sameStateless {s t : St} (hs : stateless s = true) (ht : stateless t = true)
    (dead : deadlockOf s = deadlockOf t) (terms : assumptions s = assumptions t)
    (present : (setting s "expect").isSome = (setting t "expect").isSome) :
    trFull s = trFull t := by
  unfold assumptions at terms
  have model : trModel s = trModel t := by
    simp only [trModel,trModelWith, hs, ht, ↓reduceIte, terms, dead]
  simp only [trFull,trFullFrom, hs, ht, model, present, ↓reduceIte]

def idAt (x : String) (lo : Nat) : Ident := ⟨x, lo, lo + x.utf8ByteSize⟩
def path (x : String) (lo : Nat) : Path := ⟨[idAt x lo], (idAt x lo).span⟩
def ref (x : String) (lo : Nat) : Expr := .mk (.path (path x lo)) (idAt x lo).span

def bad : FnItem :=
  { isSpec := false, kind := .fn, name := idAt "bad" 3, selfParam := none, params := []
    ret := .mk (.path (path "Bool" 12) []) ⟨12,16⟩
    body := .mk [] (.mk (.bool false) ⟨19,24⟩) ⟨17,26⟩, span := ⟨0,26⟩ }

def model (e : Option Expr) : ModelItem :=
  ⟨idAt "demo" 33, none, ([
    .set (idAt "assumptions" 40) (.mk (.seq [ref "bad" 55]) ⟨54,59⟩) ⟨40,60⟩] ++
    e.toList.map fun v => .set (idAt "expect" 61) v ⟨61,85⟩), ⟨27,87⟩⟩

def graph (e : Option Expr) : Graph :=
  ⟨"expect.spock", ".", ["demo"], [("demo", none)],
    [⟨"expect.spock", some "expect", ⟨[.fn bad, .model (model e)]⟩⟩]⟩

def cx (s : St) : Cx := { st := s, unit := 0, key := "bad", fn := "bad", stack := ["bad"] }

/-- Exactly the records this fixture reads from the checker. -/
structure Recorded (s : St) (x : Expr) : Prop where
  stateless : Pipeline.Surface.Tr.stateless s = true
  entries : entriesOf s = (model (some x)).entries
  fn : refFn s (ref "bad" 55) = .ok (bad, 0, "bad")
  plain : (cx s).wantAtRec (cx s).unit ⟨19,24⟩ = none

variable {s t : St} {x y : Expr}

theorem badTerm (h : Recorded s x) : assumption s (ref "bad" 55) = .ok (Tm.boolLit false) := by
  rw [assumption, h.fn]
  change trBlockAt 1000 .empty (fun _ => none) (cx s) .bool [] (.mk (.bool false) ⟨19,24⟩) = _
  rw [trBlockAt, trBlock, tr, h.plain]
  rfl

/-- Arbitrary payloads, including named expectations. Only input records
are hypotheses. In particular neither translation success nor equality is assumed. -/
theorem same (h : Recorded s x) (g : Recorded t y) : trFull s = trFull t := by
  apply sameStateless h.stateless g.stateless
  · rw [deadlockOf, deadlockOf, setting, setting, h.entries, g.entries]; rfl
  · have one {a : St} {v : Expr} (r : Recorded a v) :
        ((setting a "assumptions").map Pipeline.Surface.Tr.listOf).getD [] = [ref "bad" 55] := by
      rw [setting, r.entries]; rfl
    simp only [assumptions, one h, one g, List.mapM_cons, badTerm h, badTerm g, List.mapM_nil]
  · rw [setting, setting, h.entries, g.entries]; rfl

/-- This is equality of two successful translations. The report is of
the false term in that common model, before and after the grade flips. -/
theorem flip (info : ModelInfo) (names : info.assumptions = ["bad"])
    (h : Recorded s (ref "ok" 70)) (g : Recorded t (ref "assumption" 70)) :
    ∃ a, trFull s = .ok a ∧ trFull t = .ok a ∧
      a.model.M.assumes = [.boolLit false] ∧
      a.model.M.ev (fun _ => none) (.boolLit false) = .ok (.bool false) ∧
      let r : Report Unit := ⟨.violation .assumption "bad", [], ()⟩
      let before := assess (classify s info a) r
      let after := assess (classify t info a) r
      before.verdict = .ok .mismatch ∧ after.verdict = .ok .matched ∧
        before.report = r ∧ after.report = r := by
  have one : ((setting s "assumptions").map Pipeline.Surface.Tr.listOf).getD [] =
      [ref "bad" 55] := by rw [setting, h.entries]; rfl
  have dead : deadlockOf s = .ok true := by rw [deadlockOf, setting, h.entries]; rfl
  have old : setting s "expect" = some (ref "ok" 70) := by rw [setting, h.entries]; rfl
  have new : setting t "expect" = some (ref "assumption" 70) := by rw [setting, g.entries]; rfl
  have parsed : decode t info (some (ref "assumption" 70)) = .ok (.violation .assumption none) := by
    cases info
    dsimp only at names
    cases names
    rfl
  rw [← same h g]
  simp only [trFull,trFullFrom, trModel,trModelWith, h.stateless, ↓reduceIte, one, List.mapM_cons,
    List.mapM_nil, badTerm h, dead, classify, old, new, parsed]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def named (kind name : String) : Expr :=
  .mk (.call (ref kind 70) [.mk none (ref name 81)]) ⟨70,85⟩

/-- Run the real checker and translator. Produce the fixture's report only
after observing its single assumption evaluate to false. -/
private def observe (e : Option Expr) (want : Want) (expected : Grade) : E Pipeline.Model := do
  let c ← read (graph e) "demo"
  let t := c.translation
  let m := t.model.M
  unless t.assumptionsOnly && c.source.isSome == e.isSome &&
      t.ignored == (if e.isSome then ["expect"] else []) && c.backlog.isEmpty do
    throw "lost expectation metadata"
  unless (← c.expected) == want do throw "wrong expectation or target"
  let [a] := m.assumes | throw "wrong assumptions"
  let .ok (.bool false) := m.ev (fun _ => none) a | throw "missing false assumption"
  let result := assess c ⟨.violation .assumption "bad", [], a⟩
  unless (← result.verdict) == expected && result.report.outcome == .violation .assumption "bad" &&
      result.report.evidence == a do throw "wrong grade or lost violation"
  return m

private def differential : E Unit := do
  let baseline ← observe (some (ref "ok" 70)) .ok .mismatch
  let anyName ← observe (some (ref "assumption" 70)) (.violation .assumption none) .matched
  let exactName ← observe (some (named "assumption" "bad"))
    (.violation .assumption (some "bad")) .matched
  let absent ← observe none .ok .mismatch
  unless baseline == anyName && baseline == exactName && baseline == absent do
    throw "expectation changed the translated model"
  if let .ok _ := read (graph (some (named "assumption" "other"))) "demo" then
    throw "unknown target accepted"
  if let .ok _ := read (graph (some (ref "bogus" 70))) "demo" then
    throw "unknown expectation accepted"
  if let .ok _ := read (graph (some (ref "empty_init" 70))) "demo" then
    throw "assumptions alone cannot have an empty initializer"
  -- Exercise the stateful ignored-key reader with simultaneous gaps.
  let st ← Pipeline.Surface.Front.run (graph (some (ref "ok" 70))) "demo"
  let init := ModelEntry.set (idAt "init" 90) (ref "start" 97) ⟨90,102⟩
  let stateful := { st with model := { st.model with entries := init :: st.model.entries } }
  unless (← decode stateful {} (some (ref "empty_init" 70))) == .emptyInit do
    throw "lost empty initialization expectation"
  if let .ok _ := decode stateful {} (some (named "empty_init" "bad")) then
    throw "empty initialization cannot name a target"
  let extra := ["properties", "fairness", "symmetry"].map fun k =>
    ModelEntry.set (idAt k 90) (ref "item" 104) ⟨90,108⟩
  let mixed := { st with model := { st.model with entries := st.model.entries ++ extra } }
  unless ignoredOf mixed false [] == ["expect", "properties", "fairness", "symmetry"] &&
      ignoredOf mixed true [("p", "unsupported")] == ["expect", "properties", "symmetry"] &&
      ignoredOf mixed true [] == ["expect", "symmetry"] do
    throw "expectation obscured a separate ignored key"

private def check (want : Want) (actual : Outcome) (missing : List String := []) :=
  grade want ⟨actual, missing, ()⟩

theorem priorities (w : Want) :
    check w (.error "bad") ["pending"] = .error ∧
    check w (.violation .assumption "bad") ["pending"] = .incomplete := by
  exact ⟨rfl, rfl⟩

theorem emptyInitGrade (w : Want) (missing : List String) :
    check w .emptyInit missing = .matched ↔ w = .emptyInit ∧ missing = [] := by
  cases w <;> cases missing <;> simp [check, grade]

theorem boundaries :
    check .ok .ok = .matched ∧ check .deadlock .deadlock = .matched ∧
    check .ok .emptyInit = .error ∧ check .emptyInit .ok = .mismatch ∧
    check .emptyInit (.violation .assumption "bad") = .mismatch ∧
    check (.violation .assumption none) .emptyInit = .error ∧
    check .emptyInit (.error "no initial state was generated") = .error ∧
    check .ok .deadlock = .mismatch ∧ check .ok .ok ["pending"] = .incomplete ∧
    check (.violation .invariant (some "a")) (.violation .invariant "b") = .mismatch ∧
    check (.violation .stepProperty none) (.violation .property "p") = .mismatch ∧
    check (.violation .property (some "p")) (.violation .stepProperty "p") = .mismatch ∧
    check (.violation .property (some "p")) (.violation .property "p") = .matched := by
  decide

#eval show Lean.CoreM Unit from do
  match differential with
  | .error msg => throwError "expectation differential: {msg}"
  | .ok _ => IO.println "Expectation differential: same model, mismatch to match, violation retained"
  let audited := [``ignoredOf_expect, ``full_expect, ``classification, ``projection, ``retained,
            ``violation, ``sameStateless, ``badTerm, ``same, ``flip, ``priorities, ``emptyInitGrade, ``boundaries]
  unless audited.length == 13 && audited.eraseDups.length == 13 do
    throwError "expected 13 distinct expectation declarations"
  for n in audited do
    let axs ← Lean.collectAxioms n
    for a in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{n} depends on {a}"
    IO.println s!"{n}: {axs.toList}"

end Pipeline.Ledger.Expectation.Controls
