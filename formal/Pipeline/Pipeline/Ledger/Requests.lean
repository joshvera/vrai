import Pipeline.Ledger.Rankings
import Pipeline.Surface.Tr.Refine

/-! Experimental F0019 / F0023. Turn the F0017 requests in the checked
translation into obligations, not verdicts. The supported ranking fragment
has one direct fair action, one unguarded level per target and unambiguous
targets. Refuse other shapes instead of guessing by suffix or list position.

## What the ten checked models ask for (Spock 0.18)

Paths below are relative to `spock/`. Each nonempty `inductive` list
strengthens the ordinary checks and supplies the conjunction for proof.

* `examples/natural_stock.spock:32–50`: `two_units`, `lost_unit` request
  `conservation` (free + held = 2). The latter can drop a reserved unit.
* `examples/stock_ledger.spock:25–49`: `conserved`, `lost_unit` request
  `conservation` and `nonnegative` (both balances ≥ 0). The latter omits
  the return credit. Both lost-unit expectations are separate requests.
* `specs/lock_hs.spock:75–91,137–142`: `two_procs` requests `inv_hs`
  (stuttering and turn), `lock_inv` on the projection and `lock_held`
  (lock = 1 or some process in Cs or L2).
* `specs/ewd998.spock:131–179,242–312`: `small`, `small_live` (N=3),
  `four` (N=4), `five` (N=5) and `six` (N=6) request `type_ok` (pending
  nonnegative), `inv` (equal message and counter totals and P1∨P2∨P3∨P4)
  and `qb` (two-sided token sum bound). The last two use `ring_constraint`,
  the others `state_constraint`.
* All four EWD models except `small` also request **two** rankings each
  (same file, lines 204–226,255–312). Both use round × N + token position
  and weakly fair `State::system`. The first covers the fairness of
  `async_termination_detection::main` via `State::as_td` (weak fairness of
  detect_termination, `specs/async_termination_detection.spock:124`).
  The second covers `State::liveness`: termination leads to its detection.

## Consumers, under crates/

* `spock_engine/src/compile.rs:586–592` extends ordinary predicates by
  function identity, `search.rs:573–590` can report an invariant failure.
  `spock_smt/src/encode.rs:673–685` and `symbolic.rs:939–941` also keep
  the whole predicates. In particular the old proof-only description of
  `inductive` at `Tr.ignoredKeys` does not describe explicit search.
* `spock_smt/src/encode.rs:735–741` and `prove.rs:1140–1163,1466–1495,1634–1662`:
  deductive proof checks initiation, preservation and implication of the
  ordinary invariants in the constrained system. Excluded-state checks
  there concern ordinary invariants. Other safety obligations remain.
* `spock_types/src/lower/ranking.rs:1–23,133–210,229–252,287–345,516–591,632–665`:
  rankings are proof obligations, unused in explicit search. Within the
  relevant region they need a natural rank, helper enabledness and
  nonincrease on the relevant steps, strict on helper moves. There are
  also stay and sub-action conditions. `spock_smt/src/prove/liveness.rs:54–72,98–120`
  requires VCs 0–5 for certification. VC 6 (agreement with unconstrained
  enabledness) is advisory. No engine liveness verdict follows here.
-/

namespace Pipeline.Ledger.Obligations
open Pipeline.Surface (RankingD)
open Pipeline.Surface.Tr
open _root_.Surface.Check (St pathText)
open TypedTLA

private theorem bind_ok {α β : Type} {x : E α} {f : α → E β} {v : β} :
    (x >>= f) = .ok v ↔ ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x <;> simp [Bind.bind, Except.bind]

def refs (st : St) (k : String) := ((setting st k).map Pipeline.Surface.Tr.listOf).getD []

/-- Both fields come from the same state and layout. In particular the
declared type predicate is retained and a failed conjunct is not skipped. -/
theorem source {st : St} {t : TFull} (ok : trFull st = .ok t) (state : stateless st = false) :
    ∃ b c S ty, behaviorOf st = .ok b ∧ stateOf st = .ok (c, S) ∧
      typeOkOf st c t.model.S b.init.2.1 = .ok ty ∧
      t.inductiveInv = ((refs st "inductive").mapM (statePred st t.model.S)).toOption.map
        (ty.toList ++ ·) ∧ t.rankings = trRankings st t.model.S := by
  simp only [trFull,trFullFrom, state, Bool.false_eq_true, ↓reduceIte, bind_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨_, _, b, hb, ⟨c, S⟩, hc, ty, ht, _, _, _, _, _, _, _, _, _, _, rfl⟩ := ok
  exact ⟨b, c, S, ty, hb, hc, ht, rfl, rfl⟩

private theorem map_all {α β : Type} {f : α → E β} (p : β → Prop) {es : List α} {xs : List β}
    (ok : es.mapM f = .ok xs) :
    (∀ x ∈ xs, p x) ↔ ∀ e ∈ es, ∃ x, f e = .ok x ∧ p x := by
  induction es generalizing xs with
  | nil => simp [List.mapM_nil, pure, Except.pure] at ok; simp [ok]
  | cons e es ih =>
    simp only [List.mapM_cons, bind_ok, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨x, hx, rest, hr, rfl⟩ := ok
    simp [ih hr, hx]

inductive Target where
  | leads (p q : Expr)
  | refinement (spec : Model) (mapping : Expr)

structure Demand where
  name : String
  target : Target
  level : Level

def Demand.claim (d : Demand) (M : Model) : Prop :=
  match d.target with
  | .leads p q => MachineClosedC M ∧ LeadsToFC M p q
  | .refinement A f => ConstrainedRefines M A f

def Demand.requires (d : Demand) (M : Model) (I : Val → Prop) : Prop :=
  match d.target with
  | .leads p q => Leads M I p q d.level
  | .refinement A f => ∃ c : RefCertC M A f, c.Inv = I ∧ Refines c d.level

theorem Demand.sound {M : Model} (C : SafeCertC M) (d : Demand)
    (h : d.requires M C.Inv) : d.claim M := by
  unfold requires at h
  unfold claim
  cases ht : d.target <;> rw [ht] at h
  · exact Leads.sound C h
  · obtain ⟨c, _, proof⟩ := h
    exact Refines.sound c proof

/-- Resolve by the full path in the source setting. A refinement target
denotes all the spec's fairness conditions under its actual mapping. -/
def targets (st : St) (t : TFull) : E (List (String × Target)) := do
  let props ← match refs st "properties", t.meaning.leads with
    | [], [] => pure []
    | [e], [(name, p, q)] => do
      let path ← refPath e
      let (f, _, key) ← refFn st e
      unless pathText path == key && f.name.text == name do throw "ambiguous property"
      pure [(key, Target.leads p q)]
    | _, _ => throw "expected a unique leads-to property"
  let specs := st.model.entries.flatMap fun
    | .refines rs _ => rs
    | _ => []
  match specs with
  | [] => return props
  | [spec] =>
    let r ← trRefine st 0
    if r.spec.fairness.isEmpty then throw "refinement has no fairness"
    return (pathText spec.spec, .refinement r.spec r.map.e) :: props
  | _ => throw "expected a unique refinement"

def lower (ts : List (String × Target)) (r : RankingD) : E Demand := do
  let [(_, target)] := ts.filter (·.1 == r.target) | throw "unknown or ambiguous ranking target"
  let [{ guard := none, levels := [{ rank := .fn e, helper := some 0 }] }] := r.cases
    | throw "expected one unguarded function rank with its fairness helper"
  return ⟨r.target, target, ⟨e, 0⟩⟩

/-- A translated demand uses exactly the named target, rank expression
and helper position. The filtered list must have just one candidate. -/
theorem exact_level {ts : List (String × Target)} {r : RankingD} {d : Demand}
    (ok : lower ts r = .ok d) :
    d.name = r.target ∧ (ts.filter (·.1 == r.target)).map Prod.snd = [d.target] ∧
      r.cases = [⟨none, [⟨.fn d.level.rank, some d.level.helper⟩]⟩] := by
  unfold lower at ok
  split at ok
  · split at ok
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      subst d
      simp_all
    · contradiction
  · contradiction

def lowerAll (ts : List (String × Target)) (rs : List RankingD) : E (List Demand) := do
  if rs.isEmpty || !decide (rs.map (·.target)).Nodup then throw "empty or duplicate rankings"
  rs.mapM (lower ts)

/-- No source ranking disappears, even when two share a rank and helper. -/
theorem complete {ts : List (String × Target)} {rs : List RankingD} {ds : List Demand}
    (ok : lowerAll ts rs = .ok ds) :
    ds.length = rs.length ∧ ∀ r ∈ rs, ∃ d ∈ ds, lower ts r = .ok d := by
  unfold lowerAll at ok
  split at ok
  · contradiction
  rename_i present
  clear present
  induction rs generalizing ds with
  | nil => simp [List.mapM_nil, pure, Except.pure] at ok; simp [← ok]
  | cons r rs ih =>
    simp only [List.mapM_cons, bind_ok, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨d, hd, rest, hrest, rfl⟩ := ok
    obtain ⟨len, all⟩ := ih hrest
    refine ⟨by simp [len], ?_⟩
    intro r' hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨d, List.mem_cons_self, hd⟩
    obtain ⟨d', mem, h⟩ := all r' hr
    exact ⟨d', List.mem_cons_of_mem _ mem, h⟩

def inductionFor (st : St) (t : TFull) : E (List Expr) :=
  if t.assumptionsOnly || (refs st "inductive").isEmpty then .error "no nonempty inductive list"
  else match t.meaning.inductiveInv with
    | some es => .ok es
    | none => .error "inductive predicate failed to translate"

/-- Evaluating the actual induction list is equivalent to checking the
declared types and every individual source reference at the same state.
None of the source predicates may fail to translate or evaluate. -/
theorem translated {st : St} {t : TFull} {xs : List Expr}
    (ok : trFull st = .ok t) (state : stateless st = false)
    (readOk : inductionFor st t = .ok xs) :
    ∃ b c S ty, behaviorOf st = .ok b ∧ stateOf st = .ok (c, S) ∧
      typeOkOf st c t.model.S b.init.2.1 = .ok ty ∧
      ∀ s, AllTrue t.model.M xs s ↔
        (∀ p ∈ ty.toList, t.model.M.ev (Model.env s) p.e = .ok (.bool true)) ∧
        ∀ e ∈ refs st "inductive", ∃ p, statePred st t.model.S e = .ok p ∧
          t.model.M.ev (Model.env s) p.e = .ok (.bool true) := by
  obtain ⟨b, c, S, ty, hb, hc, ht, eq, _⟩ := source ok state
  refine ⟨b, c, S, ty, hb, hc, ht, ?_⟩
  simp only [inductionFor, TFull.meaning, eq] at readOk
  split at readOk
  · contradiction
  cases h : (refs st "inductive").mapM (statePred st t.model.S) with
  | error => simp [h, Except.toOption] at readOk
  | ok ps =>
    simp [h, Except.toOption] at readOk
    subst xs
    intro s
    rw [← map_all (fun p => t.model.M.ev (Model.env s) p.e = .ok (.bool true)) h]
    simp only [AllTrue, List.mem_map, List.mem_append]
    grind

private def helper (st : St) (t : TFull) : E Unit := do
  let [a] := refs st "fairness" | throw "expected one fairness condition"
  let some [.mk (.path _) _] := callArgs "weakly_fair" a <|> callArgs "strongly_fair" a
    | throw "expected a direct fairness action"
  if t.ignored.contains "fairness" || t.model.M.fairness.length != 1 then throw "fairness unavailable"

def rankingsFor (st : St) (t : TFull) : E (List Demand) := do
  helper st t
  lowerAll (← targets st t) (← t.rankings)

structure View where
  translation : TFull
  predicates : E (List Expr)
  demands : E (List Demand)

def classify (st : St) (t : TFull) : View :=
  ⟨t, inductionFor st t, rankingsFor st t⟩

def read (g : _root_.Surface.Graph) (m : String) : E View := do
  let st ← Pipeline.Surface.Front.run g m
  return classify st (← trFull st)

theorem projection (g : _root_.Surface.Graph) (m : String) :
    (read g m).map View.translation = (Pipeline.Surface.Front.run g m >>= trFull) := by
  unfold read
  cases Pipeline.Surface.Front.run g m with
  | error => rfl
  | ok st =>
    simp only [Bind.bind, Except.bind]
    cases trFull st <;> rfl

/-- Only remove requests from the *untranslated* view when represented.
Their truth is still owed. In particular a failed induction translation
prevents credit for rankings which depend on that very invariant. -/
def View.untranslated (v : View) : List String :=
  v.translation.ignored.filter fun k =>
    !(v.predicates.isOk && (k == "inductive" || (k == "rankings" && v.demands.isOk)))

theorem refused (v : View) (e : String) (h : v.predicates = .error e) :
    v.untranslated = v.translation.ignored := by
  simp [View.untranslated, h, Except.isOk, Except.toBool]

/-- This executes only the explicit-state reading. A successful check
cannot discharge induction or rankings. -/
def View.check (v : View) (fuel : Nat) : E Bool :=
  v.predicates.map fun xs => verifyCK (explicit v.translation.model.M xs) fuel

theorem View.check_sound (v : View) (fuel : Nat) (h : v.check fuel = .ok true) :
    ∃ xs, v.predicates = .ok xs ∧ SafeC v.translation.model.M ∧ Checked v.translation.model.M xs := by
  cases eq : v.predicates with
  | error => simp [check, eq, Except.map] at h
  | ok xs =>
    simp [check, eq, Except.map] at h
    exact ⟨xs, rfl, (explicit_iff _ _).mp (verifyCK_sound h)⟩

/-- A proof on exactly the requested strengthening certifies every
translated target, with the same level and mapping used by its obligations.
The checker does not synthesize these proofs. -/
theorem ranked {st : St} {t : TFull} {xs : List Expr} {ds : List Demand}
    (ok : trFull st = .ok t) (state : stateless st = false)
    (pred : inductionFor st t = .ok xs) (rank : rankingsFor st t = .ok ds)
    (ind : Induction t.model.M xs)
    (global : t.model.M.GlobalC)
    (rest : ∀ s, Inside t.model.M xs s → (t.model.M.evA (Model.env s) t.model.M.next).2 = false ∧
      t.model.M.Quiet s ∧ ∀ u, t.model.M.Next s u → t.model.M.StepOk s u)
    (proofs : ∀ d ∈ ds, d.requires t.model.M (Inside t.model.M xs)) :
    SafeC t.model.M ∧
    (∀ s, Reachable t.model.M.InitC t.model.M.NextC s →
      ∀ e ∈ refs st "inductive", ∃ p, statePred st t.model.S e = .ok p ∧
        t.model.M.ev (Model.env s) p.e = .ok (.bool true)) ∧
    ∃ ts rs, targets st t = .ok ts ∧ trRankings st t.model.S = .ok rs ∧
      ds.length = rs.length ∧ ∀ r ∈ rs, ∃ d ∈ ds, lower ts r = .ok d ∧ d.claim t.model.M := by
  obtain ⟨_, _, _, _, _, _, _, _, eq⟩ := source ok state
  simp only [rankingsFor, bind_ok, eq] at rank
  obtain ⟨_, _, ts, hts, rs, hrs, h⟩ := rank
  let C := ind.certificate global rest
  obtain ⟨len, all⟩ := complete h
  obtain ⟨_, _, _, _, _, _, _, allTrue⟩ := translated ok state pred
  refine ⟨C.safeC, ?_, ts, rs, hts, hrs, len, ?_⟩
  · intro s hs
    exact ((allTrue s).mp (C.reach hs).2).2
  intro r hr
  obtain ⟨d, mem, hd⟩ := all r hr
  exact ⟨d, mem, hd, d.sound C (proofs d mem)⟩

end Pipeline.Ledger.Obligations
