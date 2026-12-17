import Pipeline.Obligations
import Pipeline.Search
import Pipeline.Surface.Tr.Accept

/-! Experimental ordinary-model fairness. Keep projected actions out of
unflagged translation, effects, refinement and the weak-next shortcut. -/

namespace Pipeline.Surface.Tr.FairViews
open TypedTLA
open Pipeline.Obligations

def loc (unit : Nat) (e : SExpr) := s!"{unit}:{e.sp.lo}-{e.sp.hi}"

/-- The original rule for independent evaluation, and the typed action for
both enabledness and occurrence. Keep the strength in one place. -/
structure Clause (Γ : TyEnv) (S : Ty) where
  source : TFair .empty Γ S
  view : Option TypedTLA.Expr
  action : Ta .empty Γ S

def Clause.rule {Γ S} (f : Clause Γ S) : Rule :=
  ⟨f.source.act.a, f.source.strong, f.view⟩

/-- The view has its own formula scope. The continuation sees the original
self and one fresh, source-inexpressible successor binding, even under lets,
nested actions and choices. A false requirement disables just this return. -/
private def projecting (S : Ty) (scope : Cx) (x : String) (body : SExpr) :
    Out .empty (fun Γ => Ta .empty Γ S) where
  k Γ v := do
    let result ← v.at S "a fairness successor"
    let Δ := Γ.extend "$fairAfter" S
    let old ← tr 1000 .empty Δ (scope.bindVar x "self") body
    let new ← tr 1000 .empty Δ (scope.bindVar x "$fairAfter") body
    let changed := Tm.not (Tm.eq old.tm (← new.at old.ty "changes"))
    let after ← varAt (Φ := .empty) (Γ := Δ) "$fairAfter" S
    return Ta.letAct "$fairAfter" result (Ta.req changed (Ta.ret after))

/-- Empty nested families retain their position alongside real instances. -/
private abbrev InstanceRow (Γ : TyEnv) (S : Ty) :=
  String × Option (Clause Γ S)

/-- Traverse the source before expansion loses the occurrence and binder index.
Use the ordinary typed action translator for each leaf. The view runs on
a full state in its own environment, outside the action's local bindings. -/
private def expand (S : TypedTLA.Ty) :
    Nat → (Γ : TyEnv) → Cx → String → SExpr →
    E (List (InstanceRow Γ S))
  | 0, _, _, _, _ => fuelErr
  | fuel+1, Γ, cx, path, e => do
    match e with
    | .mk (.seq []) _ => return [(s!"{path}@{loc cx.unit e}", none)]
    | .mk (.seq es) _ =>
      return (← es.zipIdx.mapM fun (a,i) => expand S fuel Γ cx s!"{path}[{i}]" a).flatten
    | .mk (.block (.mk [] tail _)) _ | .mk (.quant .all [] (.mk [] tail _)) _ =>
      expand S fuel Γ cx path tail
    | .mk (.path p) _ =>
      let key := pathKey cx.st cx.unit p
      let some (f, u) := cx.st.fnDefs.get? key | throw s!"unresolved fairness {key}"
      if f.selfParam.isSome || !f.params.isEmpty then throw s!"fairness {key} takes parameters"
      let .mk [] tail _ := f.body | throw "statements in fairness"
      expand S fuel Γ { cx with unit := u, key, fn := cx.freshScope f.name.text }
        s!"{path}@{loc cx.unit e}/{key}" tail
    | .mk (.quant .all (.mk pat dom _ :: bs) body) sp =>
      let (d, c, _) ← binderDom 1000 .empty Γ cx pat.sp dom
      let t ← setElem "fairness" d.ty
      let (v, lets, cx') ← bindPat (Φ := .empty) 1000 (cx.quantScope pat) pat c t
      unless lets.isEmpty do throw "pattern in fairness"
      let elems : List (Tm .empty Γ t) ← closedElems "fairness" t d.tm.e
      let inner ← expand S fuel (Γ.extend v t) cx' path (.mk (.quant .all bs body) sp)
      if elems.isEmpty then return [(s!"{path}@{loc cx.unit e}/{v}", none)]
      return (← elems.zipIdx.mapM fun (x,i) => do
        let .ok value := evalM Pipeline.Surface.elabCfg .empty (fun _ => none) x.e | throw "fairness literal"
        return inner.map fun (site, row) =>
          (s!"{site}/{v}[{i}]={reprStr value}", row.map fun f =>
            (⟨⟨f.source.strong, Ta.letAct v x f.source.act⟩, f.view, Ta.letAct v x f.action⟩ :
              Clause Γ S))).flatten
    | .mk (.call op args) sp =>
      let (a, rest) ← match args with
        | .mk none a :: rest => pure (a, rest)
        | [named, .mk none a] => pure (a, [named])
        | _ => throw "missing fairness action"
      let bare : SExpr := .mk (.call op [.mk none a]) sp
      let [f] ← trFair S 1000 Γ cx bare
        | throw "expected a single fairness action"
      let clause : Clause Γ S ← match rest with
        | [] => pure ⟨f, none, f.act⟩
        | [.mk (some label) (.mk (.closure [.mk x _ _] body) _)] => do
          unless label.text == "changes" do throw "unknown fairness option"
          -- Check.Model.fairnessIn gives changes its own fresh formula body.
          let scope : Cx := { st := cx.st, unit := cx.unit, key := cx.key, fn := "changes" }
          let term ← tr 1000 .empty (Model.selfTy S) (scope.bindVar x.text "self") body
          let steps : Steps := ⟨_, Alg.act .empty S, projecting S scope x.text body⟩
          let [filtered] ← trFairIn steps 1000 Γ cx bare
            | throw "expected a single projected fairness action"
          pure ⟨f, some term.tm.e, filtered.act⟩
        | _ => throw "unsupported fairness view"
      let key := match a with
        | .mk (.path p) _ => pathKey cx.st cx.unit p
        | _ => "closure"
      return [(s!"{path}@{loc cx.unit e}/{key}", some clause)]
    | _ => throw s!"unsupported fairness at {loc cx.unit e}"

/-- Keep the parent even if a binder has zero instances. -/
def requests (st : _root_.Surface.Check.St) (S : TypedTLA.Ty) :
    E (List String × List (String × Clause (Model.selfTy S) S)) := do
  let some e := setting st "fairness" | return ([], [])
  if (listOf e).isEmpty then return ([s!"fairness@{e.sp.lo}"], [])
  let cx : Cx := { st, unit := (← behaviorOf st).unit, fn := "fair", self := some "self" }
  let mut empty := []
  let mut rows := []
  for (ref,i) in (listOf e).zipIdx do
    let path := s!"fairness[{i}]"
    let fs ← (expand S 1000 (Model.selfTy S) cx path ref).mapError
      (fun msg => s!"{path}@{loc cx.unit ref}: {msg}")
    for (site, row) in fs do
      match row with
      | none => empty := site :: empty
      | some f => rows := (site, f) :: rows
  return (empty.reverse, rows.reverse)

/-- Both experimental commands require every action and view to translate.
Use the source actions for the diagnostic graph. The property checker
installs the projected actions and validates them against these rules. -/
def sourceModel (st : _root_.Surface.Check.St) : E TModel := do
  if stateless st then throw "no transition system"
  unless st.effects.isEmpty do throw "effect fairness not supported"
  trModelWith st fun S _ => do
    let (_, rows) ← requests st S
    return rows.map (·.2.source)

/-- Check the *entire* enumeration, including siblings and successors outside
Next. A view that is undefined even at a disabled source is inconclusive.
For identity fairness the existing checker removes full-state stutter. -/
def checkedAt (M : Model) {S} (f : Clause (Model.selfTy S) S) (s : Val) : Bool :=
  defined M f.rule s && !(M.evA (Model.env s) f.action.a).2 &&
    (!f.view.isSome || decide (succs M f.action.a s = Obligations.counts M .engine f.rule s))

/-- Finite translation validation, independent of how the action was compiled.
On a checked projected row the consuming list preserves order and duplicates,
and its membership and nonemptiness have the two required meanings. -/
theorem checkedAt_sound (M : Model) {S} (f : Clause (Model.selfTy S) S) (s : Val)
    (hv : f.view.isSome = true) (h : checkedAt M f s = true) :
    defined M f.rule s = true ∧ (M.evA (Model.env s) f.action.a).2 = false ∧
    succs M f.action.a s = Obligations.counts M .engine f.rule s ∧
    (∀ t, t ∈ succs M f.action.a s ↔ NonStutterStep (ruleOn M .engine f.rule).act s t) ∧
    ((succs M f.action.a s).isEmpty = false ↔ Enabled (ruleOn M .engine f.rule).act s) := by
  simp only [checkedAt, hv, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  refine ⟨h.1.1, h.1.2, h.2, ?_, ?_⟩
  · rw [h.2]
    exact counts_iff M .engine f.rule s
  · rw [h.2]
    exact enabled_iff M .engine f.rule s

abbrev Rows (S : Ty) := List (String × Clause (Model.selfTy S) S)

def validate (M : Model) {S} (rows : Rows S) (states : List Val) : E Unit := do
  for (s,i) in states.zipIdx do
    for (site,f) in rows do
      unless checkedAt M f s do throw s!"fairness evaluation failed or projection disagreed at state {i}: {site}"

/-- Change only the fairness relation. In particular, do not project Next,
the reachable state space, or the model's obligations. -/
def install (m : TModel) (rows : Rows m.S) : TModel :=
  let M := { m.M with fairness := rows.map fun (_,f) => ⟨f.source.strong, f.action.a⟩ }
  ⟨M, m.S, {
    init := m.ok.init, next := m.ok.next, invs := m.ok.invs
    constraints := m.ok.constraints, stepConstraints := m.ok.stepConstraints
    stepProps := m.ok.stepProps, terminal := m.ok.terminal, assumes := m.ok.assumes
    fairness := by
      intro f h
      obtain ⟨⟨_, g⟩, _, rfl⟩ := List.mem_map.1 h
      exact g.action.ok }⟩

/-- Only the experimental property entry consumes this reading. Recompute coverage
after translating every occurrence, then validate before any closure or property
test, even if there are no properties. No search under a changed Next. -/
def checked (g : _root_.Surface.Graph) (name : String) : E (Meaning × List Val) := do
  let some entry := g.files.head? | throw "no entry file"
  let st ← Front.run g name
  let full ← trFullFrom st (sourceModel st)
  disciplineOf st (SurfaceErase.file entry.ast) name
  unless full.model.M.constraints.isEmpty && full.model.M.stepConstraints.isEmpty do
    throw "constraints not supported"
  let (_, rows) ← requests st full.model.S
  let m := install full.model rows
  let states ← searchSorted m.M
  validate m.M rows states
  return ({ full.meaning with model := m.M, ignored := ignoredOf st true full.propErrs }, states)

end Pipeline.Surface.Tr.FairViews
