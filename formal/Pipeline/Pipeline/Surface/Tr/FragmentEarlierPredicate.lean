import Pipeline.Surface.Tr.FragmentEarlierFront

/-! # Experimental F0019 / #248, resolving an earlier predicate in the final state -/

namespace Pipeline.Surface.Tr.Fragment.Witness
open _root_.Surface _root_.Surface.Check Capture

inductive PredicateRequest
  | constraint
  | invariant

namespace PredicateRequest

def binding (src : Source) : PredicateRequest → Binding
  | .constraint => src.constraint
  | .invariant => src.invariant

def settingKey : PredicateRequest → String
  | .constraint => "constraints"
  | .invariant => "invariants"

def ref : PredicateRequest → SExpr
  | .constraint => methodRef "allowed" 419 429
  | .invariant => methodRef "safe" 450 457

def header (q : PredicateRequest) (i : ImplItem) (src : Source) : Header :=
  (some i.ty, (q.binding src).decl)

variable {i : ImplItem} {src : Source} {id : Nat} {last : St} {r : NamedLt}

theorem early (q : PredicateRequest) (sel : Selection i src) :
    (q.header i src).2.span.hi ≤ 338 := by
  cases q with
  | constraint => exact sel.early _ sel.roles.allow.mem
  | invariant => exact sel.early _ sel.roles.safe.mem

/-- Use both the resolution written by lowering and the definition retained
through the suffix. The result is the independently requested binding. -/
theorem selected (q : PredicateRequest) (sel : Selection i src)
    (a : r.Available src.layout id (q.header i src) last)
    (refs : ResolvedRefs last) :
    let b := q.binding src
    let fu := (b.decl, 0, "::".intercalate b.path)
    refFn last q.ref = .ok fu ∧ statePredFn last .int (fun _ => none) fu = .ok r.target ∧
    statePred last .int q.ref = .ok r.target := by
  have key : headerKey (q.header i src) = "::".intercalate (q.binding src).path := by
    cases q <;> simp only [headerKey, header, binding, sel.roles.allow.owner,
      sel.roles.allow.label, sel.roles.safe.label, sel.roles.allow.path, sel.roles.safe.path] <;> rfl
  have resolved : ∃ p sp, q.ref = .mk (.path p) sp ∧
      last.resAt.get? (0,p.span.lo,p.span.hi) = some (.fn (headerKey (q.header i src))) := by
    rw [key]
    cases q with
    | constraint =>
      rw [binding, sel.roles.allow.path]
      exact ⟨⟨[ident "S" 419, ident "allowed" 422], 419, 429⟩, ⟨419,429⟩, rfl, refs.2.2.2⟩
    | invariant =>
      rw [binding, sel.roles.safe.path]
      exact ⟨⟨[ident "S" 450, ident "safe" 453], 450, 457⟩, ⟨450,457⟩, rfl, refs.2.2.1⟩
  obtain ⟨p, sp, eq, hit⟩ := resolved
  obtain ⟨fn, pred⟩ := a.reference p sp hit
  dsimp only
  rw [eq, ← key]
  exact ⟨fn, a.translate, pred⟩

/-- The outer declarations, spec and model are fixed. Method order,
names of parameters, spans and covered bodies can vary. In particular,
the selected predicate need not be the last callable. -/
theorem front (q : PredicateRequest) (v : Valid (withMethods i) "demo" src)
    (pre post : Covered) (r : NamedLt)
    (order : (fileOf i).ast.items.flatMap headers =
      pre.map Sigma.fst ++ q.header i src :: post.map Sigma.fst)
    (shape : r.Shape (q.header i src)) :
    ∃ mo id st, declarationRun (withMethods i) (fileOf i) mo = .ok ([], st) ∧
      let h := q.header i src
      let mid := r.finish id h (afterCovered id st pre)
      let checked := r.checkedState id h st pre post
      let last := lowered id checked
      let b := q.binding src
      let fu := (b.decl, 0, "::".intercalate b.path)
      Check.defineCallables.run st = .ok ([], checked) ∧
      (Check.run false).run (initial (withMethods i) (fileOf i) mo) = .ok (info, last) ∧
      Front.run (withMethods i) "demo" = .ok last ∧ last.effects = [] ∧
      stateOf last = .ok (.def_ id, .int) ∧ Earlier h.2.span.hi mid last ∧
      r.Recorded id h last ∧ ResolvedRefs last ∧
      refFn last q.ref = .ok fu ∧ statePredFn last .int (fun _ => none) fu = .ok r.target ∧
      statePred last .int q.ref = .ok r.target ∧ refsFor last q.settingKey = [q.ref] ∧
      (refsFor last q.settingKey).mapM (statePred last .int) = .ok [r.target] ∧
      accept (withMethods i) "demo" = trFull last := by
  have sel := select_methods v
  obtain ⟨mo, id, st, hm, _, decl, entry, bodies, keep, earlier, cur, ordinary, a, _⟩ :=
    define_covered v (f := fileOf i) rfl pre post r order shape (by rw [sel.fields]; rfl)
  obtain ⟨run, front, effects, _, stateTy, refs, es, acceptEq⟩ :=
    front_after_bodies v hm decl entry bodies keep cur ordinary
  have lower := Earlier.lowered (r.checkedState id (q.header i src) st pre post) id (q.early sel)
  have final := a.transfer lower (Nat.le_refl _)
  obtain ⟨fn, pred, actual⟩ := q.selected sel final refs
  have field := r.fields a.input shape (by rw [sel.fields]; rfl)
  have label := (Prod.mk.inj (List.cons.inj (field.symm.trans sel.fields)).1).1
  have slot := final.slot
  rw [label] at slot
  have layout := state_of stateTy final.plain.clear slot
  have paths : refsFor (lowered id (r.checkedState id (q.header i src) st pre post))
      q.settingKey = [q.ref] := by
    cases q with
    | constraint => exact (predicate_entries es).1
    | invariant => exact (predicate_entries es).2
  refine ⟨mo, id, st, decl, bodies, run, front, effects, layout, earlier.trans lower,
    final.saved, refs, fn, pred, actual, paths, ?_, acceptEq⟩
  rw [paths, List.mapM_cons, actual]
  rfl

end PredicateRequest
end Pipeline.Surface.Tr.Fragment.Witness
