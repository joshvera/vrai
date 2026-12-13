import Pipeline.Surface.Tr.FragmentWitness
import Pipeline.Surface.Tr.Accept

/-!
# Experimental F0019 / #248 translation obligation (blocked)

`incomplete` refutes the exact four-body obligation for a named state parameter.
Even for receiver-only methods, `capture_path` shows how the match temporary
in `trMatchA` shadows a legal source variable. Both its constructor fast path and its sequential fallback use this extended context.
Neither a restriction on identifiers nor a translation-success premise would
resolve the obligation.
-/

namespace Pipeline.Surface.Tr.Fragment

open TypedTLA

def Binding.resolved (f : Binding) : ResolvedFn :=
  (f.decl, 0, "::".intercalate f.path)

/-- Use the actual four bodies selected on the source side. Require the
corresponding actions and predicates, including order, identities, settings
and absence of any additional or unhandled requests. -/
def Retains (src : Source) (st : _root_.Surface.Check.St) (t : TFull) : Prop :=
  let S := t.model.S
  ∃ i n c v,
    stepActOf st S src.init.resolved (fun _ => none) false = .ok i ∧
    stepActOf st S src.next.resolved (Model.selfTy S) true = .ok n ∧
    statePredFn st S (fun _ => none) src.constraint.resolved = .ok c ∧
    statePredFn st S (fun _ => none) src.invariant.resolved = .ok v ∧
    t.model.M = { init := i.a, next := n.a, constraints := [c.e], invs := [v.e],
                  deadlock := true, cfg := elabCfg } ∧
    t.state = src.layout.state ∧ t.assumptionsOnly = false ∧
    t.invNames = [src.invariant.decl.name.text] ∧
    t.constraintNames = [src.constraint.decl.name.text] ∧
    t.stepConstraintNames = [] ∧ t.stepPropNames = [] ∧ t.terminalName = none ∧
    t.props = [] ∧ t.propErrs = [] ∧ t.ignored = [] ∧ t.stabs = [] ∧ t.leads = [] ∧
    t.inductiveInv = some [] ∧ t.rankings = .ok []

def Complete : Prop :=
  ∀ g m src, Valid g m src → ∃ st t,
    Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
    t.model.M.Typed t.model.S ∧ Retains src st t

/-- The variable spelling used by the translator for source lets is
bounded by the two source identifiers and a separator. Length does
not give freshness against generated names such as `__s`. -/
theorem local_bytes (cx : Cx) (x : String) (hf : short cx.fn) (hx : short x) :
    (cx.name x).utf8ByteSize ≤ 65 := by
  have dot : ".".utf8ByteSize = 1 := by decide
  simp only [short, Bool.and_eq_true, decide_eq_true_eq] at hf hx
  simp only [Cx.name, String.utf8ByteSize_append, dot]
  omega

/-- The first concrete obligation any proof of completeness must discharge. -/
theorem capture_required (h : Complete) :
    ∃ t, accept (Witness.graph "__s") "demo" = .ok t := by
  obtain ⟨src, valid⟩ := Witness.capture_valid
  obtain ⟨_, t, _, _, ok, _⟩ := h _ _ src valid
  exact ⟨t, ok⟩

/-- Independent of all of the checker tables. A single named state
parameter passes source typing but the actual predicate entry point
requires a receiver. -/
theorem named_refused (st : _root_.Surface.Check.St) (S : Ty) (f : Binding)
    (h : f.decl.selfParam.isNone = true) :
    statePredFn st S (fun _ => none) f.resolved =
      .error s!"translator: {f.decl.name.text} is not a predicate" := by
  simp [statePredFn, Binding.resolved, h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- Counterexample to the exact four-body obligation, specifically its
invariant clause. This does not claim a kernel computation of `accept`. -/
theorem incomplete : ¬ Complete := by
  intro h
  obtain ⟨src, valid, hn⟩ := Witness.named_valid
  obtain ⟨st, t, _, _, _, _, retained⟩ := h _ _ src valid
  obtain ⟨_, _, _, v, _, _, _, hv, _⟩ := retained
  rw [named_refused st t.model.S src.invariant hn] at hv
  contradiction

private theorem lookup_extended (Γ : TyEnv) (x : Var) (t : Ty) :
    Tm.var (Φ := .empty) (Γ := Γ.extend x t) x =
      .ok ⟨t, .mk (.var x) (.var (by simp [TyEnv.extend]))⟩ := by
  unfold Tm.var
  split <;> rename_i h <;> simp [TyEnv.extend] at h
  subst_vars
  rfl

/-- Even with correct source resolution, the variable lookup under the
match binder returns the two-tag sum, so the Int field check fails.
This local theorem does not compute the graph's checker hash maps. -/
theorem capture_path (cx : Cx) (Γ : TyEnv) (fuel : Nat) (sp : SSpan)
    (localName : cx.resAtRec cx.unit sp = some (.local_ "__s")) :
    let x := cx.name "__s"
    let arm := (Γ.extend x .int).extend x (Front.sumTy [.bool, .bool])
    (do
      let v ← trPath (fuel + 1) .empty arm (cx.bind "__s") sp
      v.at .int "an expression") = .error "translator: an expression has the wrong type" := by
  have res : (cx.bind "__s").res sp = .ok (.local_ "__s") := by
    change (match cx.resAtRec cx.unit sp with
      | some r => pure r
      | none => throw s!"translator: no resolution at {sp.lo}-{sp.hi}") = _
    rw [localName]
    rfl
  simp only [trPath, res, bind, Except.bind]
  simp only [Cx.bind, Cx.bindVar, List.lookup, beq_self_eq_true, lookup_extended]
  rfl

end Pipeline.Surface.Tr.Fragment
