import Pipeline.Surface.Tr.FragmentInferenceWitness
import Pipeline.Surface.Tr.FragmentVariantWitness
import Pipeline.Surface.Tr.FragmentVariantLoop
import Pipeline.Surface.Tr.FragmentVariantNested
import Pipeline.Surface.Tr.FragmentClassifyWitness
import Pipeline.Surface.Tr.FragmentTagLetWitness
import Pipeline.Surface.Tr.FragmentTypedChainWitness
import Pipeline.Surface.Tr.FragmentTypedChecked
import Pipeline.Surface.Tr.FragmentTypedTerms
import Pipeline.Surface.Tr.FragmentNestedCopies
import Pipeline.Surface.Tr.FragmentBranchOrder
import Pipeline.Surface.Tr.FragmentIntScopeOrder
import Pipeline.Surface.Tr.FragmentDerivedOrder
import Pipeline.Surface.Tr.FragmentFuelWitness
import Pipeline.Surface.Tr.FragmentGuardWitness
import Pipeline.Surface.Tr.FragmentScopedInitWitness
import Pipeline.Surface.Tr.FragmentAnnotatedWitness
import Pipeline.Surface.Tr.FragmentNestedAnnWitness
import Pipeline.Surface.Tr.FragmentRootFlagWitness
import Pipeline.Surface.Tr.FragmentArithmeticWitness
import Pipeline.Surface.Tr.FragmentScalarIdentity

/-!
# Experimental F0019 / #248 translation obligation

`Complete` is the open goal. The source judgment does not reference the
translator. The lemmas below concern the actual translator's binders.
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
bounded by the two source identifiers and a separator. -/
theorem local_bytes (cx : Cx) (x : String) (hf : short cx.fn) (hx : short x) :
    (cx.name x).utf8ByteSize ≤ 65 := by
  have dot : ".".utf8ByteSize = 1 := by decide
  simp only [short, Bool.and_eq_true, decide_eq_true_eq] at hf hx
  simp only [Cx.name, String.utf8ByteSize_append, dot]
  omega

/-- The source lexer excludes every compiler role, independently of the
stronger separation of target variables in `generated_ne_source`. -/
theorem generated_not_identifier (role suffix : String) :
    identifier (generated role suffix) = false := by
  unfold identifier
  simp only [generated, String.toList_append, show "$".toList = ['$'] from rfl,
    List.cons_append, List.nil_append]
  rfl

theorem match_bytes (cx : Cx) (hf : short cx.fn) :
    cx.matchVar.utf8ByteSize ≤ 35 := by
  change "$s".utf8ByteSize ≤ 35
  decide

theorem match_fresh (cx : Cx) (x : String) (hx : identifier x) :
    cx.name x ≠ cx.matchVar := by
  exact (generated_ne_source "s" "" cx.fn x).symm

private theorem lookup_var (Γ : TyEnv) (x : Var) (t : Ty) (h : Γ x = some t) :
    Tm.var (Φ := .empty) (Γ := Γ) x = .ok ⟨t, .mk (.var x) (.var h)⟩ := by
  unfold Tm.var
  split <;> rename_i he <;> rw [h] at he
  · cases he
    rfl
  · contradiction

/-- An expression resolving to the nearest local reads that local even
inside a match, including when it has the same type as the scrutinee. -/
theorem match_local (cx : Cx) (Γ : TyEnv) (fuel : Nat) (sp : SSpan)
    (x : String) (hx : identifier x) (t scrut : Ty)
    (resolution : cx.resAtRec cx.unit sp = some (.local_ x)) :
    let arm := (Γ.extend (cx.name x) t).extend cx.matchVar scrut
    ∃ v, trPath (fuel + 1) .empty arm (cx.bind x) sp = .ok v ∧
      v.ty = t ∧ v.tm.e = .var (cx.name x) := by
  have res : (cx.bind x).res sp = .ok (.local_ x) := by
    change (match cx.resAtRec cx.unit sp with
      | some r => pure r
      | none => throw s!"translator: no resolution at {sp.lo}-{sp.hi}") = _
    rw [resolution]
    rfl
  let arm := (Γ.extend (cx.name x) t).extend cx.matchVar scrut
  have localTy : arm (cx.name x) = some t := by
    simp [arm, TyEnv.extend, match_fresh cx x hx]
  refine ⟨⟨t, ⟨.var (cx.name x), .var localTy⟩⟩, ?_, rfl, rfl⟩
  simp only [trPath, res, bind, Except.bind]
  simp only [Cx.bind, Cx.bindVar, List.lookup, beq_self_eq_true]
  exact lookup_var arm _ _ localTy

/-- A valid source takes the ordinary binding path. Preserve any checker
error, without requiring that the front end has already succeeded. -/
theorem checked_state_valid {g : _root_.Surface.Graph} {m : String} {src : Source}
    (v : Valid g m src) (cx : Cx) (fn : SFn) :
    (Front.run g m >>= fun st => ({ cx with st } : Cx).checkedState fn) =
      (Front.run g m).map (fun st => ({ cx with st } : Cx).bindState fn) := by
  obtain ⟨f, mo, _, _, _, _, eq⟩ := front_plain v
  rw [eq]
  dsimp only
  let units : Array _root_.Surface.Check.SrcUnit := #[⟨f.ast, g.entry, "", none, []⟩]
  let model : _root_.Surface.Check.ResolvedModel := ⟨mo.name, mo.span, mo.entries⟩
  cases (_root_.Surface.Check.run false).run { units, model, record := true } with
  | error => rfl
  | ok result => cases result; rfl

/-- Neither translation may introduce a named state binding with effects. -/
theorem checked_state_effects (cx : Cx) (fn : SFn) (effects : cx.st.effects ≠ [])
    (named : fn.selfParam = none) : ∃ msg, cx.checkedState fn = .error msg := by
  cases h : cx.st.effects with
  | nil => exact False.elim (effects h)
  | cons => simp [Cx.checkedState, h, named]; exact ⟨_, rfl⟩

/-- For both state predicates and next actions, a named state input
resolves to the target's current record, even if another local shadows
the same name in the surrounding translation context. -/
theorem named_state (cx : Cx) (Γ : TyEnv) (fuel : Nat) (sp : SSpan) (S : Ty)
    (f : SFn) (x : _root_.Surface.Ident) (ty : _root_.Surface.TypeExpr) (loc : SSpan)
    (hr : f.selfParam = none) (hp : f.params = [.mk x ty loc])
    (resolution : cx.resAtRec cx.unit sp = some (.local_ x.text)) :
    ∃ v, trPath (fuel + 1) .empty (Γ.extend "self" S) (cx.bindState f) sp = .ok v ∧
      v.ty = S ∧ v.tm.e = .var "self" := by
  have res : (cx.bindState f).res sp = .ok (.local_ x.text) := by
    simp only [Cx.bindState, hr, hp]
    change (match cx.resAtRec cx.unit sp with
      | some r => pure r
      | none => throw s!"translator: no resolution at {sp.lo}-{sp.hi}") = _
    rw [resolution]
    rfl
  refine ⟨⟨S, ⟨.var "self", .var (by simp [TyEnv.extend])⟩⟩, ?_, rfl, rfl⟩
  simp only [trPath, res, bind, Except.bind]
  simp only [Cx.bindState, hr, hp, Cx.bindVar, List.lookup, beq_self_eq_true]
  exact lookup_var _ _ _ (by simp [TyEnv.extend])

/-- The conclusion of Complete for the independently valid capture family.
The source binder varies, while the other declarations and settings are fixed. -/
theorem Capture.complete {x : String} {src : Source} (v : Valid (Witness.graph x) "demo" src) :
    ∃ st t, Front.run (Witness.graph x) "demo" = .ok st ∧ trFull st = .ok t ∧
      accept (Witness.graph x) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨st, t, next, front, tr, accepted, ty, target, first, step, permit, check⟩ :=
    Capture.full_ok v
  refine ⟨st, Capture.withNames t src, front, tr, accepted, t.ok, ?_⟩
  obtain ⟨m, s, ok⟩ := t
  change s = .int at ty
  subst s
  refine ⟨_, _, _, _, first, step, permit, check, target, ?_⟩
  repeat constructor

namespace Witness
open _root_.Surface

/-- The conclusion of Complete for the variable-method witness family.
Coverage only describes syntax, in the file's actual traversal order.
Independent validity supplies all typing, placement and resolution facts. -/
theorem covered_complete {i : ImplItem} {src : Source} (v : Valid (withMethods i) "demo" src)
    (xs : Covered) (order : (fileOf i).ast.items.flatMap headers = xs.map Sigma.fst) :
    ∃ st t, Front.run (withMethods i) "demo" = .ok st ∧ trFull st = .ok t ∧
      accept (withMethods i) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨_, _, t, _, _, _, _, pass, full, accepted, ty, target, first, step, permit, check⟩ :=
    covered_full v xs order
  refine ⟨_, Capture.withNames t src, pass.front, full, accepted, t.ok, ?_⟩
  obtain ⟨m, s, ok⟩ := t
  change s = .int at ty
  subst s
  refine ⟨_, _, _, _, first, step, permit.term, check.term, target, ?_⟩
  repeat constructor

/-- The named state argument is read in the first action, then both
comparisons and the final initializer run before the translator. -/
theorem paired_complete :
    ∃ src st t, Valid (withMethods pairedMethods) "demo" src ∧
      Front.run (withMethods pairedMethods) "demo" = .ok st ∧ trFull st = .ok t ∧
      accept (withMethods pairedMethods) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨src, _, _, v, _⟩ := paired_front
  have limit : limitLt.Shape limitHeader :=
    ⟨rfl, rfl, ⟨ident "B" 94, ty "S" 97, ⟨94,98⟩, rfl⟩, ⟨⟨108,118⟩, rfl⟩⟩
  obtain ⟨st, t, ok⟩ := covered_complete v
    (firstVisits 1 ++ ⟨limitHeader, .comparison limitLt limit⟩ ::
      ⟨shadowHeader, .comparison shadowLt shadow_shape⟩ :: lastVisit) rfl
  exact ⟨src, st, t, v, ok⟩

/-- Both actions precede both nested Boolean predicates. -/
theorem copy_complete :
    ∃ src st t, Valid copyGraph "demo" src ∧ Front.run copyGraph "demo" = .ok st ∧
      trFull st = .ok t ∧ accept copyGraph "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨src, _, _, _, _, v, _⟩ := projection_callables
  obtain ⟨st, t, ok⟩ := covered_complete (i := copyMethods) v
    (⟨stepHeader, .copy copyStep .receiver rfl (sp := ⟨73,103⟩) rfl⟩ ::
     ⟨initHeader, .literal copyInit rfl (sp := ⟨128,142⟩) rfl⟩ ::
     copyPredicates.map fun a => ⟨a.1, .visit a.2⟩) rfl
  exact ⟨src, st, t, v, ok⟩

/-- A constructor-shadowing local initializer before the last predicate. -/
theorem local_complete :
    ∃ src st t, Valid localGraph "demo" src ∧ Front.run localGraph "demo" = .ok st ∧
      trFull st = .ok t ∧ accept localGraph "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨src, _, _, _, _, v, _⟩ := local_callables
  obtain ⟨st, t, ok⟩ := covered_complete (i := localMethods) v
    (firstVisits 2 ++ ⟨localHeader, .binding localInit rfl (sp := ⟨143,168⟩) rfl⟩ ::
      afterLocal.map fun a => ⟨a.1, .visit a.2⟩) rfl
  exact ⟨src, st, t, v, ok⟩

end Witness

/-- The conclusion of Complete for the reordered request family.
The header list classifies source syntax. All resolutions and all
successful checker and translator runs follow from the inputs below. -/
theorem Positions.complete {g : _root_.Surface.Graph} {f : _root_.Surface.SourceFile}
    {p : Positions} {src : Source} (v : Valid g "demo" src)
    (hf : g.files = [f]) (form : p.Form f) (xs : Covered)
    (order : f.ast.items.flatMap headers = xs.map Sigma.fst) :
    ∃ st t, Front.run g "demo" = .ok st ∧ trFull st = .ok t ∧ accept g "demo" = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨_, _, t, _, _, _, _, pass, full, accepted, ty, target, first, step, permit, check⟩ :=
    Positions.full v hf form xs order
  refine ⟨_, Capture.withNames t src, pass.front, full, accepted, t.ok, ?_⟩
  obtain ⟨m, s, ok⟩ := t
  change s = .int at ty
  subst s
  refine ⟨_, _, _, _, first, step, permit.term, check.term, target, ?_⟩
  repeat constructor

namespace Witness

theorem split_complete :
    ∃ src st t, Valid splitGraph "demo" src ∧ Front.run splitGraph "demo" = .ok st ∧
      trFull st = .ok t ∧ accept splitGraph "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨src, _, _, _, _, v, _⟩ := split_front
  obtain ⟨xs, order⟩ := split_covered
  obtain ⟨st, t, ok⟩ := Positions.complete v (f := splitFile) rfl
    (p := splitPositions) ⟨rfl, rfl⟩ xs order
  exact ⟨src, st, t, v, ok⟩

theorem Renamed.complete :
    ∃ src st t, Valid Renamed.graph "demo" src ∧ Front.run Renamed.graph "demo" = .ok st ∧
      trFull st = .ok t ∧ accept Renamed.graph "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨⟨src, v⟩, xs, order⟩ := Renamed.inputs
  obtain ⟨st, t, ok⟩ := Positions.complete v (f := Renamed.file) rfl
    (p := splitPositions) ⟨rfl, rfl⟩ xs order
  exact ⟨src, st, t, v, ok⟩

end Witness

namespace Inventory
open _root_.Surface _root_.Surface.Check

/-- At the state with all four request writes, no additional translation
obligation comes from request spelling, ordering, names or metadata.
The right side still requires the layout and all four actual bodies. -/
theorem Result.retention_iff {src : Source} {ps : Paths} {id : Nat} {es : Entries} {last : St}
    (r : Result src ps id es last) :
    (∃ t, trFull last = .ok t ∧ t.model.M.Typed t.model.S ∧ Retains src last t) ↔
      Terms src id last := by
  constructor
  · rintro ⟨t, full, _, i, n, c, v, first, step, allow, safe, _, _, _, names, _⟩
    obtain ⟨layout, range⟩ := r.full_layout full names
    exact ⟨t.model.S, i, n, c, v, layout, range, first, step, allow, safe⟩
  · rintro ⟨S, i, n, c, v, layout, range, first, step, allow, safe⟩
    obtain ⟨⟨m, ty, ok⟩, model, eq, target⟩ := r.model layout range first step allow safe
    change ty = S at eq
    subst ty
    refine ⟨_, r.with_names model layout range, ok, i, n, c, v, first, step, allow, safe, target, ?_⟩
    repeat constructor

/-- Every independently valid source has this reduction, without a
fixed request pattern, a syntax classifier or a successful translation
premise. Identifying the state with Front.run remains a separate step. -/
theorem retention {g : Graph} {m : String} {src : Source} (v : Valid g m src) :
    ∃ f mo sp xs ys ps id st, g.files = [f] ∧ Effects.models f.ast = [mo] ∧
      (f.ast.items.filterMap fun | .spec s => some s | _ => none) = [sp] ∧
      declarationRun g f mo = .ok ([], st) ∧ BodyStart src.layout f.ast.items id st ∧
      Plan f src mo sp xs ys ps ∧ Writes ps id st ∧
      ∀ checked, Stable st checked →
        let last := ps.lowered id checked
        Calls ps id checked ∧ Positions.BodyReads f checked last ∧ Result src ps id (xs ++ sp.entries ++ ys) last ∧
          ((∃ t, trFull last = .ok t ∧ t.model.M.Typed t.model.S ∧ Retains src last t) ↔
            Terms src id last) := by
  obtain ⟨f,mo,sp,xs,ys,ps,id,st,hf,hm,hs,decl,start,root,h,result⟩ := requests_of_valid v
  refine ⟨f,mo,sp,xs,ys,ps,id,st,hf,hm,hs,decl,start,h,
    (h.calls start (Earlier.refl 0 st).toStable).writes root,?_⟩
  intro checked keep
  obtain ⟨reads, r⟩ := result checked keep
  exact ⟨h.calls start keep, reads, r, r.retention_iff⟩

/-- For covered bodies the request reduction applies to the actual
front state. The remaining translation obligations are exactly Terms. -/
theorem front_retention {g : Graph} {m : String} {src : Source} {f : SourceFile}
    (v : Valid g m src) (hf : g.files = [f]) (cs : Covered)
    (order : f.ast.items.flatMap headers = cs.map Sigma.fst) :
    ∃ mo sp xs ys ps id st,
      let checked := afterCovered id st cs
      let last := ps.lowered id checked
      Checked g m f src mo sp xs ys ps id st checked last ∧
      ((∃ t, trFull last = .ok t ∧ accept g m = .ok t ∧ t.model.M.Typed t.model.S ∧
        Retains src last t) ↔ Terms src id last) := by
  obtain ⟨mo,sp,xs,ys,ps,id,st,r,_⟩ := front v hf cs order
  refine ⟨mo,sp,xs,ys,ps,id,st,r,?_⟩
  rw [← r.lower.result.retention_iff, r.acceptEq]
  constructor
  · rintro ⟨t,tr,_,typed,retained⟩
    exact ⟨t,tr,typed,retained⟩
  · rintro ⟨t,tr,typed,retained⟩
    exact ⟨t,tr,tr,typed,retained⟩

/-- The conclusion of Complete for the existing covered syntax, with
arbitrary admitted requests. The checker and translator run on g itself. -/
theorem complete {g : Graph} {m : String} {src : Source} {f : SourceFile}
    (v : Valid g m src) (hf : g.files = [f]) (cs : Covered)
    (order : f.ast.items.flatMap headers = cs.map Sigma.fst) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨_, _, _, _, _, _, _, r, bodies⟩ := terms v hf cs order
  obtain ⟨t, full, typed, retained⟩ := r.lower.result.retention_iff.mpr bodies
  exact ⟨_, t, r.front, full, r.acceptEq.trans full, typed, retained⟩

/-- Only a syntactic case per declaration is needed. The single file
and the ordered traversal are recovered from the source. -/
theorem complete_of_covered {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (covered : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Nonempty (CoveredBody h)) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨f, hf, _⟩ := wellFormed_file v.2.1
  have collect (hs : List Header) (all : ∀ h ∈ hs, Nonempty (CoveredBody h)) :
      ∃ cs : Covered, hs = cs.map Sigma.fst := by
    induction hs with
    | nil => exact ⟨[], rfl⟩
    | cons h hs ih =>
      obtain ⟨c⟩ := all h (.head _)
      obtain ⟨tail, eq⟩ := ih (fun k mem => all k (.tail _ mem))
      exact ⟨⟨h,c⟩ :: tail, congrArg (h :: ·) eq⟩
  obtain ⟨cs, order⟩ := collect _ (covered f (by rw [hf]; exact .head _))
  exact complete v hf cs order

/-- Consume the common traversal result. The steps are internal proof
obligations, discharged from source hypotheses by each application. -/
theorem complete_steps {g : Graph} {m : String} {src : Source} {f : SourceFile} {label}
    (v : Valid g m src) (hf : g.files = [f]) (fields : src.layout.fields = [(label,.int)])
    (steps : ∀ h ∈ f.ast.items.flatMap headers, Step src.layout h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, r, _, bodies⟩ := step_terms v hf fields steps
  obtain ⟨t, full, typed, retained⟩ := r.lower.result.retention_iff.mpr bodies
  exact ⟨_, t, r.front, full, r.acceptEq.trans full, typed, retained⟩

/-- The direct path uses only independent validity and source occurrences.
The older alternative handles actions and nonnumeric predicates. -/
theorem complete_inferred {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (cases : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers,
      Nonempty (CoveredBody h) ∨ h.2.kind = .fn ∧ Inference.residual h.2.body = []) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨f,hf,_⟩ := wellFormed_file v.2.1
  obtain ⟨_,fields,steps⟩ := Inference.source_steps v hf (cases f (by rw [hf]; exact .head _))
  exact complete_steps v hf fields steps

/-- A nonempty block can anchor either operand of equality,
including after local shadowing. -/
theorem complete_anchored {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithAnchored src.layout h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨_,_,hf,fields,steps⟩ := anchored_steps v forms
  exact complete_steps v hf fields steps

/-- Groups and nonempty scopes can alternate in arithmetic,
including initializers evaluated before a shadowing binding. -/
theorem complete_grouped {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithGrouped src.layout h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, r, _, bodies⟩ := grouped_terms v forms
  obtain ⟨t, full, typed, retained⟩ := r.lower.result.retention_iff.mpr bodies
  exact ⟨_, t, r.front, full, r.acceptEq.trans full, typed, retained⟩

/-- Groups around a context-sensitive operand retain every span,
including when equality infers the other operand first. -/
theorem complete_wrapped {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithWrapped src.layout h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, r, _, bodies⟩ := wrapped_terms v forms
  obtain ⟨t, full, typed, retained⟩ := r.lower.result.retention_iff.mpr bodies
  exact ⟨_, t, r.front, full, r.acceptEq.trans full, typed, retained⟩

/-- The statement and operand cases may alternate at any depth
within the existing independent bounds. -/
theorem complete_joint {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithJoint src.layout h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, r, _, bodies⟩ := joint_terms v forms
  obtain ⟨t, full, typed, retained⟩ := r.lower.result.retention_iff.mpr bodies
  exact ⟨_, t, r.front, full, r.acceptEq.trans full, typed, retained⟩

/-- The nested-block case now applies at either operand and
through flattened arithmetic, including within an initializer. -/
theorem complete_operands {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithOperands src.layout h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, r, _, bodies⟩ := operands_terms v forms
  obtain ⟨t, full, typed, retained⟩ := r.lower.result.retention_iff.mpr bodies
  exact ⟨_, t, r.front, full, r.acceptEq.trans full, typed, retained⟩

/-- Demand can cross nested statement lists in initializers.
The enclosing continuation sees only the returned binding. -/
theorem complete_stack {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithStack src.layout h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, r, _, bodies⟩ := stack_terms v forms
  obtain ⟨t, full, typed, retained⟩ := r.lower.result.retention_iff.mpr bodies
  exact ⟨_, t, r.front, full, r.acceptEq.trans full, typed, retained⟩

/-- Arithmetic uses in later initializers or nested under a
comparison can force earlier locals, including through aliases. -/
theorem complete_demand {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithDemand src.layout h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, r, _, bodies⟩ := demand_terms v forms
  obtain ⟨t, full, typed, retained⟩ := r.lower.result.retention_iff.mpr bodies
  exact ⟨_, t, r.front, full, r.acceptEq.trans full, typed, retained⟩

/-- Integer copies can be justified by a chain of later uses or
by excluding nonlocal fallback. Earlier shapes remain admissible. -/
theorem complete_copy {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithCopy src.layout h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, r, _, bodies⟩ := copy_terms v forms
  obtain ⟨t, full, typed, retained⟩ := r.lower.result.retention_iff.mpr bodies
  exact ⟨_, t, r.front, full, r.acceptEq.trans full, typed, retained⟩

/-- Start with no integer locals, even at a direct comparison. All
recording, resource and name-resolution obligations for the new case
follow from the source shapes and independent validity. -/
theorem complete_entry {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithEntry h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, r, _, bodies⟩ := entry_terms v forms
  obtain ⟨t, full, typed, retained⟩ := r.lower.result.retention_iff.mpr bodies
  exact ⟨_, t, r.front, full, r.acceptEq.trans full, typed, retained⟩

/-- Sequential lets in nested operands share a lexical frame. The
independent size limit pays for both outer and inner statement lists. -/
theorem complete_many {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithMany h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, r, _, bodies⟩ := many_terms v forms
  obtain ⟨t, full, typed, retained⟩ := r.lower.result.retention_iff.mpr bodies
  exact ⟨_, t, r.front, full, r.acceptEq.trans full, typed, retained⟩

/-- Nested integer blocks can shadow earlier names inside the operands
of later bindings or the terminal comparison. -/
theorem complete_inner {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithInner h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, r, _, bodies⟩ := inner_terms v forms
  obtain ⟨t, full, typed, retained⟩ := r.lower.result.retention_iff.mpr bodies
  exact ⟨_, t, r.front, full, r.acceptEq.trans full, typed, retained⟩

/-- After the first binding, sequential integer initializers and
the final comparison may mix state projections and local reads. -/
theorem complete_scope {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithScope h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, r, _, bodies⟩ := scope_terms v forms
  obtain ⟨t, full, typed, retained⟩ := r.lower.result.retention_iff.mpr bodies
  exact ⟨_, t, r.front, full, r.acceptEq.trans full, typed, retained⟩

/-- Either operand of a direct integer comparison can enter a nested
scope. Boolean connectives, including flattened conjunctions, compose. -/
theorem complete_direct {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithDirect h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, r, _, bodies⟩ := direct_terms v forms
  obtain ⟨t, full, typed, retained⟩ := r.lower.result.retention_iff.mpr bodies
  exact ⟨_, t, r.front, full, r.acceptEq.trans full, typed, retained⟩

/-- In the first initializer, addition and subtraction can combine
state reads and nonempty blocks, including flattened left chains. -/
theorem complete_math {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithMath h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, r, _, bodies⟩ := math_terms v forms
  obtain ⟨t, full, typed, retained⟩ := r.lower.result.retention_iff.mpr bodies
  exact ⟨_, t, r.front, full, r.acceptEq.trans full, typed, retained⟩

/-- A first initializer may enter further blocks before binding a
state projection or integer and returning to the outer comparison. -/
theorem complete_first {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithFirst h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, r, _, bodies⟩ := first_terms v forms
  obtain ⟨t, full, typed, retained⟩ := r.lower.result.retention_iff.mpr bodies
  exact ⟨_, t, r.front, full, r.acceptEq.trans full, typed, retained⟩

/-- Nested integer initializers return to the enclosing bindings before
the next statement or comparison. -/
theorem complete_nested {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithNested h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, r, _, bodies⟩ := nested_terms v forms
  obtain ⟨t, full, typed, retained⟩ := r.lower.result.retention_iff.mpr bodies
  exact ⟨_, t, r.front, full, r.acceptEq.trans full, typed, retained⟩

/-- Sequential unannotated integer lets, with local copies, arithmetic
dependencies and shadowing in the same scope. -/
theorem complete_seq {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithSeq h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, r, _, bodies⟩ := seq_terms v forms
  obtain ⟨t, full, typed, retained⟩ := r.lower.result.retention_iff.mpr bodies
  exact ⟨_, t, r.front, full, r.acceptEq.trans full, typed, retained⟩

/-- A single integer binder can be read repeatedly in arithmetic
on either side of a predicate comparison. -/
theorem complete_tails {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithTails h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, r, _, bodies⟩ := tail_terms v forms
  obtain ⟨t, full, typed, retained⟩ := r.lower.result.retention_iff.mpr bodies
  exact ⟨_, t, r.front, full, r.acceptEq.trans full, typed, retained⟩

/-- In addition to grouped formulas, a predicate can bind a grouped
integer operand and compare that local with a literal in either order. -/
theorem complete_lets {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithLets h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, r, _, bodies⟩ := let_terms v forms
  obtain ⟨t, full, typed, retained⟩ := r.lower.result.retention_iff.mpr bodies
  exact ⟨_, t, r.front, full, r.acceptEq.trans full, typed, retained⟩

/-- Integer comparisons can infer either side first and occur under
Boolean connectives. The extra hypothesis only describes body syntax. -/
theorem complete_groups {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithGroups h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  exact complete_lets v (fun f i k j => .inl (forms f i k j))

theorem complete_arithmetic {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithArithmetic h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  exact complete_groups v (fun f i k j => (forms f i k j).groups)

theorem complete_integers {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithIntegers h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  exact complete_arithmetic v (fun f i k j => (forms f i k j).arithmetic)

theorem complete_params {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithParams h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  exact complete_integers v (fun f i h j => (forms f i h j).integers)

/-- Nested receiver comparisons and closed Boolean leaves can share
a formula. The extra hypothesis only describes body syntax. -/
theorem complete_mixed {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithMixed h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  exact complete_params v (fun file i k j => (forms file i k j).params)

/-- The same conclusion for mixed declarations including conjunction
and Boolean equality. The body premise classifies source syntax alone. -/
theorem complete_formulas {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithFormulas h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  exact complete_mixed v (fun f hf h mem => .inl (forms f hf h mem))

theorem complete_branching {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Branching h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  exact complete_formulas v (fun f hf h mem => (forms f hf h mem).formulas)

/-- Allow receiver comparisons alongside every previously covered body.
The extra premise is purely syntactic and is still needed for this family. -/
theorem complete_extended {g : Graph} {m : String} {src : Source}
    (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Extended h) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t := by
  exact complete_branching v (fun f hf h mem => .inl (forms f hf h mem))

end Inventory

namespace Witness

theorem Tails.complete :
    ∃ src st t, Valid Tails.graph "tiny" src ∧ Front.run Tails.graph "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept Tails.graph "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := Tails.inputs
  obtain ⟨st,t,ok⟩ := Inventory.complete_tails v forms
  exact ⟨src,st,t,v,ok⟩

theorem Seq.complete :
    ∃ src st t, Valid Seq.graph "tiny" src ∧ Front.run Seq.graph "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept Seq.graph "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := Seq.inputs
  obtain ⟨st,t,ok⟩ := Inventory.complete_seq v forms
  exact ⟨src,st,t,v,ok⟩

theorem Trial.family {b} {src : Source} (v : Valid (Trial.graph b) "tiny" src)
    (seen : Inference.residual b = []) :
    ∃ st t, Front.run (Trial.graph b) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Trial.graph b) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧ Retains src st t := by
  apply Inventory.complete_inferred v
  intro f hf
  obtain rfl : f = Trial.file b := List.mem_singleton.mp hf
  exact Trial.inputs seen

theorem Trial.complete (site : Trial.Site) :
    let g := Trial.graph (Trial.body site)
    ∃ src st t, Valid g "tiny" src ∧ Front.run g "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept g "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧ Retains src st t := by
  obtain ⟨src,v⟩ := Trial.valid site
  obtain ⟨st,t,ok⟩ := Trial.family v (Trial.numeric site)
  exact ⟨src,st,t,v,ok⟩

theorem Trial.split :
    ∃ src st t, Valid splitGraph "demo" src ∧ Front.run splitGraph "demo" = .ok st ∧
      trFull st = .ok t ∧ accept splitGraph "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  have valid : ∃ src, Valid splitGraph "demo" src := by
    simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  obtain ⟨src,v⟩ := valid
  refine ⟨src,?_⟩
  have ok := Inventory.complete_inferred v (by
    intro f hf
    obtain rfl : f = splitFile := List.mem_singleton.mp hf
    exact Trial.split_inputs)
  obtain ⟨st,t,proof⟩ := ok
  exact ⟨st,t,v,proof⟩

theorem Pivots.family (u : Pivots.Args) {src : Source} (v : Valid (Pivots.graph u) "tiny" src) :
    ∃ st t, Front.run (Pivots.graph u) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Pivots.graph u) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧ Retains src st t := by
  exact Inventory.complete_anchored v (Pivots.forms u src.layout)

theorem Pivots.complete :
    ∃ src st t, Valid (Pivots.graph Pivots.sample) "tiny" src ∧
      Front.run (Pivots.graph Pivots.sample) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Pivots.graph Pivots.sample) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨src,v⟩ := Pivots.valid
  obtain ⟨st,t,ok⟩ := Pivots.family Pivots.sample v
  exact ⟨src,st,t,v,ok⟩

theorem Shadows.family (u : Shadows.Args) {src : Source} (v : Valid (Shadows.graph u) "tiny" src) :
    ∃ st t, Front.run (Shadows.graph u) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Shadows.graph u) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧ Retains src st t := by
  exact Inventory.complete_grouped v (Shadows.forms u src.layout)

theorem Shadows.complete :
    ∃ src st t, Valid (Shadows.graph Shadows.sample) "tiny" src ∧
      Front.run (Shadows.graph Shadows.sample) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Shadows.graph Shadows.sample) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨src,v⟩ := Shadows.valid
  obtain ⟨st,t,ok⟩ := Shadows.family Shadows.sample v
  exact ⟨src,st,t,v,ok⟩

theorem Parens.family (u : Parens.Args) {src : Source} (v : Valid (Parens.graph u) "tiny" src) :
    ∃ st t, Front.run (Parens.graph u) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Parens.graph u) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧ Retains src st t := by
  exact Inventory.complete_wrapped v (Parens.forms u src.layout)

theorem Parens.complete :
    ∃ src st t, Valid (Parens.graph Parens.sample) "tiny" src ∧
      Front.run (Parens.graph Parens.sample) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Parens.graph Parens.sample) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨src,v⟩ := Parens.valid
  obtain ⟨st,t,ok⟩ := Parens.family Parens.sample v
  exact ⟨src,st,t,v,ok⟩

theorem Weave.family (u : Weave.Args) {src : Source} (v : Valid (Weave.graph u) "tiny" src) :
    ∃ st t, Front.run (Weave.graph u) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Weave.graph u) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧ Retains src st t := by
  exact Inventory.complete_joint v (Weave.forms u src.layout)

theorem Weave.complete :
    ∃ src st t, Valid (Weave.graph Weave.sample) "tiny" src ∧
      Front.run (Weave.graph Weave.sample) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Weave.graph Weave.sample) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨src,v⟩ := Weave.valid
  obtain ⟨st,t,ok⟩ := Weave.family Weave.sample v
  exact ⟨src,st,t,v,ok⟩

theorem Folds.family (u : Folds.Args) {src : Source} (v : Valid (Folds.graph u) "tiny" src) :
    ∃ st t, Front.run (Folds.graph u) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Folds.graph u) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧ Retains src st t := by
  exact Inventory.complete_operands v (Folds.forms u src.layout)

theorem Folds.complete :
    ∃ src st t, Valid (Folds.graph Folds.sample) "tiny" src ∧
      Front.run (Folds.graph Folds.sample) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Folds.graph Folds.sample) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨src,v⟩ := Folds.valid
  obtain ⟨st,t,ok⟩ := Folds.family Folds.sample v
  exact ⟨src,st,t,v,ok⟩

theorem Frames.family (u : Frames.Args) {src : Source} (v : Valid (Frames.graph u) "tiny" src) :
    ∃ st t, Front.run (Frames.graph u) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Frames.graph u) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧ Retains src st t := by
  exact Inventory.complete_stack v (Frames.forms u src.layout)

theorem Frames.complete :
    ∃ src st t, Valid (Frames.graph Frames.sample) "tiny" src ∧
      Front.run (Frames.graph Frames.sample) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Frames.graph Frames.sample) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨src,v⟩ := Frames.valid
  obtain ⟨st,t,ok⟩ := Frames.family Frames.sample v
  exact ⟨src,st,t,v,ok⟩

theorem Sums.family (u : Copies.Args) {src : Source} (v : Valid (Sums.graph u) "tiny" src) :
    ∃ st t, Front.run (Sums.graph u) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Sums.graph u) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧ Retains src st t := by
  exact Inventory.complete_demand v (Sums.forms u src.layout)

theorem Sums.complete :
    ∃ src st t, Valid (Sums.graph Copies.sample) "tiny" src ∧
      Front.run (Sums.graph Copies.sample) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Sums.graph Copies.sample) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨src,v⟩ := Sums.valid
  obtain ⟨st,t,ok⟩ := Sums.family Copies.sample v
  exact ⟨src,st,t,v,ok⟩

theorem Copies.family (u : Copies.Args) {src : Source} (v : Valid (Copies.graph u) "tiny" src) :
    ∃ st t, Front.run (Copies.graph u) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Copies.graph u) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧ Retains src st t := by
  exact Inventory.complete_copy v (Copies.forms u src.layout)

theorem Copies.complete :
    ∃ src st t, Valid (Copies.graph Copies.sample) "tiny" src ∧
      Front.run (Copies.graph Copies.sample) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Copies.graph Copies.sample) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨src,v⟩ := Copies.valid
  obtain ⟨st,t,ok⟩ := Copies.family Copies.sample v
  exact ⟨src,st,t,v,ok⟩

theorem Entry.family (u : Entry.Args) {src : Source} (v : Valid (Entry.graph u) "tiny" src) :
    ∃ st t, Front.run (Entry.graph u) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Entry.graph u) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧ Retains src st t := by
  exact Inventory.complete_entry v (Entry.forms u)

theorem Entry.complete :
    ∃ src st t, Valid (Entry.graph Entry.sample) "tiny" src ∧
      Front.run (Entry.graph Entry.sample) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Entry.graph Entry.sample) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨src,v⟩ := Entry.valid
  obtain ⟨st,t,ok⟩ := Entry.family Entry.sample v
  exact ⟨src,st,t,v,ok⟩

theorem Series.family (u : Series.Args) {src : Source} (v : Valid (Series.graph u) "tiny" src) :
    ∃ st t, Front.run (Series.graph u) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Series.graph u) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧ Retains src st t := by
  exact Inventory.complete_many v (Series.forms u)

theorem Series.complete :
    ∃ src st t, Valid (Series.graph Series.sample) "tiny" src ∧
      Front.run (Series.graph Series.sample) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Series.graph Series.sample) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨src,v⟩ := Series.valid
  obtain ⟨st,t,ok⟩ := Series.family Series.sample v
  exact ⟨src,st,t,v,ok⟩

/-- The syntax proof works for every list of inner binders. The
independent source judgment alone enforces shadowing and the bounds. -/
theorem Shadow.family (u : Shadow.Args) {src : Source} (v : Valid (Shadow.graph u) "tiny" src) :
    ∃ st t, Front.run (Shadow.graph u) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Shadow.graph u) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧ Retains src st t := by
  exact Inventory.complete_inner v (Shadow.forms u)

theorem Shadow.complete :
    ∃ src st t, Valid (Shadow.graph Shadow.sample) "tiny" src ∧
      Front.run (Shadow.graph Shadow.sample) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Shadow.graph Shadow.sample) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨src,v⟩ := Shadow.valid
  obtain ⟨st,t,ok⟩ := Shadow.family Shadow.sample v
  exact ⟨src,st,t,v,ok⟩

/-- The list of bindings, their names and their uses are parameters.
Validity alone supplies the length bound and every successful lookup. -/
theorem Links.family (u : Links.Args) {src : Source} (v : Valid (Links.graph u) "tiny" src) :
    ∃ st t, Front.run (Links.graph u) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Links.graph u) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧ Retains src st t := by
  exact Inventory.complete_scope v (Links.forms u)

theorem Links.complete :
    ∃ src st t, Valid (Links.graph Links.sample) "tiny" src ∧
      Front.run (Links.graph Links.sample) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Links.graph Links.sample) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨src,v⟩ := Links.valid
  obtain ⟨st,t,ok⟩ := Links.family Links.sample v
  exact ⟨src,st,t,v,ok⟩

/-- On the two direct comparisons, independent validity alone suffices
for arbitrary binder names, constants and Boolean leaves at these spans. -/
theorem Sides.family (u : Sides.Args) {src : Source} (v : Valid (Sides.graph u) "tiny" src) :
    ∃ st t, Front.run (Sides.graph u) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Sides.graph u) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧ Retains src st t := by
  exact Inventory.complete_direct v (Sides.forms u)

theorem Sides.complete :
    ∃ src st t, Valid (Sides.graph Sides.sample) "tiny" src ∧
      Front.run (Sides.graph Sides.sample) "tiny" = .ok st ∧ trFull st = .ok t ∧
      accept (Sides.graph Sides.sample) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨src,v⟩ := Sides.valid
  obtain ⟨st,t,ok⟩ := Sides.family Sides.sample v
  exact ⟨src,st,t,v,ok⟩

theorem Chains.complete :
    ∃ src st t, Valid Chains.graph "tiny" src ∧ Front.run Chains.graph "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept Chains.graph "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := Chains.inputs
  obtain ⟨st,t,ok⟩ := Inventory.complete_math v forms
  exact ⟨src,st,t,v,ok⟩

theorem Initial.complete :
    ∃ src st t, Valid Initial.graph "tiny" src ∧ Front.run Initial.graph "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept Initial.graph "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := Initial.inputs
  obtain ⟨st,t,ok⟩ := Inventory.complete_first v forms
  exact ⟨src,st,t,v,ok⟩

theorem Scopes.complete :
    ∃ src st t, Valid Scopes.graph "tiny" src ∧ Front.run Scopes.graph "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept Scopes.graph "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := Scopes.inputs
  obtain ⟨st,t,ok⟩ := Inventory.complete_nested v forms
  exact ⟨src,st,t,v,ok⟩

theorem Lets.complete :
    ∃ src st t, Valid Lets.graph "tiny" src ∧ Front.run Lets.graph "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept Lets.graph "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := Lets.inputs
  obtain ⟨st,t,ok⟩ := Inventory.complete_lets v forms
  exact ⟨src,st,t,v,ok⟩

theorem Groups.complete :
    ∃ src st t, Valid Groups.graph "tiny" src ∧ Front.run Groups.graph "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept Groups.graph "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := Groups.inputs
  obtain ⟨st,t,ok⟩ := Inventory.complete_groups v forms
  exact ⟨src,st,t,v,ok⟩

theorem Arithmetic.complete :
    ∃ src st t, Valid Arithmetic.graph "tiny" src ∧ Front.run Arithmetic.graph "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept Arithmetic.graph "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := Arithmetic.inputs
  obtain ⟨st,t,ok⟩ := Inventory.complete_arithmetic v forms
  exact ⟨src,st,t,v,ok⟩

theorem Numbers.complete :
    ∃ src st t, Valid Numbers.graph "tiny" src ∧ Front.run Numbers.graph "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept Numbers.graph "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := Numbers.inputs
  obtain ⟨st,t,ok⟩ := Inventory.complete_integers v forms
  exact ⟨src,st,t,v,ok⟩

theorem Arguments.complete :
    ∃ src st t, Valid Arguments.graph "tiny" src ∧ Front.run Arguments.graph "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept Arguments.graph "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := Arguments.inputs
  obtain ⟨st,t,ok⟩ := Inventory.complete_params v forms
  exact ⟨src,st,t,v,ok⟩

theorem Blend.complete :
    ∃ src st t, Valid Blend.graph "tiny" src ∧ Front.run Blend.graph "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept Blend.graph "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := Blend.inputs
  obtain ⟨st,t,ok⟩ := Inventory.complete_mixed v forms
  exact ⟨src,st,t,v,ok⟩

theorem Chain.complete :
    ∃ src st t, Valid Chain.graph "tiny" src ∧ Front.run Chain.graph "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept Chain.graph "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := Chain.inputs
  obtain ⟨st,t,ok⟩ := Inventory.complete_formulas v forms
  exact ⟨src,st,t,v,ok⟩

theorem Tree.complete :
    ∃ src st t, Valid Tree.graph "tiny" src ∧ Front.run Tree.graph "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept Tree.graph "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := Tree.inputs
  obtain ⟨st,t,ok⟩ := Inventory.complete_branching v forms
  exact ⟨src,st,t,v,ok⟩

theorem Receiver.complete :
    ∃ src st t, Valid Receiver.graph "tiny" src ∧ Front.run Receiver.graph "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept Receiver.graph "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := Receiver.inputs
  obtain ⟨st,t,ok⟩ := Inventory.complete_extended v forms
  exact ⟨src,st,t,v,ok⟩

theorem Shared.complete :
    ∃ src st t, Valid Shared.graph "tiny" src ∧ Front.run Shared.graph "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept Shared.graph "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨src,v,_⟩ := Shared.inputs
  obtain ⟨st,t,ok⟩ := Inventory.complete v (f := Shared.file) rfl Shared.bodies rfl
  exact ⟨src,st,t,v,ok⟩

theorem Mono.complete :
    ∃ src st t, Valid Mono.graph "tiny" src ∧ Front.run Mono.graph "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept Mono.graph "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t := by
  obtain ⟨⟨src,v⟩,order,_⟩ := Mono.inputs
  obtain ⟨st,t,ok⟩ := Inventory.complete v (f := Mono.file) rfl Mono.bodies order
  exact ⟨src,st,t,v,ok⟩

end Witness
end Pipeline.Surface.Tr.Fragment

namespace Pipeline.Surface.Tr.Fragment

/-- Source-side coverage selects the sites that must also expose their
final constructor lookups. No checker or translator run is supplied. -/
theorem Variant.complete {g : _root_.Surface.Graph} {m : String} {src : Source} {f : _root_.Surface.SourceFile} {label}
    {sites : Header → Variant.Site}
    (v : Valid g m src) (hf : g.files = [f]) (fields : src.layout.fields = [(label,.int)])
    (source : ∀ h ∈ f.ast.items.flatMap headers, Variant.SourceCase src.layout h (sites h)) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧
      ∀ h ∈ f.ast.items.flatMap headers, Variant.Result h st (sites h) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,r,_,bodies,_,reads⟩ := Variant.terms v hf fields source
  obtain ⟨t,full,typed,retained⟩ := r.lower.result.retention_iff.mpr bodies
  exact ⟨_,t,r.front,full,r.acceptEq.trans full,typed,retained,reads⟩

namespace Witness.Tags
open Variant

def sites (rev : Bool) (h : Header) : Variant.Site :=
  if h.2.name.text = "plain" then some ("E",lhs rev,rhs rev) else none

theorem inputs (rev : Bool) {src : Source} (v : Valid (graph rev) "tiny" src) :
    src.layout.fields = [("count",.int)] ∧
      ∀ h ∈ (file rev).ast.items.flatMap headers, SourceCase src.layout h (sites rev h) := by
  have input : (bounded (graph rev) "tiny").map (fun s =>
      (s.layout.fields,anchor s.layout (header rev) [] 15 (lhs rev) (rhs rev))) =
      some ([("count",.int)],some (.tag "E")) := by cases rev <;> decide +kernel
  rw [bounded_iff.mpr v,Option.map_some,Option.some.injEq,Prod.mk.injEq] at input
  have list : (file rev).ast.items.flatMap headers =
      [(none,Mono.reset),(none,Mono.advance),
        (some (Trial.impl (body rev)).ty,Sums.allow Copies.sample),header rev] := by cases rev <;> rfl
  rw [list]
  simp only [List.forall_mem_cons,List.not_mem_nil]
  exact ⟨input.1,.inl ⟨.binding Mono.binding rfl (sp := ⟨141,172⟩) rfl⟩,
    .inl ⟨.copy Mono.copy Mono.param rfl (sp := ⟨211,254⟩) rfl⟩,
    .inr ⟨rfl,rfl⟩,⟨if rev then ⟨399,453⟩ else ⟨400,424⟩,⟨386,497⟩,rfl,rfl,input.2,
      (direction rev).2⟩,fun _ bad => bad.elim⟩

theorem complete (rev : Bool) :
    ∃ src st t eid, Valid (graph rev) "tiny" src ∧ Front.run (graph rev) "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept (graph rev) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ Recorded (header rev) st "E" eid (lhs rev) ∧
      Recorded (header rev) st "E" eid (rhs rev) := by
  obtain ⟨src,v⟩ := valid rev
  obtain ⟨fields,forms⟩ := inputs rev v
  obtain ⟨st,t,front,full,accepted,typed,retained,reads⟩ :=
    Variant.complete (f := file rev) (sites := sites rev) v rfl fields forms
  have mem : header rev ∈ (file rev).ast.items.flatMap headers := by
    cases rev <;> exact .tail _ (.tail _ (.tail _ (.head _)))
  have result : ∃ eid, Recorded (header rev) st "E" eid (lhs rev) ∧
      Recorded (header rev) st "E" eid (rhs rev) := reads _ mem
  obtain ⟨eid,both⟩ := result
  exact ⟨src,st,t,eid,v,front,full,accepted,typed,retained,both⟩

/-! Exercise the synthetic constraint before a second variant predicate.
The later body uses the other traversal order and shadows None. -/
namespace Early
open _root_.Surface
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)

def l := (useAt "B" 307).name
def r := (useAt "None" 312).name
def guardFn := { Sums.allow Copies.sample with
  body := .mk [] (.mk (.binary .eq l r) ⟨307,316⟩) ⟨295,349⟩ }
def first : Header := (some (Trial.impl (body true)).ty,guardFn)
def sourceFile : SourceFile :=
  let f := file true
  let impl := { Trial.impl (body true) with items := [guardFn,Trial.safe (body true)] }
  {f with ast := ⟨f.ast.items.take 4 ++ [.impl impl] ++ f.ast.items.drop 5⟩}
def both := {graph true with files := [sourceFile]}
def marks (h : Header) : Variant.Site :=
  if h.2.name.text = guardFn.name.text then some ("E",l,r) else sites true h

theorem complete :
    ∃ src st t, Valid both "tiny" src ∧ Front.run both "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept both "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ Result first st (some ("E",l,r)) ∧
      Result (header true) st (some ("E",lhs true,rhs true)) := by
  have run : (bounded both "tiny").map (fun src =>
      (src.layout.fields,anchor src.layout first [] 15 l r,
        anchor src.layout (header true) [] 15 (lhs true) (rhs true))) =
        some ([("count",.int)],some (.tag "E"),some (.tag "E")) := by decide +kernel
  obtain ⟨src,v,eq⟩ := Option.map_eq_some_iff.mp run
  simp only [Prod.mk.injEq] at eq
  have source : ∀ h ∈ sourceFile.ast.items.flatMap headers, SourceCase src.layout h (marks h) := by
    change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),first,header true] : List Header), _
    simp only [List.forall_mem_cons,List.not_mem_nil]
    exact ⟨.inl ⟨.binding Mono.binding rfl (sp := ⟨141,172⟩) rfl⟩,
      .inl ⟨.copy Mono.copy Mono.param rfl (sp := ⟨211,254⟩) rfl⟩,
      ⟨⟨307,316⟩,⟨295,349⟩,rfl,rfl,eq.2.1,rfl⟩,
      ⟨⟨399,453⟩,⟨386,497⟩,rfl,rfl,eq.2.2,rfl⟩,fun _ bad => bad.elim⟩
  have valid := bounded_iff.mp v
  obtain ⟨st,t,front,full,accepted,typed,retained,reads⟩ :=
    Variant.complete (f := sourceFile) (sites := marks) valid rfl eq.1 source
  exact ⟨src,st,t,valid,front,full,accepted,typed,retained,
    reads first (.tail _ (.tail _ (.head _))),reads (header true) (.tail _ (.tail _ (.tail _ (.head _))))⟩

end Early

end Witness.Tags
end Pipeline.Surface.Tr.Fragment

namespace Pipeline.Surface.Tr.Fragment

/-- Recursive variant equality predicates with integer lets. The reads
refer to the terminal paths under their actual final callable keys. -/
theorem Variant.Deep.complete {g : _root_.Surface.Graph} {m : String} {src : Source}
    {f : _root_.Surface.SourceFile} {sites : Header → Variant.Site}
    (v : Valid g m src) (hf : g.files = [f])
    (source : ∀ h ∈ f.ast.items.flatMap headers, Variant.Deep.SourceCase src.layout h (sites h)) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧
      ∀ h ∈ f.ast.items.flatMap headers, Variant.Result h st (Variant.Deep.focus (sites h)) := by
  obtain ⟨_,fields,visits⟩ := Variant.Deep.visits v hf source
  obtain ⟨_,_,_,_,_,_,_,_,_,r,_,bodies,_,reads⟩ :=
    Variant.terms_of_visits (sites := fun h => Variant.Deep.focus (sites h)) v hf fields visits
  obtain ⟨t,full,typed,retained⟩ := r.lower.result.retention_iff.mpr bodies
  exact ⟨_,t,r.front,full,r.acceptEq.trans full,typed,retained,reads⟩

namespace Witness.Tags.Nested
open Variant

theorem inputs (rev : Bool) {src : Source} (v : Valid (graph rev) "tiny" src) :
    ∀ h ∈ (file rev).ast.items.flatMap headers, Deep.SourceCase src.layout h (sites rev h) := by
  have input : (bounded (graph rev) "tiny").map (fun s =>
      anchor s.layout (header rev) ["x"] 15 (left rev) (right rev)) =
      some (some (.tag "E")) := by cases rev <;> decide +kernel
  rw [bounded_iff.mpr v,Option.map_some,Option.some.injEq] at input
  have list : (file rev).ast.items.flatMap headers =
      [(none,Mono.reset),(none,Mono.advance),
        (some (Trial.impl (body rev)).ty,Sums.allow Copies.sample),header rev] := by cases rev <;> rfl
  rw [list]
  simp only [List.forall_mem_cons,List.not_mem_nil]
  refine ⟨.inl ⟨.binding Mono.binding rfl (sp := ⟨141,172⟩) rfl⟩,
    .inl ⟨.copy Mono.copy Mono.param rfl (sp := ⟨211,254⟩) rfl⟩,
    .inr ⟨rfl,rfl⟩,⟨[first.stmt],⟨400,481⟩,⟨386,497⟩,rfl,rfl,?_⟩,fun _ bad => bad.elim⟩
  change Deep.ends src.layout (header rev) "E" (left rev) (right rev) ["x"] (test rev) = []
  simp only [Deep.ends,input,↓reduceIte]
  cases rev <;> rfl

theorem complete (rev : Bool) :
    ∃ src st t eid, Valid (graph rev) "tiny" src ∧ Front.run (graph rev) "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept (graph rev) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ Recorded (header rev) st "E" eid (Deep.leafAt 15 (left rev)) ∧
      Recorded (header rev) st "E" eid (Deep.leafAt 15 (right rev)) := by
  obtain ⟨src,v⟩ := valid rev
  obtain ⟨st,t,front,full,accepted,typed,retained,reads⟩ :=
    Deep.complete (f := file rev) (sites := sites rev) v rfl (inputs rev v)
  have mem : header rev ∈ (file rev).ast.items.flatMap headers := by
    cases rev <;> exact .tail _ (.tail _ (.tail _ (.head _)))
  have result : ∃ eid, Recorded (header rev) st "E" eid (Deep.leafAt 15 (left rev)) ∧
      Recorded (header rev) st "E" eid (Deep.leafAt 15 (right rev)) := reads _ mem
  obtain ⟨eid,both⟩ := result
  exact ⟨src,st,t,eid,v,front,full,accepted,typed,retained,both⟩

end Witness.Tags.Nested
end Pipeline.Surface.Tr.Fragment

namespace Pipeline.Surface.Tr.Fragment

/-- Numeric and variant comparisons share a syntax premise. The proof
derives the selected sites, including the owner of each terminal pair. -/
theorem Classify.complete {g : _root_.Surface.Graph} {m : String} {src : Source}
    (v : Valid g m src) (cases : Classify.Coverage g) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧
      ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers,
        Variant.Result h st (Variant.Deep.focus (Classify.site src.layout h)) := by
  obtain ⟨f,hf,forms⟩ := (Classify.cases_iff v).mp cases
  obtain ⟨st,t,front,full,accepted,typed,retained,reads⟩ :=
    Variant.Deep.complete (sites := Classify.site src.layout) v hf forms
  refine ⟨st,t,front,full,accepted,typed,retained,?_⟩
  rw [hf]
  exact List.forall_mem_singleton.mpr reads

namespace Witness.Lexical
open Variant

/-- The synthetic constraint is checked before the ordinary invariant.
Both conclusions refer to the same final state after model lowering. -/
theorem complete (u : Sample) :
    ∃ src st t, Valid (graph u) "tiny" src ∧ Front.run (graph u) "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept (graph u) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ Result (first u) st (Deep.focus (expected u)) ∧
      Result later st (Deep.focus (some ("E",Tags.Nested.left true,Tags.Nested.right true))) := by
  obtain ⟨src,v⟩ := valid u
  obtain ⟨st,t,front,full,accepted,typed,retained,reads⟩ := Classify.complete v (coverage u)
  have both := reads (file u) (.head _)
  have early := both (first u) (.tail _ (.tail _ (.head _)))
  have last := both later (.tail _ (.tail _ (.tail _ (.head _))))
  obtain ⟨a,b⟩ := selected u v
  rw [a] at early
  rw [b] at last
  exact ⟨src,st,t,v,front,full,accepted,typed,retained,early,last⟩

end Witness.Lexical
end Pipeline.Surface.Tr.Fragment

namespace Pipeline.Surface.Tr.Fragment

/-- Keep all prior focused reads. For variant copies, the initializer
and both local resolutions share one definition ID at the final state. -/
theorem TagLet.complete {g : _root_.Surface.Graph} {m : String} {src : Source}
    (v : Valid g m src) (cases : TagLet.Coverage g) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧
      ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, TagLet.Post src.layout h st := by
  obtain ⟨f,_,hf,fields,visits⟩ := TagLet.visits v cases
  obtain ⟨_,_,_,_,_,_,_,_,_,r,_,bodies,_,reads⟩ :=
    Variant.terms_with (post := TagLet.Post src.layout) v hf fields visits
  obtain ⟨t,full,typed,retained⟩ := r.lower.result.retention_iff.mpr bodies
  refine ⟨_,t,r.front,full,r.acceptEq.trans full,typed,retained,?_⟩
  rw [hf]
  exact List.forall_mem_singleton.mpr reads

namespace Witness.TagCopies
open Variant

theorem complete (u : Sample) :
    ∃ src st t, Valid (graph u) "tiny" src ∧ Front.run (graph u) "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept (graph u) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ TagLet.Final (first u) (sample u) st ∧
      Result Lexical.later st (Deep.focus (some ("E",Tags.Nested.left true,Tags.Nested.right true))) ∧
      ∀ owner eid, ¬ Recorded (first u) st owner eid (sample u).left.name ∧
        ¬ Recorded (first u) st owner eid (sample u).right.name := by
  obtain ⟨src,v⟩ := valid u
  obtain ⟨st,t,front,full,accepted,typed,retained,reads⟩ := TagLet.complete v (gain u).1
  have both := reads (file u) (.head _)
  have early := (both (first u) (.tail _ (.tail _ (.head _)))).2 _ (shape u)
  have last := (both Lexical.later (.tail _ (.tail _ (.tail _ (.head _))))).1
  rw [later u v] at last
  refine ⟨src,st,t,v,front,full,accepted,typed,retained,early,last,?_⟩
  obtain ⟨_,_,_,_,l,r⟩ := early
  exact fun owner eid => ⟨l.excludes owner eid,r.excludes owner eid⟩

end Witness.TagCopies
end Pipeline.Surface.Tr.Fragment

namespace Pipeline.Surface.Tr.Fragment

/-- Actual translation, model typing and request retention together
with the final recorded resolutions for the typed prefixes. -/
theorem TypedChain.complete {g : _root_.Surface.Graph} {m : String} {src : Source}
    (v : Valid g m src) (cases : TypedChain.Coverage g) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧
      ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, TypedChain.Post src.layout h st := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,_,bodies,_,reads⟩ := TypedChain.terms v cases
  obtain ⟨t,full,typed,retained⟩ := r.lower.result.retention_iff.mpr bodies
  refine ⟨_,t,r.front,full,r.acceptEq.trans full,typed,retained,?_⟩
  rw [r.prepared.file]
  exact List.forall_mem_singleton.mpr reads

namespace Witness.TypedCopies
open Variant TypedChain

theorem complete (rev : Bool) :
    ∃ src st t ps, Valid (graph rev) "tiny" src ∧ Front.run (graph rev) "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept (graph rev) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ Plan src.layout (head rev) ps ∧ Final (head rev) ps st ∧
      ∃ id, Recorded Lexical.later st "E" id (Deep.leafAt 15 (Tags.Nested.left true)) ∧
        Recorded Lexical.later st "E" id (Deep.leafAt 15 (Tags.Nested.right true)) := by
  obtain ⟨src,st,ps,v,front,plan,final,later⟩ := checked rev
  obtain ⟨_,t,run,full,accepted,typed,retained,_⟩ := TypedChain.complete v (coverage rev)
  obtain rfl := Except.ok.inj (front.symm.trans run)
  exact ⟨src,_,t,ps,v,run,full,accepted,typed,retained,plan,final,later⟩

end Witness.TypedCopies

/-- Actual translation, model typing and request retention together
with the final recorded resolutions for nested operand scopes. -/
theorem TypedChain.Scoped.complete {g : _root_.Surface.Graph} {m : String} {src : Source}
    (v : Valid g m src) (cases : TypedChain.Scoped.Coverage g) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧
      ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, TypedChain.Scoped.Post src.layout h st := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,_,bodies,_,reads⟩ := TypedChain.Scoped.terms v cases
  obtain ⟨t,full,typed,retained⟩ := r.lower.result.retention_iff.mpr bodies
  refine ⟨_,t,r.front,full,r.acceptEq.trans full,typed,retained,?_⟩
  rw [r.prepared.file]
  exact List.forall_mem_singleton.mpr reads

namespace Witness.NestedCopies
open TypedChain

theorem complete (rev : Bool) :
    ∃ src st t ps, Valid (graph rev) "tiny" src ∧ Front.run (graph rev) "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept (graph rev) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ Scoped.Plan src.layout (head rev) ps ∧ Final (head rev) ps st := by
  obtain ⟨src,v⟩ := valid rev
  obtain ⟨st,t,run,full,accepted,typed,retained,post⟩ := Scoped.complete v (coverage rev)
  obtain ⟨ps,plan,final⟩ :=
    (post _ (.head _) (head rev) (.tail _ (.tail _ (.head _)))).1 (shape rev)
  exact ⟨src,st,t,ps,v,run,full,accepted,typed,retained,plan,final⟩

end Witness.NestedCopies

/-- Actual translation, model typing and request retention together
with the final recorded resolutions for block initializers. -/
theorem TypedChain.Branch.complete {g : _root_.Surface.Graph} {m : String} {src : Source}
    (v : Valid g m src) (cases : TypedChain.Branch.Coverage g) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧
      ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, TypedChain.Branch.Post src.layout h st := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,_,bodies,_,reads⟩ := TypedChain.Branch.terms v cases
  obtain ⟨t,full,typed,retained⟩ := r.lower.result.retention_iff.mpr bodies
  refine ⟨_,t,r.front,full,r.acceptEq.trans full,typed,retained,?_⟩
  rw [r.prepared.file]
  exact List.forall_mem_singleton.mpr reads

namespace Witness.Initializers
open TypedChain

theorem complete (site : Site) :
    ∃ src st t ps ws, Valid (graph site) "tiny" src ∧ Front.run (graph site) "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept (graph site) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ Branch.Plan src.layout (head site) ps ws ∧
      Final (head site) ps st ∧ Final (head site) ws st := by
  obtain ⟨src,v⟩ := valid site
  obtain ⟨st,t,run,full,accepted,typed,retained,post⟩ := Branch.complete v (coverage site)
  obtain ⟨ps,ws,plan,final⟩ :=
    (post _ (.head _) (head site) (.tail _ (.tail _ (.head _)))).2 (outside site)
  exact ⟨src,st,t,ps,ws,v,run,full,accepted,typed,retained,plan,final⟩

end Witness.Initializers

/-- Variant equality with interleaved integer literals and copies.
All lexical and recording obligations follow from the source hypotheses. -/
theorem TypedChain.Branch.mixed_complete {g : _root_.Surface.Graph} {m : String} {src : Source}
    (v : Valid g m src) (cases : TypedChain.Branch.MixedCoverage g) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧
      ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, TypedChain.Branch.MixedPost src.layout h st := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,_,bodies,_,reads⟩ := TypedChain.Branch.mixed_terms v cases
  obtain ⟨t,full,typed,retained⟩ := r.lower.result.retention_iff.mpr bodies
  refine ⟨_,t,r.front,full,r.acceptEq.trans full,typed,retained,?_⟩
  rw [r.prepared.file]
  exact List.forall_mem_singleton.mpr reads

namespace Witness.Interleave
open TypedChain

theorem complete (rev : Bool) :
    ∃ src st t ps ws, Valid (graph rev) "tiny" src ∧ Front.run (graph rev) "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept (graph rev) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ Branch.Schedule src.layout (head rev) ps ws ∧
      Final (head rev) ps st ∧ Final (head rev) ws st := by
  obtain ⟨src,v⟩ := valid rev
  obtain ⟨st,t,run,full,accepted,typed,retained,post⟩ := Branch.mixed_complete v (coverage rev)
  obtain ⟨ps,ws,plan,final⟩ :=
    (post _ (.head _) (head rev) (.tail _ (.tail _ (.head _)))).2 (outside rev)
  exact ⟨src,st,t,ps,ws,v,run,full,accepted,typed,retained,plan,final⟩

theorem restored :
    ∃ src st t, Valid (graph true) "tiny" src ∧ Front.run (graph true) "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept (graph true) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ Branch.Schedule src.layout (head true) sourceOrder checkOrder ∧
      Final (head true) sourceOrder st ∧ Final (head true) checkOrder st := by
  obtain ⟨src,st,t,ps,ws,v,r,f,a,ty,keep,plan,x,y⟩ := complete true
  obtain ⟨rfl,rfl⟩ := order plan
  exact ⟨src,st,t,v,r,f,a,ty,keep,plan,x,y⟩

end Witness.Interleave

/-- Integer-valued blocks in both mixed prefixes. Source shape specifies
the available arithmetic-free expressions, never a successful run. -/
theorem TypedChain.Branch.blocks_complete {g : _root_.Surface.Graph} {m : String} {src : Source}
    (v : Valid g m src) (cases : TypedChain.Branch.BlockCoverage g) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧
      ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, TypedChain.Branch.MixedPost src.layout h st := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,_,bodies,_,reads⟩ := TypedChain.Branch.block_terms v cases
  obtain ⟨t,full,typed,retained⟩ := r.lower.result.retention_iff.mpr bodies
  refine ⟨_,t,r.front,full,r.acceptEq.trans full,typed,retained,?_⟩
  rw [r.prepared.file]
  exact List.forall_mem_singleton.mpr reads

namespace Witness.IntScope
open TypedChain

theorem complete (rev : Bool) :
    ∃ src st t, Valid (graph rev) "tiny" src ∧ Front.run (graph rev) "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept (graph rev) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ Branch.Schedule src.layout (head rev) (sourceOrder rev) (checkOrder rev) ∧
      Final (head rev) (sourceOrder rev) st ∧ Final (head rev) (checkOrder rev) st := by
  obtain ⟨src,v⟩ := valid rev
  obtain ⟨st,t,run,full,accepted,typed,retained,post⟩ := Branch.blocks_complete v (coverage rev)
  obtain ⟨ps,ws,plan,final⟩ :=
    (post _ (.head _) (head rev) (.tail _ (.tail _ (.head _)))).2 (outside rev)
  obtain ⟨rfl,rfl⟩ := order plan
  exact ⟨src,st,t,v,run,full,accepted,typed,retained,plan,final⟩

end Witness.IntScope

/-- Mixed blocks classified from source syntax. Independent validity
supplies the actual selected owners, the trace and both budgets. -/
theorem TypedChain.Branch.structural_complete {g : _root_.Surface.Graph} {m : String} {src : Source}
    (v : Valid g m src) (cases : TypedChain.Branch.StructuralCoverage g) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧
      ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, TypedChain.Branch.MixedPost src.layout h st := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,_,bodies,_,reads⟩ := TypedChain.Branch.structural_terms v cases
  obtain ⟨t,full,typed,retained⟩ := r.lower.result.retention_iff.mpr bodies
  refine ⟨_,t,r.front,full,r.acceptEq.trans full,typed,retained,?_⟩
  rw [r.prepared.file]
  exact List.forall_mem_singleton.mpr reads

namespace Witness.Derived
open TypedChain

theorem complete (rev : Bool) :
    ∃ src st t, Valid (graph rev) "tiny" src ∧ Front.run (graph rev) "tiny" = .ok st ∧
      trFull st = .ok t ∧ accept (graph rev) "tiny" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ Branch.Schedule src.layout (head rev) (sourceOrder rev) (checkOrder rev) ∧
      Final (head rev) (sourceOrder rev) st ∧ Final (head rev) (checkOrder rev) st := by
  obtain ⟨src,v⟩ := valid rev
  obtain ⟨st,t,run,full,accepted,typed,retained,post⟩ := Branch.structural_complete v (coverage rev)
  obtain ⟨ps,ws,plan,final⟩ :=
    (post _ (.head _) (head rev) (.tail _ (.tail _ (.head _)))).2 (outside rev)
  obtain ⟨rfl,rfl⟩ := order plan
  exact ⟨src,st,t,v,run,full,accepted,typed,retained,plan,final⟩

end Witness.Derived

/-- Guard syntax and independent validity suffice. All postconditions
refer to the state used for translation and request retention. -/
theorem Guarded.complete {g : _root_.Surface.Graph} {m : String} {src : Source}
    (v : Valid g m src) (cases : Guarded.Coverage g) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧ NamedLt.Plain st ∧
      ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Guarded.Post src.layout h st := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,_,bodies,_,reads⟩ := Guarded.terms v cases
  obtain ⟨t,full,typed,retained⟩ := r.lower.result.retention_iff.mpr bodies
  refine ⟨_,t,r.front,full,r.acceptEq.trans full,typed,retained,r.plain,?_⟩
  rw [r.prepared.file]
  exact List.forall_mem_singleton.mpr reads

namespace Witness.FuelCases

theorem complete (late : Bool) :
    ∃ src st t, Valid (graph late) "demo" src ∧ Front.run (graph late) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph late) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ Guarded.Recorded src.layout (item late 1) (order late) ⟨180,184⟩ st ∧
      ∃ x y z, Fuel.Exact (Fuel.stepAt st t.model.S src.next) (if late then 7 else 6) x ∧
        Fuel.Exact (Fuel.predAt st t.model.S src.constraint) 3 y ∧
        Fuel.Exact (Fuel.predAt st t.model.S src.invariant) 7 z ∧
        stepActOf st t.model.S src.next.resolved (Model.selfTy t.model.S) true = .ok x ∧
        statePredFn st t.model.S (fun _ => none) src.constraint.resolved = .ok y ∧
        statePredFn st t.model.S (fun _ => none) src.invariant.resolved = .ok z := by
  obtain ⟨src,v,_,a,c,i⟩ := inputs late
  obtain ⟨st,t,run,full,accepted,typed,retained,plain,post⟩ := Guarded.complete v (coverage late)
  obtain ⟨_,_,_,_,body,trace,read⟩ :=
    (post _ (.head _) (item late 1) (.tail _ (.head _))).2 (outside late)
  obtain ⟨rfl,rfl⟩ := positions body trace
  obtain ⟨_,_,_,exactCosts⟩ := Fuel.selected v plain t.model.S a c i
  exact ⟨src,st,t,v,run,full,accepted,typed,retained,read,exactCosts⟩

end Witness.FuelCases

/-- A comparison guard uses the same action state for body recordings,
parameterized translation and the model retained at production fuel. -/
theorem CompareGuards.complete {g : _root_.Surface.Graph} {m : String} {src : Source}
    (v : Valid g m src) (cases : CompareGuards.Coverage g) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧ t.model.S = .int ∧ NamedLt.Plain st ∧
      ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, CompareGuards.Final src.layout h st := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,_,bodies,_,layout,reads⟩ := CompareGuards.terms v cases
  obtain ⟨t,full,typed,retained⟩ := r.lower.result.retention_iff.mpr bodies
  have state : t.model.S = .int := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,names,_⟩ := retained
    have slot := (r.lower.result.full_layout full names).1
    exact (Prod.mk.inj (Except.ok.inj (slot.symm.trans layout))).2
  refine ⟨_,t,r.front,full,r.acceptEq.trans full,typed,retained,state,r.plain,?_⟩
  rw [r.prepared.file]
  exact List.forall_mem_singleton.mpr reads

namespace Witness.Compare
open CompareGuards (Recorded budget atFuel)

theorem selectedWith {ss : List SStmt} {src : Source} (v : Valid (graphWith ss) "demo" src) :
    src.next.resolved = ((stepWith ss).2,0,headerKey (stepWith ss)) := by
  obtain ⟨f,_,_,_,_,_,id,_,p⟩ := Inventory.prepare v
  have t := p.plan.targets
  obtain ⟨o,mem,path⟩ := t.next.header
  have arity := t.next.arity id
  rw [ite_eq_right (mt beq_iff_eq.mp t.kinds.distinct)] at arity
  have only : ∀ h ∈ [FuelCases.item false 0,stepWith ss,FuelCases.item false 2,FuelCases.item false 3],
      h.2.kind = .action → parameterTypes id h.2 = [.def_ id] → h = stepWith ss := by
    simp only [List.forall_mem_cons,List.not_mem_nil]
    exact ⟨fun _ bad => by contradiction,fun _ _ => True.intro,fun bad => by contradiction,
      fun bad => by contradiction,fun _ bad => bad.elim⟩
  have eq : fileWith ss = f := List.singleton_inj.mp p.file
  subst f
  have chosen := only (o,src.next.decl) mem t.kinds.next arity
  unfold Binding.resolved
  rw [← path,chosen]
  have key : "::".intercalate (headerPath (stepWith ss)) = headerKey (stepWith ss) := rfl
  rw [key]
  exact congrArg (fun d => (d,0,headerKey (stepWith ss))) (congrArg Prod.snd chosen)

theorem selected {c : Case} {src : Source} (v : Valid (graph c) "demo" src) :
    src.next.resolved = ((stepHeader c).2,0,headerKey (stepHeader c)) :=
  selectedWith v

theorem complete (c : Case) :
    ∃ src st t, Valid (graph c) "demo" src ∧ Front.run (graph c) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph c) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepHeader c) (order c).reverse st ∧
      (∀ k, budget (guards c) ≤ k → ∃ u, atFuel (stepHeader c) st (guards c) ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepHeader c) st (guards c) ⟨180,184⟩ 1000 := by
  obtain ⟨src,v⟩ := valid c
  obtain ⟨st,t,run,full,accepted,typed,retained,state,_,post⟩ := CompareGuards.complete v (coverage c)
  obtain ⟨ss,sp,⟨outer,ps,body,_,_,_,plan,read⟩,fuel,entry⟩ :=
    (post (file c) (.head _) (stepHeader c) (.tail _ (.head _))).2 (fresh c)
  change _root_.Surface.Block.mk (guards c) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ = _ at body
  cases body
  rw [positions plan] at read
  rw [← selected v] at entry
  exact ⟨src,st,t,v,run,full,accepted,typed,retained,state,read,fuel,entry⟩

end Witness.Compare

/-- All requested entries are translated on the same state that retains
the popped blocks' path resolutions and type marks. -/
theorem LocalGuards.Measured.complete {price fuel : List SStmt → Nat} {cap}
    (F : LocalGuards.Measured price fuel cap)
    {g : _root_.Surface.Graph} {m : String} {src : Source}
    (v : Valid g m src) (cases : F.Coverage g) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧ t.model.S = .int ∧ NamedLt.Plain st ∧
      ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, F.Final src.layout h st := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,_,bodies,_,layout,reads⟩ := F.terms v cases
  obtain ⟨t,full,typed,retained⟩ := r.lower.result.retention_iff.mpr bodies
  have state : t.model.S = .int := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,names,_⟩ := retained
    have slot := (r.lower.result.full_layout full names).1
    exact (Prod.mk.inj (Except.ok.inj (slot.symm.trans layout))).2
  refine ⟨_,t,r.front,full,r.acceptEq.trans full,typed,retained,state,r.plain,?_⟩
  rw [r.prepared.file]
  exact List.forall_mem_singleton.mpr reads

theorem LocalGuards.Execution.complete (F : LocalGuards.Execution)
    {g : _root_.Surface.Graph} {m : String} {src : Source}
    (v : Valid g m src) (cases : F.Coverage g) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧ t.model.S = .int ∧ NamedLt.Plain st ∧
      ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, F.Final src.layout h st :=
  F.measured.complete v cases

theorem LocalGuards.Driver.complete (F : LocalGuards.Driver)
    {g : _root_.Surface.Graph} {m : String} {src : Source}
    (v : Valid g m src) (cases : F.Coverage g) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧ t.model.S = .int ∧ NamedLt.Plain st ∧
      ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, F.Final src.layout h st :=
  F.execution.complete v cases

theorem LocalGuards.Engine.complete (F : LocalGuards.Engine)
    {g : _root_.Surface.Graph} {m : String} {src : Source}
    (v : Valid g m src) (cases : F.Coverage g) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧ t.model.S = .int ∧ NamedLt.Plain st ∧
      ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, F.Final src.layout h st :=
  F.driver.complete v cases

theorem LocalGuards.Family.complete (F : LocalGuards.Family)
    {g : _root_.Surface.Graph} {m : String} {src : Source}
    (v : Valid g m src) (cases : F.Coverage g) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧ t.model.S = .int ∧ NamedLt.Plain st ∧
      ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, F.Final src.layout h st :=
  F.engine.complete v cases

theorem LocalGuards.complete {g : _root_.Surface.Graph} {m : String} {src : Source}
    (v : Valid g m src) (cases : LocalGuards.Coverage g) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧ t.model.S = .int ∧ NamedLt.Plain st ∧
      ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, LocalGuards.Final src.layout h st :=
  LocalGuards.comparison.complete v cases

theorem LocalGuards.Boolean.complete {g : _root_.Surface.Graph} {m : String} {src : Source}
    (v : Valid g m src) (cases : LocalGuards.Boolean.Coverage g) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧ t.model.S = .int ∧ NamedLt.Plain st ∧
      ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, LocalGuards.Boolean.Final src.layout h st :=
  LocalGuards.Boolean.family.complete v cases

/-- Guard-local Boolean copies may shadow an integer used to initialize
the first Boolean. Coverage asks only for the source forms. -/
theorem LocalGuards.Flags.complete {g : _root_.Surface.Graph} {m : String} {src : Source}
    (v : Valid g m src) (cases : LocalGuards.Flags.Coverage g) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧ t.model.S = .int ∧ NamedLt.Plain st ∧
      ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, LocalGuards.Flags.Final src.layout h st :=
  LocalGuards.Flags.family.complete v cases

/-- Boolean suffix initializers and results may read multiple locals,
including repeated reads on a flattened conjunction spine. -/
theorem LocalGuards.Links.complete {g : _root_.Surface.Graph} {m : String} {src : Source}
    (v : Valid g m src) (cases : LocalGuards.Links.Coverage g) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧ t.model.S = .int ∧ NamedLt.Plain st ∧
      ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, LocalGuards.Links.Final src.layout h st :=
  LocalGuards.Links.family.complete v cases

/-- Mixed local sorts may alternate through the entire guard block. -/
theorem LocalGuards.Blend.complete {g : _root_.Surface.Graph} {m : String} {src : Source}
    (v : Valid g m src) (cases : LocalGuards.Blend.Coverage g) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧ t.model.S = .int ∧ NamedLt.Plain st ∧
      ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, LocalGuards.Blend.Final src.layout h st :=
  LocalGuards.Blend.family.complete v cases

/-- Integer tests can occur anywhere in a Boolean guard formula. -/
theorem LocalGuards.Leaves.complete {g : _root_.Surface.Graph} {m : String} {src : Source}
    (v : Valid g m src) (cases : LocalGuards.Leaves.Coverage g) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧ t.model.S = .int ∧ NamedLt.Plain st ∧
      ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, LocalGuards.Leaves.Final src.layout h st :=
  LocalGuards.Leaves.family.complete v cases

namespace Witness.LocalGuard
open LocalGuards (Recorded budget)
open CompareGuards (atFuel)

theorem complete (shadow : Bool) :
    ∃ src st t, Valid (graph shadow) "demo" src ∧ Front.run (graph shadow) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph shadow) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepHeader shadow) (marks shadow) st ∧
      (∀ k, budget (guards shadow) ≤ k → ∃ u, atFuel (stepHeader shadow) st (guards shadow) ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepHeader shadow) st (guards shadow) ⟨180,184⟩ 1000 := by
  obtain ⟨src,v⟩ := valid shadow
  obtain ⟨st,t,run,full,accepted,typed,retained,state,_,post⟩ := LocalGuards.complete v (coverage shadow)
  obtain ⟨ss,sp,⟨outer,ps,body,_,_,_,plan,read⟩,fuel,entry⟩ :=
    (post (Compare.fileWith (guards shadow)) (.head _) (stepHeader shadow) (.tail _ (.head _))).2 (fresh shadow)
  change _root_.Surface.Block.mk (guards shadow) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ = _ at body
  cases body
  rw [positions plan] at read
  have eq : src.next.resolved = ((stepHeader shadow).2,0,headerKey (stepHeader shadow)) :=
    Compare.selectedWith v
  rw [← eq] at entry
  exact ⟨src,st,t,v,run,full,accepted,typed,retained,state,read,fuel,entry⟩

end Witness.LocalGuard

namespace Witness.BoolGuard
open LocalGuards (Recorded budget)
open CompareGuards (atFuel)

theorem complete (chain : Bool) :
    ∃ src st t, Valid (graph chain) "demo" src ∧ Front.run (graph chain) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph chain) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepHeader chain) (marks chain) st ∧
      (∀ k, budget (guards chain) ≤ k → ∃ u, atFuel (stepHeader chain) st (guards chain) ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepHeader chain) st (guards chain) ⟨180,184⟩ 1000 := by
  obtain ⟨src,v⟩ := valid chain
  obtain ⟨st,t,run,full,accepted,typed,retained,state,_,post⟩ := LocalGuards.Boolean.complete v (coverage chain)
  obtain ⟨ss,sp,⟨outer,ps,body,_,_,_,plan,read⟩,fuel,entry⟩ :=
    (post (Compare.fileWith (guards chain)) (.head _) (stepHeader chain) (.tail _ (.head _))).2 (fresh chain)
  change _root_.Surface.Block.mk (guards chain) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ = _ at body
  cases body
  rw [positions plan] at read
  have eq : src.next.resolved = ((stepHeader chain).2,0,headerKey (stepHeader chain)) :=
    Compare.selectedWith v
  rw [← eq] at entry
  exact ⟨src,st,t,v,run,full,accepted,typed,retained,state,read,fuel,entry⟩

end Witness.BoolGuard

namespace Witness.FlagGuard
open LocalGuards (Recorded budget)
open CompareGuards (atFuel)

theorem complete (chain : Bool) :
    ∃ src st t, Valid (graph chain) "demo" src ∧ Front.run (graph chain) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph chain) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepHeader chain) (marks chain) st ∧
      (∀ k, budget (guards chain) ≤ k → ∃ u, atFuel (stepHeader chain) st (guards chain) ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepHeader chain) st (guards chain) ⟨180,184⟩ 1000 := by
  obtain ⟨src,v⟩ := valid chain
  obtain ⟨st,t,run,full,accepted,typed,retained,state,_,post⟩ := LocalGuards.Flags.complete v (coverage chain)
  obtain ⟨ss,sp,⟨outer,ps,body,_,_,_,plan,read⟩,fuel,entry⟩ :=
    (post (Compare.fileWith (guards chain)) (.head _) (stepHeader chain) (.tail _ (.head _))).2 (fresh chain)
  change _root_.Surface.Block.mk (guards chain) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ = _ at body
  cases body
  rw [positions plan] at read
  have eq : src.next.resolved = ((stepHeader chain).2,0,headerKey (stepHeader chain)) :=
    Compare.selectedWith v
  rw [← eq] at entry
  exact ⟨src,st,t,v,run,full,accepted,typed,retained,state,read,fuel,entry⟩

end Witness.FlagGuard

namespace Witness.LinkGuard
open LocalGuards (Recorded budget)
open CompareGuards (atFuel)

theorem complete (chain : Bool) :
    ∃ src st t, Valid (graph chain) "demo" src ∧ Front.run (graph chain) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph chain) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepHeader chain) (marks chain) st ∧
      (∀ k, budget (guards chain) ≤ k → ∃ u, atFuel (stepHeader chain) st (guards chain) ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepHeader chain) st (guards chain) ⟨180,184⟩ 1000 := by
  obtain ⟨src,v⟩ := valid chain
  obtain ⟨st,t,run,full,accepted,typed,retained,state,_,post⟩ := LocalGuards.Links.complete v (coverage chain)
  obtain ⟨ss,sp,⟨outer,ps,body,_,_,_,plan,read⟩,fuel,entry⟩ :=
    (post (Compare.fileWith (guards chain)) (.head _) (stepHeader chain) (.tail _ (.head _))).2 (fresh chain)
  change _root_.Surface.Block.mk (guards chain) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ = _ at body
  cases body
  rw [positions plan] at read
  have eq : src.next.resolved = ((stepHeader chain).2,0,headerKey (stepHeader chain)) :=
    Compare.selectedWith v
  rw [← eq] at entry
  exact ⟨src,st,t,v,run,full,accepted,typed,retained,state,read,fuel,entry⟩

end Witness.LinkGuard

namespace Witness.BlendGuard
open LocalGuards (Recorded budget)
open CompareGuards (atFuel)

theorem complete (chain : Bool) :
    ∃ src st t, Valid (graph chain) "demo" src ∧ Front.run (graph chain) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph chain) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepHeader chain) (marks chain) st ∧
      (∀ k, budget (guards chain) ≤ k → ∃ u, atFuel (stepHeader chain) st (guards chain) ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepHeader chain) st (guards chain) ⟨180,184⟩ 1000 := by
  obtain ⟨src,v⟩ := valid chain
  obtain ⟨st,t,run,full,accepted,typed,retained,state,_,post⟩ := LocalGuards.Blend.complete v (coverage chain)
  obtain ⟨ss,sp,⟨outer,ps,body,_,_,_,plan,read⟩,fuel,entry⟩ :=
    (post (Compare.fileWith (guards chain)) (.head _) (stepHeader chain) (.tail _ (.head _))).2 (fresh chain)
  change _root_.Surface.Block.mk (guards chain) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ = _ at body
  cases body
  rw [positions plan] at read
  have eq : src.next.resolved = ((stepHeader chain).2,0,headerKey (stepHeader chain)) :=
    Compare.selectedWith v
  rw [← eq] at entry
  exact ⟨src,st,t,v,run,full,accepted,typed,retained,state,read,fuel,entry⟩

end Witness.BlendGuard

namespace Witness.LeafGuard
open LocalGuards (Recorded budget)
open CompareGuards (atFuel)

theorem finish {ss : List SStmt} {w : LocalTail.Writes}
    (input : ∃ src, Valid (Compare.graphWith ss) "demo" src)
    (covered : LocalGuards.Leaves.Coverage (Compare.graphWith ss))
    (active : ¬ Guarded.Prior (Compare.stepWith ss))
    (unique : ∀ {s u}, LocalGuards.Leaves.Plan s (Compare.stepWith ss) ⟨180,184⟩ ss u → u = w) :
    ∃ src st t, Valid (Compare.graphWith ss) "demo" src ∧ Front.run (Compare.graphWith ss) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (Compare.graphWith ss) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (Compare.stepWith ss) w st ∧
      (∀ k, budget ss ≤ k → ∃ u, atFuel (Compare.stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (Compare.stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v⟩ := input
  obtain ⟨st,t,run,full,accepted,typed,retained,state,_,post⟩ := LocalGuards.Leaves.complete v covered
  obtain ⟨stmts,sp,⟨outer,ps,body,_,_,_,plan,read⟩,fuel,entry⟩ :=
    (post (Compare.fileWith ss) (.head _) (Compare.stepWith ss) (.tail _ (.head _))).2 active
  change _root_.Surface.Block.mk ss (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ = _ at body
  cases body
  rw [unique plan] at read
  have eq : src.next.resolved = ((Compare.stepWith ss).2,0,headerKey (Compare.stepWith ss)) :=
    Compare.selectedWith v
  rw [← eq] at entry
  exact ⟨src,st,t,v,run,full,accepted,typed,retained,state,read,fuel,entry⟩

theorem complete (chain : Bool) :
    ∃ src st t, Valid (graph chain) "demo" src ∧ Front.run (graph chain) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph chain) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepHeader chain) (marks chain) st ∧
      (∀ k, budget (guards chain) ≤ k → ∃ u, atFuel (stepHeader chain) st (guards chain) ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepHeader chain) st (guards chain) ⟨180,184⟩ 1000 :=
  finish (valid chain) (coverage chain) (fresh chain) positions

end Witness.LeafGuard

namespace Witness.SideGuard
open LocalGuards (Recorded budget)
open CompareGuards (atFuel)

theorem complete (rev : Bool) :
    ∃ src st t, Valid (graph rev) "demo" src ∧ Front.run (graph rev) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph rev) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepHeader rev) (marks rev) st ∧
      (∀ k, budget (guards rev) ≤ k → ∃ u, atFuel (stepHeader rev) st (guards rev) ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepHeader rev) st (guards rev) ⟨180,184⟩ 1000 :=
  LeafGuard.finish (valid rev) (coverage rev) (fresh rev) positions

end Witness.SideGuard

namespace Witness.SumGuard
open LocalGuards (Recorded budget)
open CompareGuards (atFuel)

theorem complete (k : Shape) :
    ∃ src st t, Valid (graph k) "demo" src ∧ Front.run (graph k) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph k) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepHeader k) (marks k) st ∧
      (∀ fuel, budget (guards k) ≤ fuel → ∃ u, atFuel (stepHeader k) st (guards k) ⟨180,184⟩ fuel = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepHeader k) st (guards k) ⟨180,184⟩ 1000 :=
  LeafGuard.finish (valid k) (coverage k) (fresh k) positions

end Witness.SumGuard

namespace Witness.RhsGuard
open LocalGuards (Recorded budget)
open CompareGuards (atFuel)

theorem complete (k : Bool) :
    ∃ src st t, Valid (graph k) "demo" src ∧ Front.run (graph k) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph k) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepHeader k) (marks k) st ∧
      (∀ fuel, budget (guards k) ≤ fuel → ∃ u, atFuel (stepHeader k) st (guards k) ⟨180,184⟩ fuel = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepHeader k) st (guards k) ⟨180,184⟩ 1000 :=
  LeafGuard.finish (valid k) (coverage k) (fresh k) positions

end Witness.RhsGuard

namespace Witness.InnerGuard
open LocalGuards (Recorded budget)
open CompareGuards (atFuel)

theorem complete (k : Bool) :
    ∃ src st t, Valid (graph k) "demo" src ∧ Front.run (graph k) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph k) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (stepHeader k) (marks k) st ∧
      (∀ fuel, budget (guards k) ≤ fuel → ∃ u, atFuel (stepHeader k) st (guards k) ⟨180,184⟩ fuel = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (stepHeader k) st (guards k) ⟨180,184⟩ 1000 :=
  LeafGuard.finish (valid k) (coverage k) (fresh k) positions

end Witness.InnerGuard

namespace Witness.SortedGuard
open LocalGuards (Recorded)
open Sorted (scanner)
open CompareGuards (atFuel)

theorem finish {F : Fragment.Series.Scanner} {ss : List SStmt} {w : LocalTail.Writes}
    (input : ∃ src, Valid (Compare.graphWith ss) "demo" src)
    (ok : F.analyze ⟨180,184⟩ ss = some w) (ne : ss ≠ []) :
    ∃ src st t, Valid (Compare.graphWith ss) "demo" src ∧ Front.run (Compare.graphWith ss) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (Compare.graphWith ss) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (Compare.stepWith ss) w st ∧
      F.budget ss ≤ 772 ∧ (∀ k, F.budget ss ≤ k → ∃ u, atFuel (Compare.stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (Compare.stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v⟩ := input
  obtain ⟨st,t,run,full,accepted,typed,retained,state,_,post⟩ := F.family.complete v (cover ok)
  have active : ¬ Guarded.Prior (Compare.stepWith ss) := by
    have shape : (Compare.stepWith ss).2.body =
        .mk ss (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
    cases ss with
    | nil => contradiction
    | cons st ss =>
      obtain ⟨_,_,_,rfl,_⟩ := Fragment.Series.Scanner.conditions ok st (.head _)
      exact Guarded.outside rfl shape
  obtain ⟨stmts,sp,⟨outer,ps,body,_,_,bound,⟨_,plan⟩,read⟩,fuel,entry⟩ :=
    (post (Compare.fileWith ss) (.head _) (Compare.stepWith ss) (.tail _ (.head _))).2 active
  change _root_.Surface.Block.mk ss (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ = _ at body
  cases body
  rw [Option.some.inj (plan.exact.symm.trans ok)] at read
  have eq : src.next.resolved = ((Compare.stepWith ss).2,0,headerKey (Compare.stepWith ss)) :=
    Compare.selectedWith v
  rw [← eq] at entry
  exact ⟨src,st,t,v,run,full,accepted,typed,retained,state,read,bound,fuel,entry⟩

theorem complete (k : Bool) :
    ∃ src st t, Valid (graph k) "demo" src ∧ Front.run (graph k) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph k) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (Compare.stepWith (guards k)) (marks k) st ∧
      scanner.budget (guards k) ≤ 772 ∧
      (∀ fuel, scanner.budget (guards k) ≤ fuel → ∃ u, atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ fuel = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ 1000 :=
  finish (valid k) (order k) (by cases k <;> intro bad <;> contradiction)

end Witness.SortedGuard

namespace Witness.SeriesGuard
open LocalGuards (Recorded)
open Fragment.Series (budget analyze)
open CompareGuards (atFuel)

theorem same_analysis (ss : List SStmt) :
    Fragment.Series.scanner.analyze ⟨180,184⟩ ss = analyze ⟨180,184⟩ ss := by
  induction ss with
  | nil => rfl
  | cons st ss ih =>
    cases st <;> try rfl
    simp only [Fragment.Series.Scanner.analyze,analyze,ih]
    rfl

theorem finish {ss : List SStmt} {w : LocalTail.Writes}
    (input : ∃ src, Valid (Compare.graphWith ss) "demo" src)
    (ok : analyze ⟨180,184⟩ ss = some w) (ne : ss ≠ []) :
    ∃ src st t, Valid (Compare.graphWith ss) "demo" src ∧ Front.run (Compare.graphWith ss) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (Compare.graphWith ss) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (Compare.stepWith ss) w st ∧
      budget ss ≤ 772 ∧ (∀ k, budget ss ≤ k → ∃ u, atFuel (Compare.stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (Compare.stepWith ss) st ss ⟨180,184⟩ 1000 := by
  have run := SortedGuard.finish input ((same_analysis ss).trans ok) ne
  simpa only [Fragment.Series.Scanner.budget,Fragment.Series.same_cost,budget] using run

theorem complete (k : Bool) :
    ∃ src st t, Valid (graph k) "demo" src ∧ Front.run (graph k) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph k) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (Compare.stepWith (guards k)) (marks k) st ∧
      budget (guards k) ≤ 772 ∧
      (∀ fuel, budget (guards k) ≤ fuel → ∃ u, atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ fuel = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ 1000 :=
  finish (valid k) (order k) (by cases k <;> intro bad <;> contradiction)

end Witness.SeriesGuard

namespace Witness.FormulaGuard
open LocalGuards (Recorded)
open Sorted (formulas)
open CompareGuards (atFuel)

theorem complete (k : Case) :
    ∃ src st t, Valid (graph k) "demo" src ∧ Front.run (graph k) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph k) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (Compare.stepWith (guards k)) (marks k) st ∧
      formulas.scanner.budget (guards k) ≤ 772 ∧
      (∀ fuel, formulas.scanner.budget (guards k) ≤ fuel → ∃ u, atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ fuel = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ 1000 :=
  SortedGuard.finish (valid k) (order k) (by cases k <;> intro bad <;> contradiction)

end Witness.FormulaGuard

namespace Witness.CompareInit
open LocalGuards (Recorded)
open Sorted (comparisons)
open CompareGuards (atFuel)

theorem complete (k : Case) :
    ∃ src st t, Valid (graph k) "demo" src ∧ Front.run (graph k) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph k) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (Compare.stepWith (guards k)) (marks k) st ∧
      comparisons.scanner.budget (guards k) ≤ 772 ∧
      (∀ fuel, comparisons.scanner.budget (guards k) ≤ fuel → ∃ u, atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ fuel = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ 1000 :=
  SortedGuard.finish (valid k) (order k) (by cases k <;> intro bad <;> contradiction)

end Witness.CompareInit

namespace Witness.LogicInit
open LocalGuards (Recorded)
open Sorted (logical)
open CompareGuards (atFuel)

theorem complete (k : Case) :
    ∃ src st t, Valid (graph k) "demo" src ∧ Front.run (graph k) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph k) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (Compare.stepWith (guards k)) (marks k) st ∧
      logical.scanner.budget (guards k) ≤ 772 ∧
      (∀ fuel, logical.scanner.budget (guards k) ≤ fuel → ∃ u, atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ fuel = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ 1000 :=
  SortedGuard.finish (valid k) (order k) (by cases k <;> intro bad <;> contradiction)

end Witness.LogicInit

namespace Witness.EqualityInit
open LogicInit (Case marks)
open LocalGuards (Recorded)
open Sorted (equalities)
open CompareGuards (atFuel)

theorem complete (k : Case) :
    ∃ src st t, Valid (graph k) "demo" src ∧ Front.run (graph k) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph k) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (Compare.stepWith (guards k)) (marks k) st ∧
      equalities.scanner.budget (guards k) ≤ 772 ∧
      (∀ fuel, equalities.scanner.budget (guards k) ≤ fuel → ∃ u, atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ fuel = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ 1000 :=
  SortedGuard.finish (valid k) (order k) (by cases k <;> intro bad <;> contradiction)

end Witness.EqualityInit

namespace Witness.FinalGuard
open LocalGuards (Recorded)
open Sorted (equalities)
open CompareGuards (atFuel)

theorem complete (k : Case) :
    ∃ src st t, Valid (graph k) "demo" src ∧ Front.run (graph k) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph k) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (Compare.stepWith (guards k)) (marks k) st ∧
      equalities.finalScanner.budget (guards k) ≤ 772 ∧
      (∀ fuel, equalities.finalScanner.budget (guards k) ≤ fuel → ∃ u, atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ fuel = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ 1000 :=
  SortedGuard.finish (valid k) (order k) (by cases k <;> intro bad <;> contradiction)

end Witness.FinalGuard

namespace Witness.ScopedFlag
open LocalGuards (Recorded)
open Sorted (equalities)
open CompareGuards (atFuel)

theorem complete (k : Case) :
    ∃ src st t, Valid (graph k) "demo" src ∧ Front.run (graph k) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph k) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (Compare.stepWith (guards k)) (marks k) st ∧
      equalities.scopedScanner.budget (guards k) ≤ 772 ∧
      (∀ fuel, equalities.scopedScanner.budget (guards k) ≤ fuel → ∃ u, atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ fuel = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ 1000 :=
  SortedGuard.finish (valid k) (order k) (by cases k <;> intro bad <;> contradiction)

end Witness.ScopedFlag

namespace Witness.ScopedInit
open LocalGuards (Recorded)
open Sorted (bindingScanner)
open CompareGuards (atFuel)

theorem complete (k : Case) :
    ∃ src st t, Valid (graph k) "demo" src ∧ Front.run (graph k) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph k) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (Compare.stepWith (guards k)) (marks k) st ∧
      bindingScanner.budget (guards k) ≤ 772 ∧
      (∀ fuel, bindingScanner.budget (guards k) ≤ fuel → ∃ u, atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ fuel = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ 1000 :=
  SortedGuard.finish (valid k) (order k) (by cases k <;> intro bad <;> contradiction)

end Witness.ScopedInit

theorem Annotated.complete
    {g : _root_.Surface.Graph} {m : String} {src : Source}
    (v : Valid g m src) (cases : Annotated.Coverage g) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧ t.model.S = .int ∧ NamedLt.Plain st ∧ PlainScope st ∧
      ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Annotated.Final src.layout h st := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,scope,_,bodies,_,layout,reads⟩ := Annotated.terms v cases
  obtain ⟨t,full,typed,retained⟩ := r.lower.result.retention_iff.mpr bodies
  have state : t.model.S = .int := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,names,_⟩ := retained
    have slot := (r.lower.result.full_layout full names).1
    exact (Prod.mk.inj (Except.ok.inj (slot.symm.trans layout))).2
  refine ⟨_,t,r.front,full,r.acceptEq.trans full,typed,retained,state,r.plain,scope,?_⟩
  rw [r.prepared.file]
  exact List.forall_mem_singleton.mpr reads

namespace Witness.AnnotatedGuard
open LocalGuards (Recorded)
open CompareGuards (atFuel)

theorem finish {ss : List SStmt} {w : LocalTail.Writes}
    (input : ∃ src, Valid (Compare.graphWith ss) "demo" src)
    (ok : Annotated.analyze ⟨180,184⟩ ss = some w) (ne : ss ≠ []) :
    ∃ src st t, Valid (Compare.graphWith ss) "demo" src ∧ Front.run (Compare.graphWith ss) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (Compare.graphWith ss) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (Compare.stepWith ss) w st ∧
      Annotated.budget ss ≤ 772 ∧
      (∀ k, Annotated.budget ss ≤ k → ∃ u, atFuel (Compare.stepWith ss) st ss ⟨180,184⟩ k = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (Compare.stepWith ss) st ss ⟨180,184⟩ 1000 := by
  obtain ⟨src,v⟩ := input
  obtain ⟨st,t,run,full,accepted,typed,retained,state,_,_,post⟩ := Annotated.complete v (cover ok)
  have active : ¬ Guarded.Prior (Compare.stepWith ss) := by
    have shape : (Compare.stepWith ss).2.body =
        .mk ss (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
    cases ss with
    | nil => contradiction
    | cons st ss =>
      obtain ⟨_,_,_,rfl,_⟩ := Annotated.conditions ok st (.head _)
      exact Guarded.outside rfl shape
  obtain ⟨stmts,sp,⟨outer,ps,body,_,_,bound,plan,read⟩,fuel,entry⟩ :=
    (post (Compare.fileWith ss) (.head _) (Compare.stepWith ss) (.tail _ (.head _))).2 active
  change _root_.Surface.Block.mk ss (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ = _ at body
  cases body
  rw [Option.some.inj (plan.exact.symm.trans ok)] at read
  have eq : src.next.resolved = ((Compare.stepWith ss).2,0,headerKey (Compare.stepWith ss)) :=
    Compare.selectedWith v
  rw [← eq] at entry
  exact ⟨src,st,t,v,run,full,accepted,typed,retained,state,read,bound,fuel,entry⟩

theorem complete (k : Case) :
    ∃ src st t, Valid (graph k) "demo" src ∧ Front.run (graph k) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph k) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (Compare.stepWith (guards k)) (marks k) st ∧
      Annotated.budget (guards k) ≤ 772 ∧
      (∀ fuel, Annotated.budget (guards k) ≤ fuel →
        ∃ u, atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ fuel = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ 1000 :=
  finish (valid k) (order k) (by cases k <;> intro bad <;> contradiction)

end Witness.AnnotatedGuard

namespace Witness.NestedAnn
open LocalGuards (Recorded)
open CompareGuards (atFuel)

theorem complete (k : Case) :
    ∃ src st t, Valid (graph k) "demo" src ∧ Front.run (graph k) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph k) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (Compare.stepWith (guards k)) (marks k) st ∧
      Annotated.budget (guards k) ≤ 772 ∧
      (∀ fuel, Annotated.budget (guards k) ≤ fuel →
        ∃ u, atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ fuel = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ 1000 :=
  AnnotatedGuard.finish (valid k) (order k) (by cases k <;> intro bad <;> contradiction)

end Witness.NestedAnn

namespace Witness.AnnOps
open LocalGuards (Recorded)
open CompareGuards (atFuel)

theorem complete (k : Case) :
    ∃ src st t, Valid (graph k) "demo" src ∧ Front.run (graph k) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph k) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (Compare.stepWith (guards k)) (marks k) st ∧
      Annotated.budget (guards k) ≤ 772 ∧
      (∀ fuel, Annotated.budget (guards k) ≤ fuel →
        ∃ u, atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ fuel = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ 1000 :=
  AnnotatedGuard.finish (valid k) (order k) (by cases k <;> intro bad <;> contradiction)

end Witness.AnnOps

namespace Witness.AnnCmp
open LocalGuards (Recorded)
open CompareGuards (atFuel)

theorem complete (k : Case) :
    ∃ src st t, Valid (graph k) "demo" src ∧ Front.run (graph k) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph k) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (Compare.stepWith (guards k)) (marks k) st ∧
      Annotated.budget (guards k) ≤ 772 ∧
      (∀ fuel, Annotated.budget (guards k) ≤ fuel →
        ∃ u, atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ fuel = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ 1000 :=
  AnnotatedGuard.finish (valid k) (order k) (by cases k <;> intro bad <;> contradiction)

end Witness.AnnCmp

namespace Witness.AnnArith
open LocalGuards (Recorded)
open CompareGuards (atFuel)

theorem complete (k : Case) :
    ∃ src st t, Valid (graph k) "demo" src ∧ Front.run (graph k) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph k) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (Compare.stepWith (guards k)) (marks k) st ∧
      Annotated.budget (guards k) ≤ 772 ∧
      (∀ fuel, Annotated.budget (guards k) ≤ fuel →
        ∃ u, atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ fuel = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ 1000 :=
  AnnotatedGuard.finish (valid k) (order k) (by cases k <;> intro bad <;> contradiction)

end Witness.AnnArith

namespace Witness.NumInit
open LocalGuards (Recorded)
open CompareGuards (atFuel)

theorem complete (k : Case) :
    ∃ src st t, Valid (graph k) "demo" src ∧ Front.run (graph k) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph k) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (Compare.stepWith (guards k)) (marks k) st ∧
      Annotated.budget (guards k) ≤ 772 ∧
      (∀ fuel, Annotated.budget (guards k) ≤ fuel →
        ∃ u, atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ fuel = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ 1000 :=
  AnnotatedGuard.finish (valid k) (order k) (by cases k <;> intro bad <;> contradiction)

end Witness.NumInit

namespace Witness.RootFlag
open LocalGuards (Recorded)
open CompareGuards (atFuel)

theorem complete (k : Case) :
    ∃ src st t, Valid (graph k) "demo" src ∧ Front.run (graph k) "demo" = .ok st ∧
      trFull st = .ok t ∧ accept (graph k) "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src st t ∧ t.model.S = .int ∧ Recorded src.layout (Compare.stepWith (guards k)) (marks k) st ∧
      Annotated.budget (guards k) ≤ 772 ∧
      (∀ fuel, Annotated.budget (guards k) ≤ fuel →
        ∃ u, atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ fuel = .ok u) ∧
      stepActOf st .int src.next.resolved (Model.selfTy .int) true =
        atFuel (Compare.stepWith (guards k)) st (guards k) ⟨180,184⟩ 1000 :=
  AnnotatedGuard.finish (valid k) (order k) (by cases k <;> intro bad <;> contradiction)

end Witness.RootFlag
end Pipeline.Surface.Tr.Fragment
