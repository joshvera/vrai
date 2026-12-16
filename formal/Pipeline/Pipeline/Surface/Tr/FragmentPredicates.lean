import Pipeline.Surface.Tr.FragmentTypeOk

/-! # Experimental F0019 / #248, translation of the capture predicates -/

namespace Pipeline.Surface.Tr.Fragment
namespace Capture
open _root_.Surface _root_.Surface.Check Witness TypedTLA

variable {st : St} {id : Nat}

def predCx (st : St) (name : String) : Cx :=
  { st, unit := 0, key := "S::" ++ name, fn := name, stack := [name], self := some "self" }

theorem at_int {Γ : TyEnv} {cx : Cx} {e : SExpr} {t : Tm .empty Γ .int} (n : Nat)
    (h : tr n .empty Γ cx e = .ok ⟨.int, t⟩) :
    trAt (n+1) .empty Γ cx .int e = .ok t := by
  rw [trAt.eq_def]
  change (do let v ← tr n .empty Γ cx e; v.at .int "an expression") = _
  rw [h]
  rfl

/-- A singleton Int projection is the receiver itself in the target layout. -/
theorem pred_field (n lo : Nat) (name : String) (h : PredicateInputs id st)
    (ty : st.tyAt.get? (0,lo,lo+4) = some (.def_ id)) :
    tr (n+3) .empty (Pipeline.Model.selfTy .int) (predCx st name) (field lo) =
      .ok ⟨.int, selfTerm⟩ := by
  let c := predCx st name
  have read : Reads id c.st := h.reads
  have base : trAt (n+2) .empty (Pipeline.Model.selfTy .int) c .int
      (.mk .selfValue ⟨lo,lo+4⟩) = .ok selfTerm := by
    apply at_int (n+1)
    rw [tr, read.want]
    rfl
  have recorded : c.checkTy ⟨lo,lo+4⟩ = .ok (.def_ id) := by
    have hit : c.tyAtRec c.unit ⟨lo,lo+4⟩ = some (.def_ id) := (read.ty _).trans ty
    rw [Cx.checkTy, hit]
    rfl
  have fields : c.structFields (.def_ id) = .ok [⟨"n", .int⟩] := by
    rw [Cx.structFields, show c.st.types[id]? = _ from h.slot]
    rfl
  have plain : readsHandler c (.def_ id) = .ok () := by
    rw [readsHandler, show c.st.opaqueTys = [] from h.clear]
    rfl
  have laid : ([⟨"n", .int⟩] : List Check.Field).mapM (c.lay ·.ty) = .ok [.int] := by rfl
  rw [field, tr, read.want]
  erw [recorded]
  simp only [c] at plain fields laid
  simp only [Bind.bind, Except.bind, plain, fields, laid]
  erw [base]
  rfl

def safeExpr : SExpr :=
  .mk (.binary .lt (field 300) (.mk (.int 2) ⟨309,310⟩)) ⟨300,310⟩

def safeTerm : Tm .empty (Pipeline.Model.selfTy .int) .bool :=
  Tm.lt selfTerm (Tm.intLit 2)

theorem tr_safe (n : Nat) (h : PredicateInputs id st) :
    tr (n+6) .empty (Pipeline.Model.selfTy .int) (predCx st "safe") safeExpr =
      .ok ⟨.bool, safeTerm⟩ := by
  let c := predCx st "safe"
  let two : SExpr := .mk (.int 2) ⟨309,310⟩
  have read : Reads id c.st := h.reads
  obtain ⟨_, base, proj, lit, _⟩ := h.types
  have l : bvAt c (field 300).sp = none := by
    have ty : c.tyAtRec c.unit (field 300).sp = some .int := (read.ty _).trans proj
    rw [bvAt, ty]; rfl
  have r : bvAt c two.sp = none := by
    have ty : c.tyAtRec c.unit two.sp = some .int := (read.ty _).trans lit
    rw [bvAt, ty]; rfl
  have left := at_int (n+3) (pred_field n 300 "safe" h base)
  have right : trAt (n+4) .empty (Pipeline.Model.selfTy .int) c .int two =
      .ok (Tm.intLit 2) := by
    apply at_int (n+3)
    unfold two
    rw [tr, read.want]
    have noneAt : bvAt c ⟨309,310⟩ = none := r
    simp only [noneAt]
    rfl
  rw [safeExpr, tr, read.want]
  change trBinary (n+5) .empty (Pipeline.Model.selfTy .int) c .lt (field 300) two = _
  rw [trBinary]
  simp only [l, r, right]
  erw [left]
  rfl

theorem pred_block {cx : Cx} {e : SExpr}
    {t : Tm .empty (Pipeline.Model.selfTy .int) .bool} (n : Nat)
    (h : tr n .empty (Pipeline.Model.selfTy .int) cx e = .ok ⟨.bool, t⟩) :
    trBlockAt (n+2) .empty (Pipeline.Model.selfTy .int) cx .bool [] e = .ok t := by
  rw [trBlockAt, trBlock.eq_def]
  change (do let v ← tr n .empty (Pipeline.Model.selfTy .int) cx e
             v.at .bool "a block") = _
  rw [h]
  rfl

theorem pred_fn {f : SFn} {name : String} {e : SExpr} {span : SSpan}
    {t : Tm .empty (Pipeline.Model.selfTy .int) .bool}
    (effects : st.effects = []) (named : f.name.text = name)
    (self : f.selfParam.isSome) (params : f.params = []) (body : f.body = .mk [] e span)
    (term : tr 998 .empty (Pipeline.Model.selfTy .int) (predCx st name) e = .ok ⟨.bool, t⟩) :
    statePredFn st .int (fun _ => none) (f, 0, "S::" ++ name) = .ok t := by
  obtain ⟨receiver, hit⟩ := Option.isSome_iff_exists.mp self
  have checked : Cx.checkedState
      {st, unit := 0, key := "S::" ++ name, fn := name, stack := [name]} f =
      .ok (predCx st name) := by
    simp only [Cx.checkedState, effects, Cx.bindState, hit]
    rfl
  unfold statePredFn
  simp only [hit, params, named, body, checked, Option.toList_some, List.length_cons,
    List.length_nil, Nat.reduceAdd, beq_self_eq_true, ↓reduceIte, Bind.bind, Except.bind]
  exact pred_block 998 term

theorem allowed_fn (h : PredicateInputs id st) :
    statePredFn st .int (fun _ => none) (allowed.2, 0, "S::allowed") =
      .ok (Tm.boolLit true) := by
  refine pred_fn (name := "allowed") (e := .mk (.bool true) ⟨265,269⟩)
    (span := ⟨263,271⟩) h.effects rfl rfl rfl rfl ?_
  have read : Reads id (predCx st "allowed").st := h.reads
  rw [tr, read.want]
  rfl

theorem safe_fn (h : PredicateInputs id st) :
    statePredFn st .int (fun _ => none) (safe.2, 0, "S::safe") = .ok safeTerm :=
  pred_fn (name := "safe") (e := safeExpr) (span := ⟨298,312⟩)
    h.effects rfl rfl rfl rfl (tr_safe 992 h)

theorem source_predicates {x : String} {src : Source} (v : Valid (graph x) "demo" src) :
    src.constraint = ⟨["S", "allowed"], allowed.2⟩ ∧
    src.invariant = ⟨["S", "safe"], safe.2⟩ := by
  have h := v.1
  unfold read at h
  dsimp only [graph, withMethods] at h
  simp only [List.filterMap_cons, List.filterMap_nil] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, _, hq, _, _, rfl⟩ := h
  have selected := congrArg (Option.map (fun t => (t.1.constraint, t.1.invariant))) hq
  exact Prod.mk.inj (Option.some.inj selected.symm)

/-- Both predicates resolve through recorded keys in unit zero. -/
theorem predicate_refs (h : PredicateInputs id st) :
    refFn st (methodRef "allowed" 419 429) = .ok (allowed.2, 0, "S::allowed") ∧
    refFn st (methodRef "safe" 450 457) = .ok (safe.2, 0, "S::safe") := by
  simp only [refFn, refPath, methodRef, pathKey, Bind.bind, Except.bind, pure, Except.pure,
    h.refs.2.2.1, h.refs.2.2.2, h.permit, h.check, and_self]

def refsFor (st : St) (key : String) : List SExpr :=
  ((setting st key).map Tr.listOf).getD []

theorem predicate_entries (es : entriesIn st = .ok (expanded, 0)) :
    refsFor st "constraints" = [methodRef "allowed" 419 429] ∧
    refsFor st "invariants" = [methodRef "safe" 450 457] := by
  constructor <;> rw [refsFor, setting, entriesOf, es] <;> rfl

theorem predicate_lists (h : PredicateInputs id st) (es : entriesIn st = .ok (expanded, 0)) :
    (refsFor st "constraints").mapM (statePred st .int) = .ok [Tm.boolLit true] ∧
    (refsFor st "invariants").mapM (statePred st .int) = .ok [safeTerm] := by
  obtain ⟨c, i⟩ := predicate_entries es
  obtain ⟨allowedRef, safeRef⟩ := predicate_refs h
  simp only [c, i, List.mapM_cons, List.mapM_nil, statePred, statePredIn, allowedRef, safeRef,
    Bind.bind, Except.bind, allowed_fn h, safe_fn h]
  exact ⟨rfl, rfl⟩

def PredicateResult (x : String) (src : Source) : Prop :=
  ∃ id last, Front.run (graph x) "demo" = .ok last ∧
    stateOf last = .ok (.def_ id, .int) ∧ typeOkOf last (.def_ id) .int 0 = .ok none ∧
    statePredFn last .int (fun _ => none)
      (src.constraint.decl, 0, "::".intercalate src.constraint.path) = .ok (Tm.boolLit true) ∧
    statePredFn last .int (fun _ => none)
      (src.invariant.decl, 0, "::".intercalate src.invariant.path) = .ok safeTerm ∧
    (refsFor last "constraints").mapM (statePred last .int) = .ok [Tm.boolLit true] ∧
    (refsFor last "invariants").mapM (statePred last .int) = .ok [safeTerm]

theorem predicates_ok {x : String} {src : Source} (v : Valid (graph x) "demo" src) :
    PredicateResult x src := by
  obtain ⟨id, last, front, layout, h, noRange⟩ := type_ok v
  obtain ⟨t, same, es, _⟩ := recorded_behavior v
  obtain rfl := Except.ok.inj (front.symm.trans same)
  obtain ⟨c, i⟩ := source_predicates v
  refine ⟨id, last, front, layout, noRange, ?_, ?_, predicate_lists h es⟩
  · rw [c]; exact allowed_fn h
  · rw [i]; exact safe_fn h

end Capture

theorem Witness.capture_predicates :
    ∃ src, Valid (Witness.graph "__s") "demo" src ∧ Capture.PredicateResult "__s" src := by
  obtain ⟨src, valid⟩ := Witness.capture_valid
  exact ⟨src, valid, Capture.predicates_ok valid⟩

end Pipeline.Surface.Tr.Fragment
