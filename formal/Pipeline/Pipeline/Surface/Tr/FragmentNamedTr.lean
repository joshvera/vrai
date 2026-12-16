import Pipeline.Surface.Tr.FragmentNamed

/-! # Experimental F0019 / #248, translating a named state predicate -/

namespace Pipeline.Surface.Tr.Fragment.NamedLt
open _root_.Surface _root_.Surface.Check TypedTLA

variable {s : Schema} {id : Nat} {h : Header} {st : St}

structure Plain (st : St) : Prop where
  effects : st.effects = []
  clear : st.opaqueTys = []
  wants : st.wantAt = {}
  mono : st.monoWant = {}

theorem Plain.want {c : Cx} (p : Plain c.st) (sp : SSpan) :
    c.wantAtRec c.unit sp = none := by
  simp [Cx.wantAtRec, p.mono, p.wants]

def bound (h : Header) (st : St) : Cx :=
  (context h st).bindState h.2

def target (r : NamedLt) : Tm .empty (Pipeline.Model.selfTy .int) .bool :=
  Tm.lt Capture.selfTerm (Tm.intLit r.value)

theorem tr_param (r : NamedLt) (n : Nat) (shape : r.Shape h) (input : BodyInput s h)
    (plain : Plain st) (saved : r.Recorded id h st) :
    tr (n+2) .empty (Pipeline.Model.selfTy .int) (bound h st) (.mk r.kind r.base) =
      .ok ⟨.int, Capture.selfTerm⟩ := by
  obtain ⟨x, ty, loc, params, same⟩ := (r.inputs input shape).1
  have no : Plain (bound h st).st := by
    simpa only [bound, Cx.bindState, shape.self, params, Cx.bindVar, context] using plain
  have res : (bound h st).res r.path = .ok (.local_ r.use.text) := by
    have e : (bound h st).resAtRec (bound h st).unit r.path = some (.local_ r.use.text) := by
      simp only [bound, Cx.bindState, shape.self, params]
      exact saved.name
    rw [Cx.res, e]; rfl
  rw [kind, tr, no.want]
  simp only [trPath, Bind.bind, Except.bind, res]
  simp only [bound, Cx.bindState, shape.self, params, Cx.bindVar, same,
    List.lookup, beq_self_eq_true]
  rfl

theorem tr_field (r : NamedLt) (n : Nat) (shape : r.Shape h) (input : BodyInput s h)
    (plain : Plain st) (saved : r.Recorded id h st)
    (slot : st.types[id]? = some ⟨s.state, .struct [⟨r.field.text, .int⟩]⟩) :
    tr (n+4) .empty (Pipeline.Model.selfTy .int) (bound h st)
      (.mk (.field (.mk r.kind r.base) r.field) r.proj) = .ok ⟨.int, Capture.selfTerm⟩ := by
  let c := bound h st
  obtain ⟨x, ty, loc, params⟩ := shape.param
  have state : c.st = st := by simp only [c, bound, Cx.bindState, shape.self, params]; rfl
  have no : Plain c.st := state.symm ▸ plain
  have recorded : c.checkTy r.base = .ok (.def_ id) := by
    have e : c.tyAtRec c.unit r.base = some (.def_ id) := by
      simp only [c, bound, Cx.bindState, shape.self, params]
      exact saved.base
    rw [Cx.checkTy, e]; rfl
  have fields : c.structFields (.def_ id) = .ok [⟨r.field.text, .int⟩] := by
    rw [Cx.structFields, state, slot]; rfl
  have handler : readsHandler c (.def_ id) = .ok () := by
    rw [readsHandler, no.clear]; rfl
  have laid : ([⟨r.field.text, .int⟩] : List Check.Field).mapM (c.lay ·.ty) = .ok [.int] := by rfl
  have base := Capture.at_int (n+2) (r.tr_param n shape input plain saved)
  rw [tr, no.want]
  erw [recorded]
  simp only [c] at fields handler laid
  simp only [Bind.bind, Except.bind, handler, fields, laid]
  erw [base]
  simp only [List.findIdx?_cons, beq_self_eq_true, ↓reduceIte]
  rfl

theorem tr_lt (r : NamedLt) (n : Nat) (shape : r.Shape h) (input : BodyInput s h)
    (plain : Plain st) (saved : r.Recorded id h st)
    (slot : st.types[id]? = some ⟨s.state, .struct [⟨r.field.text, .int⟩]⟩) :
    tr (n+7) .empty (Pipeline.Model.selfTy .int) (bound h st) (r.term r.kind) =
      .ok ⟨.bool, r.target⟩ := by
  let c := bound h st
  let lhs : SExpr := .mk (.field (.mk r.kind r.base) r.field) r.proj
  let rhs : SExpr := .mk (.int r.value) r.rhs
  obtain ⟨_, _, _, params⟩ := shape.param
  have no : Plain c.st := by
    simp only [c, bound, Cx.bindState, shape.self, params]
    exact plain
  have l : bvAt c lhs.sp = none := by
    have e : c.tyAtRec c.unit lhs.sp = some .int := by
      simp only [c, bound, Cx.bindState, shape.self, params]
      exact saved.proj
    rw [bvAt, e]; rfl
  have v : bvAt c rhs.sp = none := by
    have e : c.tyAtRec c.unit rhs.sp = some .int := by
      simp only [c, bound, Cx.bindState, shape.self, params]
      exact saved.rhs
    rw [bvAt, e]; rfl
  have left : trAt (n+5) .empty (Pipeline.Model.selfTy .int) c .int lhs =
      .ok Capture.selfTerm := Capture.at_int (n+4) (r.tr_field n shape input plain saved slot)
  have right : trAt (n+5) .empty (Pipeline.Model.selfTy .int) c .int rhs =
      .ok (Tm.intLit r.value) := by
    apply Capture.at_int (n+4)
    unfold rhs
    rw [tr, no.want]
    have noneAt : bvAt c r.rhs = none := v
    simp only [noneAt]
    rfl
  rw [FieldLt.term, tr, no.want]
  change trBinary (n+6) .empty (Pipeline.Model.selfTy .int) c .lt lhs rhs = _
  rw [trBinary]
  simp only [l, v, left, right]
  rfl

/-- The actual predicate translator, with its checked receiver guard
and production block fuel. The key can name a method or a free function. -/
theorem translate (r : NamedLt) (shape : r.Shape h) (input : BodyInput s h)
    (plain : Plain st) (saved : r.Recorded id h st)
    (slot : st.types[id]? = some ⟨s.state, .struct [⟨r.field.text, .int⟩]⟩) :
    statePredFn st .int (fun _ => none) (h.2, 0, headerKey h) = .ok r.target := by
  obtain ⟨_, _, _, params⟩ := shape.param
  obtain ⟨_, body⟩ := shape.body
  have checked : (context h st).checkedState h.2 = .ok (bound h st) := by
    simp only [Cx.checkedState, context, plain.effects]
    rfl
  unfold context at checked
  unfold statePredFn
  simp only [shape.self, params, body, checked, Option.toList_none, List.length_cons,
    List.length_nil, Nat.reduceAdd, beq_self_eq_true, ↓reduceIte, Bind.bind, Except.bind]
  exact Capture.pred_block 998 (r.tr_lt 991 shape input plain saved slot)

end Pipeline.Surface.Tr.Fragment.NamedLt
