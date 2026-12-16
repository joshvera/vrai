import Pipeline.Surface.Tr.FragmentReceiver

/-! # Experimental F0019 / #248, translating receiver predicates after request writes -/

namespace Pipeline.Surface.Tr.Fragment.ReceiverLt
open _root_.Surface _root_.Surface.Check TypedTLA CoveredBody
open NamedLt (bound Plain)
open Witness.Action (FieldLayout literal project_field)
open Capture (selfTerm at_int pred_block)

variable {s : Schema} {h : Header} {hs : List Header} {st last : St} {id : Nat} {r : FieldLt}

/-- All four type writes survive, including the root sharing the
projection's start, and the root sharing the literal's end. -/
structure Recorded (r : FieldLt) (id : Nat) (cx : Cx) : Prop where
  base : cx.tyAtRec cx.unit r.base = some (.def_ id)
  proj : cx.tyAtRec cx.unit r.proj = some .int
  rhs : cx.tyAtRec cx.unit r.rhs = some .int
  root : cx.tyAtRec cx.unit r.root = some .bool

theorem recorded (ready : LoopReady s id (h :: hs) st) (pos : Positions r h.2.span)
    (body : Fragment.Positions.BodyAt h (finish r id h st) last) :
    Recorded r id (bound h last) := by
  let cx := bound h last
  have state : cx.st = last := (Witness.Action.context_frame true h last).1
  have unit : cx.unit = 0 := (Witness.Action.context_frame true h last).2
  have key : cx.key = headerKey h := Inventory.context_key true h last
  have read {p} (inside : Syntax.Inside h.2.span p) :
      cx.tyAtRec cx.unit p = {cx with st := finish r id h st}.tyAtRec 0 p := by
    have eq := body.ty inside cx
    rw [show {cx with st := last} = cx by rw [← state]] at eq
    exact (congrArg (fun u => cx.tyAtRec u p) unit).trans eq
  have clear := ready.clear h (.head _)
  have b := (clear _ pos.base).monoTy (headerKey h)
  have p := (clear _ pos.proj).monoTy (headerKey h)
  have v := (clear _ pos.rhs).monoTy (headerKey h)
  have a := (clear _ pos.root).monoTy (headerKey h)
  have bp := Nat.ne_of_gt pos.baseEnd
  have pv := Nat.ne_of_gt pos.rightEnd
  have bv := Nat.ne_of_gt (Nat.lt_trans pos.baseEnd pos.rightEnd)
  have ap := Nat.ne_of_gt pos.rootEnd
  have ab := Nat.ne_of_gt (Nat.lt_trans pos.baseEnd pos.rootEnd)
  have av := Nat.ne_of_lt pos.starts
  change Recorded r id cx
  cases syn : lawCopy h.1 h.2 <;> constructor <;>
    simp only [read pos.base, read pos.proj, read pos.rhs, read pos.root] <;>
    simp only [Cx.tyAtRec, key, finish, leaveBody, FieldLt.written, saveType, enterBody, syn,
      ready.scope.plain.cur, Bool.false_eq_true, ↓reduceIte, Std.HashMap.get?_insert,
      beq_iff_eq, Prod.mk.injEq, bp, pv, bv, ap, ab, av, false_and, and_false,
      b, p, v, a, Option.orElse_none, Option.orElse_some]

def target (r : FieldLt) : Tm .empty (Pipeline.Model.selfTy .int) .bool :=
  Tm.lt selfTerm (Tm.intLit r.value)

theorem tr_comparison (n : Nat) (kind : _root_.Surface.ExprKind) (plain : Plain last)
    (saved : Recorded r id (bound h last))
    (slot : last.types[id]? = some ⟨s.state, .struct [⟨r.field.text,.int⟩]⟩)
    (base : tr (n+2) .empty (Pipeline.Model.selfTy .int) (bound h last) (.mk kind r.base) =
      .ok ⟨.int,selfTerm⟩) :
    tr (n+7) .empty (Pipeline.Model.selfTy .int) (bound h last) (r.term kind) =
      .ok ⟨.bool, target r⟩ := by
  let cx := bound h last
  let lhs : SExpr := .mk (.field (.mk kind r.base) r.field) r.proj
  let rhs : SExpr := .mk (.int r.value) r.rhs
  have state : cx.st = last := (Witness.Action.context_frame true h last).1
  have no : Plain cx.st := state.symm ▸ plain
  have layout : FieldLayout id cx s.state r.field.text := ⟨no, by rw [state]; exact slot⟩
  have left : trAt (n+5) .empty (Pipeline.Model.selfTy .int) cx .int lhs =
      .ok selfTerm := at_int (n+4) (project_field (n+2) r.proj layout rfl saved.base base)
  have right : trAt (n+5) .empty (Pipeline.Model.selfTy .int) cx .int rhs =
      .ok (Tm.intLit r.value) := at_int (n+4) (literal (n+3) r.value no saved.rhs)
  have l : bvAt cx lhs.sp = none := by rw [bvAt, show cx.tyAtRec cx.unit lhs.sp = _ from saved.proj]; rfl
  have v : bvAt cx rhs.sp = none := by rw [bvAt, show cx.tyAtRec cx.unit rhs.sp = _ from saved.rhs]; rfl
  rw [FieldLt.term, tr, no.want]
  change trBinary (n+6) .empty (Pipeline.Model.selfTy .int) cx .lt lhs rhs = _
  rw [trBinary]
  simp only [l, v, left, right]
  rfl

theorem tr_lt (n : Nat) (a : Inputs s r h) (plain : Plain last)
    (saved : Recorded r id (bound h last))
    (slot : last.types[id]? = some ⟨s.state, .struct [⟨r.field.text,.int⟩]⟩) :
    tr (n+7) .empty (Pipeline.Model.selfTy .int) (bound h last) (r.term .selfValue) =
      .ok ⟨.bool, target r⟩ := by
  apply tr_comparison n _ plain saved slot
  obtain ⟨_, present⟩ := Option.isSome_iff_exists.mp a.self
  have no : Plain (bound h last).st := by
    rw [show (bound h last).st = last from (Witness.Action.context_frame true h last).1]
    exact plain
  rw [tr, no.want]
  simp only [bound, Cx.bindState, present]
  rfl

theorem translate (form : Form r h) (ready : LoopReady s id (h :: hs) st)
    (body : Fragment.Positions.BodyAt h (finish r id h st) last)
    (plain : Plain last) (scalar : Scalar s id last) :
    statePredFn last .int (fun _ => none) (h.2,0,headerKey h) = .ok (target r) := by
  obtain ⟨placed,input,sig,_⟩ := ready.inputs _ (.head _)
  have a := inputs form placed input sig
  obtain ⟨_,fields,_⟩ := scalar.layout
  have slot := scalar.slot (a.fields (by rw [fields]; rfl))
  have saved := recorded ready (positions form placed) body
  obtain ⟨_, present⟩ := Option.isSome_iff_exists.mp a.self
  obtain ⟨_, shape⟩ := form
  have checked : (NamedLt.context h last).checkedState h.2 = .ok (bound h last) := by
    simp only [Cx.checkedState, NamedLt.context, plain.effects]
    rfl
  unfold NamedLt.context at checked
  simp only [statePredFn, present, a.empty, shape, checked, Option.toList_some, List.length_cons,
    List.length_nil, Nat.reduceAdd, beq_self_eq_true, ↓reduceIte, Bind.bind, Except.bind]
  exact pred_block 998 (tr_lt 991 a plain saved slot)

end Pipeline.Surface.Tr.Fragment.ReceiverLt
