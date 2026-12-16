import Pipeline.Surface.Tr.FragmentBehavior

/-! # Experimental F0019 / #248, translation of the capture initializer -/

namespace Pipeline.Surface.Tr.Fragment
namespace Capture
open _root_.Surface _root_.Surface.Check Witness TypedTLA

theorem no_assumptions {st : St} (es : entriesIn st = .ok (expanded, 0)) :
    setting st "assumptions" = none ∧
    (((setting st "assumptions").map Tr.listOf).getD []).mapM (assumption st) = .ok [] := by
  have h : setting st "assumptions" = none := by
    rw [setting, entriesOf, es]
    rfl
  rw [h]
  exact ⟨rfl, rfl⟩

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx}

theorem tr_zero (n : Nat) {sp : SSpan}
    (want : cx.wantAtRec cx.unit sp = none)
    (ty : cx.tyAtRec cx.unit sp = some .int) :
    tr (n+1) Φ Γ cx (.mk (.int 0) sp) = .ok ⟨.int, Tm.intLit 0⟩ := by
  have bv : bvAt cx sp = none := by rw [bvAt, ty]; rfl
  rw [tr, want]
  simp only [bv]
  rfl

/-- Reuse the checked Int translation for a singleton field, including
the local and literal values in the two step branches. -/
theorem field_value (n : Nat) {e : SExpr} {t : Tm Φ Γ .int}
    (value : tr n Φ Γ cx e = .ok ⟨.int, t⟩) :
    trDest (n+2) Φ Γ cx .int .int e = .ok t := by
  have atInt : trAt (n+1) Φ Γ cx .int e = .ok t := by
    rw [trAt.eq_def]
    change (do let v ← tr n Φ Γ cx e; v.at .int "an expression") = _
    rw [value]
    rfl
  rw [trDest]
  cases cx.wantAtRec cx.unit e.sp <;> simp only [atInt] <;> rfl

theorem field_list (n lo : Nat) {e : SExpr} {t : Tm Φ Γ .int}
    (value : tr n Φ Γ cx e = .ok ⟨.int, t⟩) :
    trFields (n+3) Φ Γ cx [⟨"n", .int⟩] [.int] [(ident "n" lo, some e)] none =
      .ok [⟨.int, t⟩] := by
  rw [trFields]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.zipIdx_cons, List.zipIdx_nil,
    List.mapM_cons, List.find?_cons, ident, beq_self_eq_true, field_value n value]
  rfl

theorem tr_record (n lo hi : Nat) {id : Nat} {name : String} {e : SExpr} {t : Tm Φ Γ .int}
    (want : cx.wantAtRec cx.unit ⟨lo,hi⟩ = none)
    (ty : cx.tyAtRec cx.unit ⟨lo,hi⟩ = some (.def_ id))
    (clear : cx.st.opaqueTys = []) (slot : cx.st.types[id]? = some ⟨name, state⟩)
    (value : tr n Φ Γ cx e = .ok ⟨.int, t⟩) :
    tr (n+4) Φ Γ cx (Witness.ret lo hi e) = .ok ⟨.int, t⟩ := by
  have lay : cx.lay (.def_ id) = .ok .int := by
    unfold Cx.lay
    rw [show Front.lay cx.st Front.layDepth (.def_ id) = some .int from
      lay_state clear slot (Front.layDepth - 3)]
    rfl
  have recorded : cx.checkTy ⟨lo,hi⟩ = .ok (.def_ id) := by rw [Cx.checkTy, ty]; rfl
  rw [Witness.ret, tr, want]
  have fields : ([⟨"n", .int⟩] : List Check.Field).mapM (cx.lay ·.ty) = .ok [.int] := by rfl
  simp only [recorded, Bind.bind, Except.bind, lay, slot, state, fields]
  rw [field_list n (lo+4) value]
  rfl

/-- The ordinary recordings are visible without a mono override or a
coercion request. Later bodies did not overwrite either initializer span. -/
structure Reads (id : Nat) (st : St) : Prop where
  mono : st.monoTy = {}
  names : st.monoRes = {}
  wants : st.wantAt = {}
  monoWants : st.monoWant = {}
  zero : st.tyAt.get? (0,79,80) = some .int
  record : st.tyAt.get? (0,72,82) = some (.def_ id)

theorem recorded_init (x : String) (id eid : Nat) {st : St} (fresh : RecordingStart st)
    (cur : st.cur = 0) : Reads id (lowered id (result x id eid st)) := by
  have law : lawCopy (start x).1 (start x).2 = false := by
    change lawCopy (start "").1 (start "").2 = false
    decide
  constructor
  all_goals
    simp only [lowered, stateSet, actionRefs, resolve, result, compared, permitted,
      after, finish, leaveBody, written, defaulted, used, tagged, bound,
      IntRecord.finish, IntRecord.written, saveType, enterBody, law,
      Bool.false_eq_true, ↓reduceIte, fresh.monoTypes, fresh.monoNames, fresh.expected,
      fresh.monoExpected, cur, init, ident, Std.HashMap.get?_insert, beq_iff_eq, Prod.mk.injEq]
  all_goals simp

theorem Reads.want {id} (h : Reads id cx.st) (p : SSpan) :
    cx.wantAtRec cx.unit p = none := by
  simp [Cx.wantAtRec, h.monoWants, h.wants]

theorem Reads.ty {id} (h : Reads id cx.st) (p : SSpan) :
    cx.tyAtRec cx.unit p = cx.st.tyAt.get? (cx.unit,p.lo,p.hi) := by
  simp [Cx.tyAtRec, h.mono]

theorem return_record (n lo hi : Nat) {e : SExpr} {t : Tm .empty Γ .int}
    (term : tr n .empty Γ cx (Witness.ret lo hi e) = .ok ⟨.int, t⟩) :
    trA (n+1) .empty Γ cx _ (Alg.act .empty .int) (Out.top .int) (Witness.ret lo hi e) =
      .ok (Ta.ret t) := by
  rw [trA.eq_def]
  change (do let v ← tr n .empty Γ cx (Witness.ret lo hi e)
             (Out.top (Φ := .empty) .int).k Γ v) = _
  rw [term]
  rfl

def startCx (st : St) : Cx :=
  { st, unit := 0, key := "S::start", fn := "start", stack := ["start"] }

theorem init_body (n : Nat) {id : Nat} {st : St} {name : String}
    (h : Reads id st) (clear : st.opaqueTys = [])
    (slot : st.types[id]? = some ⟨name, state⟩) :
    trBlockA (n+7) .empty (fun _ => none) (startCx st) _ (Alg.act .empty .int) (Out.top .int) []
      (Witness.ret 72 82 (.mk (.int 0) ⟨79,80⟩)) =
      .ok (Ta.ret (Tm.intLit 0)) := by
  let c := startCx st
  have read : Reads id c.st := h
  have z : c.tyAtRec c.unit ⟨79,80⟩ = some .int := (read.ty _).trans h.zero
  have r : c.tyAtRec c.unit ⟨72,82⟩ = some (.def_ id) := (read.ty _).trans h.record
  rw [trBlockA.eq_def]
  exact return_record (n+5) 72 82 (cx := c) (tr_record (n+1) 72 82 (read.want _) r clear slot
    (tr_zero n (read.want _) z))

theorem init_act {id : Nat} {st : St} {name : String} (x : String)
    (h : Reads id st) (clear : st.opaqueTys = [])
    (slot : st.types[id]? = some ⟨name, state⟩) :
    stepActOf st .int (actionBehavior x).init (fun _ => none) false =
      .ok (Ta.ret (Tm.intLit 0)) := by
  unfold stepActOf stepIn
  generalize f : trBlockA 1000 = block
  have fname : (start x).2.name.text = "start" := rfl
  have fb : (start x).2.body = .mk [] (Witness.ret 72 82 (.mk (.int 0) ⟨79,80⟩)) ⟨70,84⟩ := rfl
  simp only [actionBehavior, Bool.false_eq_true, ↓reduceIte, fname, fb, pure_bind, Steps.act]
  rw [← f]
  exact init_body 993 h clear slot

/-- The two slots and the recordings belong to the very same checker
run. Keep the enum slot for the next action's match. -/
structure ActionInputs (x : String) (id eid : Nat) (last : St) : Prop where
  front : Front.run (graph x) "demo" = .ok last
  effects : last.effects = []
  clear : last.opaqueTys = []
  slot : last.types[id]? = some ⟨"S", state⟩
  enum : last.types[eid]? = some ⟨"E", tags⟩
  reads : Reads id last
  step : Recorded x id eid last

theorem action_inputs {x : String} {src : Source} (v : Valid (graph x) "demo" src) :
    ∃ id eid last, ActionInputs x id eid last := by
  obtain ⟨f, mo, id, eid, st, hf, hm, _, decl, entry, order, slot, _, enum,
    _, _, bodies, queue, _, _, saved, _⟩ := define_callables v
  let last := lowered id (result x id eid st)
  have ready := ready_to_lower v hf hm decl entry order eid
  have pending : last.pending = [] := (lower_frame id _).2.1.trans queue
  have empty : last.refs = {} :=
    (lowered_refs id _).trans ((result_refs x id eid st).trans (declaration_refs v hf hm decl))
  have run : (Check.run false).run (initial (graph x) f mo) = .ok (info, last) := by
    rw [run_to_recursion decl bodies (lower_root ready) pending, StateT.run_bind,
      mark_recursion_empty _ empty]
    rfl
  have effects : last.effects = [] :=
    (lowered_result_effects x id eid st).trans (declaration_effects v hf hm decl)
  obtain ⟨table, opaqueEq⟩ := layout_frame x id eid st
  rw [← table, (source_actions v).1] at slot
  rw [← table] at enum
  exact ⟨id, eid, last, (front_from_run v hf hm run effects).1, effects,
    opaqueEq.trans (declaration_transparent v hf hm decl), slot, enum,
    recorded_init x id eid entry.fresh entry.owner.plain.cur, keep_bodies saved⟩

def InitResult (x : String) (src : Source) : Prop :=
  ∃ id eid last, ActionInputs x id eid last ∧
    setting last "assumptions" = none ∧
    (((setting last "assumptions").map Tr.listOf).getD []).mapM (assumption last) = .ok [] ∧
    stepActOf last .int (src.init.decl, 0, "::".intercalate src.init.path) (fun _ => none) false =
      .ok (Ta.ret (Tm.intLit 0))

theorem init_ok {x : String} {src : Source} (v : Valid (graph x) "demo" src) :
    InitResult x src := by
  obtain ⟨id, eid, last, h⟩ := action_inputs v
  obtain ⟨t, front, es, _⟩ := recorded_behavior v
  obtain rfl := Except.ok.inj (front.symm.trans h.front)
  obtain ⟨absent, empty⟩ := no_assumptions es
  refine ⟨id, eid, _, h, absent, empty, ?_⟩
  rw [(source_actions v).2.1]
  exact init_act x h.reads h.clear h.slot

end Capture

theorem Witness.capture_init :
    ∃ src, Valid (Witness.graph "__s") "demo" src ∧ Capture.InitResult "__s" src := by
  obtain ⟨src, valid⟩ := Witness.capture_valid
  exact ⟨src, valid, Capture.init_ok valid⟩

end Pipeline.Surface.Tr.Fragment
