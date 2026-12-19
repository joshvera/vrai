import Pipeline.Surface.Tr.FragmentInit

/-! # Experimental F0019 / #248, translation of the capture step -/

namespace Pipeline.Surface.Tr.Fragment
namespace Capture
open _root_.Surface _root_.Surface.Check Witness TypedTLA

def stepCx (st : St) : Cx :=
  Cx.forCall st 0 "S::step" "step" (self := some "self")

def localCx (x : String) (st : St) : Cx := (stepCx st).bind x

def localEnv (x : String) : TyEnv :=
  (Pipeline.Model.selfTy .int).extend ("step." ++ x) .int

def armEnv (x : String) : TyEnv := (localEnv x).extend "$s" (.sum .bool .bool)

variable {x : String} {id eid : Nat} {st : St}

/-- An independently well-formed binder cannot name the match temporary. -/
theorem apart_match {src} (v : Valid (graph x) "demo" src) : x ≠ "$s" := by
  intro eq
  subst x
  exact (by decide +kernel : ¬ wellFormed (graph "$s")) v.2.1

theorem arm_lookup (apart : x ≠ "$s") : armEnv x ("step." ++ x) = some .int := by
  -- Keep this concrete witness free of Classical.choice. The general
  -- separation lemma uses String.toList_append, which depends on it.
  have ne : "step." ++ x ≠ "$s" := by
    intro h
    have size := congrArg String.utf8ByteSize h
    rw [String.utf8ByteSize_append] at size
    change 5 + x.utf8ByteSize = 2 at size
    rw [Nat.add_comm] at size
    cases size
  simp [armEnv, localEnv, TyEnv.extend, ne]

def localTerm (x : String) (apart : x ≠ "$s") : Tm .empty (armEnv x) .int :=
  ⟨.var ("step." ++ x), .var (arm_lookup apart)⟩

theorem tr_local (n : Nat) (h : ActionInputs x id eid st) (apart : x ≠ "$s") :
    tr (n+2) .empty (armEnv x) (localCx x st) (ref x 182) =
      .ok ⟨.int, localTerm x apart⟩ := by
  let c := localCx x st
  have read : Reads id c.st := h.reads
  have res : c.res (ident x 182).span = .ok (.local_ x) := by
    have atRes : c.resAtRec c.unit (ident x 182).span = some (.local_ x) := by
      simp [Cx.resAtRec, read.names]
      exact h.step.2.2.2.2.1
    rw [Cx.res, atRes]
    rfl
  have v : Tm.var (Φ := .empty) (Γ := armEnv x) ("step." ++ x) =
      .ok ⟨.int, localTerm x apart⟩ := by
    unfold Tm.var
    split <;> rename_i he <;> rw [arm_lookup apart] at he
    · cases he; rfl
    · contradiction
  rw [ref, tr, read.want]
  simp only [path, trPath, Bind.bind, Except.bind]
  rw [res]
  dsimp only
  simp only [localCx, Cx.bind, Cx.bindVar, List.lookup, beq_self_eq_true]
  exact v

theorem tr_fallback (n : Nat) (h : ActionInputs x id eid st) :
    trA (n+6) .empty (armEnv x) (localCx x st) _ (Alg.act .empty .int) (Out.top .int)
      fallback.term = .ok (Ta.ret (Tm.intLit 0)) := by
  let c := localCx x st
  have read : Reads id c.st := h.reads
  obtain ⟨_, _, _, _, _, _, _, zero, outer, _⟩ := h.step
  have z : c.tyAtRec c.unit ⟨213,214⟩ = some .int :=
    (read.ty _).trans zero
  have r : c.tyAtRec c.unit ⟨206,216⟩ = some (.def_ id) :=
    (read.ty _).trans outer
  exact return_record (n+5) 206 216 (cx := c) (tr_record (n+1) 206 216 (read.want _) r
    h.clear h.slot (tr_zero n (read.want _) z))

theorem tr_copy (n : Nat) (h : ActionInputs x id eid st) (apart : x ≠ "$s") :
    trA (n+7) .empty (armEnv x) (localCx x st) _ (Alg.act .empty .int) (Out.top .int)
      (copy x).term = .ok (Ta.ret (localTerm x apart)) := by
  let c := localCx x st
  have read : Reads id c.st := h.reads
  obtain ⟨_, _, _, _, _, _, outer, _⟩ := h.step
  have r : c.tyAtRec c.unit ⟨175,187⟩ = some (.def_ id) :=
    (read.ty _).trans outer
  exact return_record (n+6) 175 187 (cx := c) (tr_record (n+2) 175 187 (read.want _) r
    h.clear h.slot (tr_local n h apart))

def tagTerm (x : String) : Tm .empty (localEnv x) (.sum .bool .bool) :=
  Tm.inl .bool (Tm.boolLit false)

theorem tag_payloads (h : ActionInputs x id eid st) :
    (localCx x st).payloadTys (.def_ eid) = .ok [.bool, .bool] ∧
    (localCx x st).ctorInfo (.def_ eid) = .ok [("A", []), ("B", [])] := by
  have slot : (localCx x st).st.types[eid]? = some ⟨"E", tags⟩ := h.enum
  simp only [Cx.payloadTys, Cx.ctors, Cx.ctorInfo, slot, tags]
  constructor <;> rfl

theorem tr_tag (n : Nat) (h : ActionInputs x id eid st) :
    tr (n+2) .empty (localEnv x) (localCx x st) (ref "A" 154) =
      .ok ⟨.sum .bool .bool, tagTerm x⟩ := by
  let c := localCx x st
  have read : Reads id c.st := h.reads
  have res : c.res (ident "A" 154).span = .ok (.ctor (.def_ eid) 0) := by
    have atRes : c.resAtRec c.unit (ident "A" 154).span = some (.ctor (.def_ eid) 0) := by
      simp [Cx.resAtRec, read.names]
      exact h.step.2.2.2.1
    rw [Cx.res, atRes]
    rfl
  rw [ref, tr, read.want]
  simp only [path, trPath, Bind.bind, Except.bind]
  rw [res]
  dsimp only
  rw [(tag_payloads h).1]
  rfl

def arms (x : String) : List _root_.Surface.Arm :=
  [.mk (.mk (.path (path "A" 170)) ⟨170,171⟩) (copy x).term ⟨170,187⟩,
   .mk (.mk .wild ⟨201,202⟩) fallback.term ⟨201,216⟩]

theorem match_action (n : Nat) (h : ActionInputs x id eid st) (apart : x ≠ "$s") :
    ∃ a, trMatchA (n+8) .empty (localEnv x) (localCx x st) _ (Alg.act .empty .int)
      (Out.top .int) (ref "A" 154) (arms x) = .ok a := by
  let c := localCx x st
  have read : Reads id c.st := h.reads
  have check : c.checkTy (ref "A" 154).sp = .ok (.def_ eid) := by
    have recorded : c.tyAtRec c.unit (ref "A" 154).sp = some (.def_ eid) :=
      (read.ty _).trans h.step.2.2.1
    rw [Cx.checkTy, recorded]
    rfl
  obtain ⟨pts, cs⟩ := tag_payloads h
  have known : flatNames (localCx x st) (.def_ eid) (arms x) = true := by
    simp only [flatNames,arms,List.all_cons,flatPattern,Cx.flatCtor,Cx.lookupCtor,cs] <;> rfl
  rw [trMatchA, check]
  simp only [Bind.bind, Except.bind, tr_tag (n+5) h, cs, known, pts, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  simp only [Bind.bind, Except.bind, List.zipIdx_cons, List.zipIdx_nil,
    List.mapM_cons, List.mapM_nil, arms, ctorArm, List.findSome?_cons, patBinds, path, ident,
    beq_self_eq_true, List.getLast?_singleton, Option.map_some, List.isEmpty_nil,
    show (some "A" == some "B") = false by decide, Bool.false_eq_true, Option.map_none,
    ↓reduceIte, pure, Except.pure]
  erw [tr_copy n h apart, tr_fallback (n+1) h]
  exact ⟨_, rfl⟩

def selfTerm : Tm .empty (Pipeline.Model.selfTy .int) .int :=
  ⟨.var "self", .var rfl⟩

theorem tr_projection (n : Nat) (h : ActionInputs x id eid st) :
    tr (n+3) .empty (Pipeline.Model.selfTy .int) (stepCx st) (field 132) =
      .ok ⟨.int, selfTerm⟩ := by
  let c := stepCx st
  have read : Reads id c.st := h.reads
  have base : trAt (n+2) .empty (Pipeline.Model.selfTy .int) c .int
      (.mk .selfValue ⟨132,136⟩) = .ok selfTerm := by
    rw [trAt.eq_def]
    change (do let v ← tr (n+1) .empty (Pipeline.Model.selfTy .int) c (.mk .selfValue ⟨132,136⟩)
               v.at .int "an expression") = _
    rw [tr, read.want]
    rfl
  have recorded : c.checkTy ⟨132,136⟩ = .ok (.def_ id) := by
    have ty : c.tyAtRec c.unit ⟨132,136⟩ = some (.def_ id) := (read.ty _).trans h.step.1
    rw [Cx.checkTy, ty]
    rfl
  have fields : c.structFields (.def_ id) = .ok [⟨"n", .int⟩] := by
    rw [Cx.structFields, show c.st.types[id]? = _ from h.slot]
    rfl
  have plain : readsHandler c (.def_ id) = .ok () := by
    rw [readsHandler, show c.st.opaqueTys = [] from h.clear]
    rfl
  have laid : ([⟨"n", .int⟩] : List Check.Field).mapM (c.lay ·.ty) = .ok [.int] := by rfl
  rw [field, tr, read.want]
  change (do
    let t ← c.checkTy ⟨132,136⟩
    readsHandler c t
    let fs ← c.structFields t
    let ts ← fs.mapM (c.lay ·.ty)
    match fs.findIdx? (·.name == "n") with
    | some i => Tm.field ts i (← trAt (n+2) .empty (Pipeline.Model.selfTy .int) c
        (Front.tupTy ts) (.mk .selfValue ⟨132,136⟩))
    | none => _ : E _) = _
  simp only [recorded, Bind.bind, Except.bind, plain, fields, laid]
  erw [base]
  rfl

def binding (x : String) : SStmt :=
  .let_ (.mk (.path (path x 126)) ⟨126,129⟩) none (field 132) ⟨122,139⟩

theorem step_body (n : Nat) (h : ActionInputs x id eid st) (apart : x ≠ "$s") :
    ∃ a, trBlockA (n+12) .empty (Pipeline.Model.selfTy .int) (stepCx st) _
      (Alg.act .empty .int) (Out.top .int) [binding x] (choice x) = .ok a := by
  obtain ⟨a, matched⟩ := match_action n h apart
  have tail : trBlockA (n+10) .empty (localEnv x) (localCx x st) _ (Alg.act .empty .int)
      (Out.top .int) [] (choice x) = .ok a := by
    rw [trBlockA.eq_def]
    change trA (n+9) .empty (localEnv x) (localCx x st) _ (Alg.act .empty .int)
      (Out.top .int) (.mk (.match_ (ref "A" 154) (arms x)) ⟨148,227⟩) = _
    rw [trA]
    exact matched
  have projection : trLetValue (n+10) .empty (Pipeline.Model.selfTy .int) (stepCx st) none
      (field 132) = .ok ⟨.int, selfTerm⟩ := by
    rw [trLetValue.eq_def]
    exact tr_projection (n+6) h
  have ordinary : calledAction (stepCx st) (field 132) = none := rfl
  rw [trBlockA.eq_def]
  change ∃ a, trLet (n+11) .empty (Pipeline.Model.selfTy .int) (stepCx st) _
    (Alg.act .empty .int) (Out.top .int) [binding x] (choice x) = .ok a
  rw [trLet.eq_def]
  simp only [binding, ordinary, projection, Bind.bind, Except.bind, path, ident]
  erw [tail]
  exact ⟨_, rfl⟩

theorem step_act (h : ActionInputs x id eid st) (apart : x ≠ "$s") :
    ∃ a, stepActOf st .int (actionBehavior x).next (Pipeline.Model.selfTy .int) true = .ok a := by
  unfold stepActOf stepIn
  generalize f : trBlockA 1000 = block
  have fname : (Witness.step x).name.text = "step" := rfl
  have fb : (Witness.step x).body = .mk [binding x] (choice x) ⟨112,233⟩ := rfl
  have receiver : Cx.checkedState
      (Cx.forCall st 0 "S::step" "step") (Witness.step x) =
      .ok (stepCx st) := by
    simp only [Cx.checkedState, h.effects]
    rfl
  simp only [actionBehavior, ↓reduceIte, fname, fb, receiver, Bind.bind, Except.bind, Steps.act]
  rw [← f]
  exact step_body 988 h apart

/-- Both production translations use the source-selected declarations
in the one checked state. The typed initializer returns integer zero. -/
def StepResult (x : String) (src : Source) : Prop :=
  ∃ last next, Front.run (graph x) "demo" = .ok last ∧
    setting last "assumptions" = none ∧
    (((setting last "assumptions").map Tr.listOf).getD []).mapM (assumption last) = .ok [] ∧
    stepActOf last .int (src.init.decl, 0, "::".intercalate src.init.path) (fun _ => none) false =
      .ok (Ta.ret (Tm.intLit 0)) ∧
    stepActOf last .int (src.next.decl, 0, "::".intercalate src.next.path)
      (Pipeline.Model.selfTy .int) true = .ok next

theorem steps_ok {src} (v : Valid (graph x) "demo" src) : StepResult x src := by
  obtain ⟨_, _, last, h, absent, empty, first⟩ := init_ok v
  obtain ⟨next, run⟩ := step_act h (apart_match v)
  refine ⟨last, next, h.front, absent, empty, first, ?_⟩
  rw [(source_actions v).2.2]
  exact run

end Capture

theorem Witness.capture_steps :
    ∃ src, Valid (Witness.graph "__s") "demo" src ∧ Capture.StepResult "__s" src := by
  obtain ⟨src, valid⟩ := Witness.capture_valid
  exact ⟨src, valid, Capture.steps_ok valid⟩

end Pipeline.Surface.Tr.Fragment
