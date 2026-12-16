import Pipeline.Surface.Tr.Preservation.Recording

/-!
# Experimental #249, from action writes to the final reads

The lists below specify checker writes in reverse execution order.
The type of an action branch is not itself an expression recording.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface _root_.Surface.Check
open Mixed (Reads)

variable {ss : List SStmt} {e : SExpr} {ps : TypeWrites} {id : Nat} {st : St}

/-- All hits and misses in the step, including spans reached before
a sibling. The lookups give priority to synthetic recordings. -/
def Recorded (id : Nat) (st : St) (ps : TypeWrites) : Prop :=
  Reads id (Capture.stepCx st) ps ∧
  ∀ p, Syntax.Inside ⟨89,233⟩ p → (∀ w ∈ ps, p ≠ w.1) →
    (Capture.stepCx st).tyAtRec 0 p = none

/-- Uniform consequence of the exact hits and misses in the action.
Only instantiated at numeric dispatch sites. -/
def Dispatch (st : St) : Prop :=
  ∀ p, Syntax.Inside ⟨89,233⟩ p → bvAt (Capture.stepCx st) p = none

structure Trace (ss : List SStmt) (e : SExpr) (ps : TypeWrites) (xs : LocalWrites := []) : Prop where
  positions : Mixed.Range ⟨89,233⟩ ps
  paths : Mixed.LocalRange ⟨89,233⟩ xs
  run : ∀ {s id st}, Recording.Slots s (stepHeader ss e) id st ps →
    (Check.stepBlock (.mk ss e ⟨112,233⟩) (.def_ id)).run st =
      .ok ((), Mixed.write id (headerKey (stepHeader ss e)) st ps xs)
  form : ∀ {id st}, Reads id (Capture.stepCx st) ps → Dispatch st →
    Mixed.Names (Capture.stepCx st) xs →
    Preservation.Body id "n" (Capture.stepCx st) Γ 16 1000 ss e

theorem strict_trace : Trace [.require strict ⟨119,178⟩] (result 185 1) strictWrites := by
  constructor
  · constructor <;>
      simp [strictWrites, returned, FieldLt.marks, boundary, Mixed.Distinct,
        List.pairwise_cons, Syntax.Inside, Span.mk.injEq]
  · constructor <;> simp
  · exact fun a => Recording.strict_block 99977 a rfl
  · intro id st hits dispatch _
    have record := hits _ (.head _)
    have base := hits (⟨128,132⟩,.state) (by simp [strictWrites,returned,FieldLt.marks,boundary])
    refine .require _ (.lt _ (.field (Δ := Γ) (Witness.ident "n" 133) rfl rfl base) (.lit 0 ?_) ?_ ?_)
      (.ret _ _ rfl record (.lit 1 ?_))
    all_goals apply dispatch; unfold Syntax.Inside; decide

theorem mixed_trace : Trace [] mixed mixedWrites := by
  constructor
  · constructor <;>
      simp [mixedWrites, returned, sumTest, Mixed.Distinct, List.pairwise_cons,
        Syntax.Inside, Span.mk.injEq]
  · constructor <;> simp
  · exact fun a => Recording.mixed_block 99974 a
  · intro id st hits dispatch _
    have first := hits (⟨119,129⟩,.state) (by simp [mixedWrites,returned])
    have second := hits _ (.head _)
    apply Preservation.Body.any
    intro arm mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    case' inl => refine .ret _ _ rfl first (.lit 1 ?_)
    case' inr => refine .block _ _ (.require _
      (.lt _ (.op _ true (.lit 9223372036854775807 ?_) (.lit 1 ?_) ?_ ?_)
        (.lit 0 ?_) ?_ ?_) (.ret _ _ rfl second (.lit 2 ?_)))
    all_goals apply dispatch; unfold Syntax.Inside; decide

private theorem local_units (key : String) (st : St) (xs : LocalWrites) :
    (Mixed.locals key st xs).typeUnits = st.typeUnits := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    change (saveLocal (Mixed.locals key st xs) key w.1 w.2).typeUnits = _
    unfold saveLocal
    split <;> exact ih

theorem Trace.advance {xs} (t : Trace ss e ps xs) {s : Schema} {hs : List Header}
    (ready : LoopReady s id (stepHeader ss e :: hs) st)
    (scalar : CoveredBody.Scalar s id st) (state : s.state = "S")
    (fields : s.fields = [("n",.int)]) (ds : List Check.Diag) :
    let h := stepHeader ss e
    let mid := Mixed.finishParams ps xs id h st
    (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧
      ∀ last, Positions.BodyAt h mid last → Recorded id last ps ∧
        Mixed.Names (Capture.stepCx last) xs ∧
        (NamedLt.Plain last → CoveredBody.Scalar s id last → Dispatch last) := by
  let h := stepHeader ss e
  have p := ready.scope.plain
  have hit := ready.scope.hit
  rw [state] at hit
  have slots : Recording.Slots s h id (enterBody id h st) ps :=
    ⟨⟨⟨scalar.layout,scalar.concrete⟩, fun _ => .self rfl rfl, t.positions.unique,
      fun w mem => ready.fresh (.head _) (t.positions.inside w mem)⟩,
      ⟨p.cur,p.root,p.subs,p.structs,p.types⟩, hit, fields⟩
  refine ⟨?_, Mixed.written_suffix (xs := xs) ready t.positions.inside t.paths.1, rfl,
    (Mixed.frame id (headerKey h) (Mixed.locals (headerKey h) (enterBody id h st) xs) ps).2.2.2.1.trans
      (local_units _ _ _),
    fun _ late => Mixed.written_keeps (h := h) (xs := xs) t.positions.inside t.paths.1
      id st late, fun last body => ?_⟩
  · obtain ⟨_,_,sig,found,_⟩ := ready.inputs h (.head _)
    rw [bodyLoop_cons ready.scope sig found]
    have run : (checkBody id h.2).run (enterBody id h st) =
        .ok ((),Mixed.write id (headerKey h) (enterBody id h st) ps xs) := t.run slots
    rw [run]
    rfl
  · exact ⟨Mixed.written_types (h := h) (xs := xs) t.positions ready body,
      (Mixed.written_names (h := h) (ps := ps) t.paths ready body).1,
      fun plain scalar _ inside =>
        Mixed.written_no_bv (h := h) (xs := xs) t.positions ready body plain scalar inside⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
