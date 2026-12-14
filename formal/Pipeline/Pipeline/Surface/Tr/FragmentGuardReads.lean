import Pipeline.Surface.Tr.FragmentGuardTrace

/-! # Experimental F0019 / #248, both recording modes for guarded actions -/

namespace Pipeline.Surface.Tr.Fragment.Guarded
open _root_.Surface _root_.Surface.Check Syntax Variant TypedChain

variable {s : Schema} {h : Header} {ss : List SStmt} {ps : List Span} {p sp : Span}
  {st last : St} {id : Nat} {key : String}

/-- Ordinary writes append in execution order. Synthetic writes only
populate the instance table and leave the ordinary trace untouched. -/
theorem entries (st : St) (key : String) (ps : List Span) :
    let t := saveBools st key ps
    t.cur = st.cur ∧ t.synthetic = st.synthetic ∧ t.units = st.units ∧
    (st.synthetic = false → t.monoTy = st.monoTy) ∧
    t.typed.toList = st.typed.toList ++
      (if st.synthetic then [] else ps.reverse.map (fun q => (st.units[st.cur]!.path,q,.bool))) := by
  induction ps with
  | nil => simp [saveBools]
  | cons q qs ih =>
    rw [show saveBools st key (q :: qs) = saveBool (saveBools st key qs) key q from rfl]
    generalize saveBools st key qs = t at *
    obtain ⟨cur,syn,units,mono,types⟩ := ih
    cases mode : st.synthetic
    · simp [saveBool,saveType,cur,syn,units,mono mode,types,mode]
    · unfold saveBool
      split <;> simp [saveType,cur,syn,units,types,mode]

theorem ordered (st : St) (key : String) (ps : List Span) (sp : Span) (id : Nat) :
    let file := st.units[st.cur]!.path
    (written st key ps sp id).typed.toList = st.typed.toList ++
      (if st.synthetic then [] else ps.map (fun q => (file,q,.bool)) ++ [(file,sp,.def_ id)]) := by
  obtain ⟨cur,syn,units,_,types⟩ := entries st key ps.reverse
  cases mode : st.synthetic <;> simp [written,saveType,cur,syn,units,types,mode]

theorem bool_read (cur : st.cur = 0) (slot : FreshType st (headerKey h) p) (mem : p ∈ ps) :
    Root h p .bool (saveBools st (headerKey h) ps) := by
  induction ps with
  | nil => contradiction
  | cons q qs ih =>
    change Root h p .bool (saveBool (saveBools st (headerKey h) qs) (headerKey h) q)
    by_cases eq : p = q
    · subst q
      have free : BoolSlot st (headerKey h) p :=
        ⟨slot.record,slot.mono,slot.within,.inl (by simp only [slot.span,slot.instanceKey,ite_self])⟩
      have avail := (free.after qs).available
      obtain ⟨unit,syn,_,mono,_⟩ := entries st (headerKey h) qs
      have empty := slot.instanceKey
      rw [cur,Std.HashMap.get?_eq_getElem?] at empty
      intro cx name
      generalize saveBools st (headerKey h) qs = t at *
      cases mode : st.synthetic with
      | false =>
        simp [Cx.tyAtRec,saveBool,saveType,unit,cur,syn,mode,mono mode,name,empty]
      | true =>
        simp only [syn,mode,↓reduceIte,unit,cur,Std.HashMap.get?_eq_getElem?] at avail
        rcases avail with hit | hit <;>
          simp [Cx.tyAtRec,saveBool,saveType,unit,cur,syn,mode,name,hit]
    · have read := ih ((List.mem_cons.mp mem).resolve_left eq)
      unfold saveBool
      split
      · exact read
      intro cx k
      exact ((SameAt.type_other _ eq _ _).typed cx).trans (read cx k)

open Inventory

/-- Besides the final reads, retain the exact state transition at the
visited header and its relation to the model's final recording tables. -/
def Recorded (s : Schema) (h : Header) (ps : List Span) (sp : Span) (last : St) :=
  ∃ id st hs,
    let start := enterBody id h st
    let t := written start (headerKey h) ps sp id
    LoopReady s id (h :: hs) st ∧
    last.names.get? s.state = some (.def_ id) ∧
    (checkBody id h.2).run start = .ok ((),t) ∧
    (∀ ds, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run {leaveBody st t with cur := 0}) ∧
    Positions.BodyAt h {leaveBody st t with cur := 0} last ∧
    Root h sp (.def_ id) last ∧ ∀ q ∈ ps, Root h q .bool last

theorem Trace.advance {outer} (trace : Trace ss ps)
    (kind : h.2.kind = .action) (has : h.2.selfParam.isSome = true)
    (shape : h.2.body = .mk ss (.mk .selfValue sp) outer) :
    Advance s h (After h (Recorded s h ps sp)) := by
  intro id st hs ready _ _ ds
  obtain ⟨placed,_,sig,hit,_⟩ := ready.inputs h (.head _)
  obtain ⟨p,sub,loc⟩ := placed.suffix shape
  obtain ⟨endAt,all⟩ := trace.positions loc
  let start := enterBody id h st
  let t := written start (headerKey h) ps sp id
  let mid := {leaveBody st t with cur := 0}
  have b := ready.scope.plain
  have plain : PlainScope start := ⟨b.cur,b.root,b.subs,b.structs,b.types⟩
  have fresh := fun q (i : Inside p q) => ready.fresh (.head _) (sub.trans i)
  obtain ⟨run,keep,scope,fr⟩ := trace.run (outer := outer) loc plain
    (id := id) (.self has (by simp [start,enterBody,bodyContext,has])) fresh
  have checked : (checkBody id h.2).run start = .ok ((),t) := by
    rw [checkBody,kind,shape]
    exact run
  have wide := keep.widen sub
  obtain ⟨tail,prior⟩ := Deep.suffix wide ready scope
  refine ⟨mid,?_,tail,rfl,keep.typeUnits,prior,⟨keep.names,keep.ctors,keep.consts⟩,?_⟩
  · rw [bodyLoop_cons ready.scope sig hit,checked]
  intro last body stable
  refine ⟨id,st,hs,ready,?_,checked,fun ds => ?_,body,?_,?_⟩
  · change last.names.get? s.state = _
    rw [stable.names]
    change t.names.get? s.state = _
    rw [show t.names = st.names from keep.names,ready.scope.hit]
  · rw [bodyLoop_cons ready.scope sig hit,checked]
  · intro cx name
    refine (body.ty (sub.trans endAt) cx).trans ?_
    change {cx with st := t}.tyAtRec 0 sp = _
    have cur := (entries start (headerKey h) ps.reverse).1.trans plain.cur
    have empty := fr.instanceKey
    rw [cur,Std.HashMap.get?_eq_getElem?] at empty
    unfold t written saveType
    split <;> simp [Cx.tyAtRec,cur,name,empty]
  · intro q mem cx name
    obtain ⟨pos,sep⟩ := all q mem
    have diff : q ≠ sp := by intro eq; subst q; exact (Nat.not_le_of_gt endAt.2.1) sep
    have root := bool_read (h := h) plain.cur (fresh q pos) (List.mem_reverse.mpr mem)
    exact (body.ty (sub.trans pos) cx).trans
      (((SameAt.type_other _ diff (headerKey h) (.def_ id)).typed cx).trans (root cx name))

end Pipeline.Surface.Tr.Fragment.Guarded
