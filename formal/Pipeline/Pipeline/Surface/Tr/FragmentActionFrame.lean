import Pipeline.Surface.Tr.FragmentEarlierWitness

/-! # Experimental F0019 / #248, readings of any selected method after lowering -/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check CoveredBody

variable {s : Schema} {h : Header} {id : Nat} {st last : St}

theorem CoveredBody.type_units (c : CoveredBody h) (id : Nat) (st : St) :
    (c.finish id st).typeUnits = st.typeUnits := by
  cases c with
  | visit v =>
    cases v with
    | @predicate _ _ _ spans _ _ =>
      have saved := congrArg St.typeUnits (saveBools_frame (enterBody id h st) (headerKey h) spans)
      exact saved
    | receiver | parameter =>
      cases syn : lawCopy h.1 h.2 <;>
        simp [finish, RecordingCase.finish, leaveBody, saveType, saveLocal, syn, enterBody]
  | copy r ref _ _ =>
    cases ref <;> cases syn : lawCopy h.1 h.2 <;>
      simp [finish, FieldCopy.finish, FieldCopy.written, FieldCopy.projected, FieldCopy.returned,
        FieldCopy.Base.note, leaveBody, saveType, saveLocal, syn, enterBody]
  | literal | binding | comparison =>
    cases syn : lawCopy h.1 h.2 <;>
      simp [finish, IntRecord.finish, LocalRecord.finish, NamedLt.finish, FieldLt.written,
        LocalRecord.written, IntRecord.written, leaveBody, saveType, saveLocal, syn, enterBody]

theorem covered_units (xs : Covered) (id : Nat) (st : St) :
    (afterCovered id st xs).typeUnits = st.typeUnits := by
  induction xs generalizing st with
  | nil => rfl
  | cons a xs ih => exact (ih _).trans (a.2.type_units id st)

namespace Witness
open Capture

variable {i : ImplItem} {src : Source} {xs : Covered}

def finalState (id : Nat) (st : St) (xs : Covered) : St :=
  lowered id (afterCovered id st xs)

theorem final_units (id : Nat) (st : St) (xs : Covered) :
    (finalState id st xs).typeUnits = st.typeUnits := by
  simp only [finalState, lowered, stateSet, actionRefs, resolve, covered_units]

structure Traversal (i : ImplItem) (src : Source) (xs : Covered) (id : Nat) (st : St) : Prop where
  ready : LoopReady src.layout id (xs.map Sigma.fst) st
  scalar : Scalar src.layout id st
  ordinary : st.synthetic = false
  bodies : Check.defineCallables.run st = .ok ([], afterCovered id st xs)
  front : Front.run (withMethods i) "demo" = .ok (finalState id st xs)
  plain : NamedLt.Plain (finalState id st xs)
  finalScalar : Scalar src.layout id (finalState id st xs)
  slot : (finalState id st xs).types[id]? = some ⟨"S", state⟩
  full : stateless (finalState id st xs) = false
  stateTy : (finalState id st xs).stateTy = some (.def_ id)
  range : typeOkOf (finalState id st xs) (.def_ id) .int 0 = .ok none
  refs : ResolvedRefs (finalState id st xs)
  entries : entriesIn (finalState id st xs) = .ok (expanded, 0)
  acceptEq : accept (withMethods i) "demo" = trFull (finalState id st xs)

theorem traverse (v : Valid (withMethods i) "demo" src) (xs : Covered)
    (order : (fileOf i).ast.items.flatMap headers = xs.map Sigma.fst) :
    ∃ id st, Traversal i src xs id st := by
  have sel := select_methods v
  obtain ⟨file, mo, files, hm, _, defined, calls, st, id, sp, decl, tables,
    declared, specs, _, _, start⟩ := define_consts v
  have fileEq : file = fileOf i := List.singleton_inj.mp files.symm
  subst file
  have ready := recording_start (f := fileOf i) v files start
  rw [order] at ready
  have hit := declared.owner.hit
  rw [declared.names] at hit
  have slot := IntRecord.int_layout v files tables hit sel.fields
  have scalar : Scalar src.layout id st :=
    ⟨⟨"n", sel.fields, by rw [specs.types, declared.types, slot]⟩, start.fresh.fields⟩
  have pass := covered_prefix (s := src.layout) (id := id) (st := st) xs [] (cut := 0)
    (by rw [List.append_nil]; exact ready) scalar start.fresh.synthetic (fun _ _ => Nat.zero_le _) []
  simp only [List.append_nil] at pass
  obtain ⟨loop, done, keep, ordinary⟩ := pass
  have bodies : Check.defineCallables.run st = .ok ([], afterCovered id st xs) := by
    rw [start.traversal, order, loop, bodyLoop_nil _ _ done.pending]
  obtain ⟨_, front, _, finalReady, stateTy, refs, es, acceptEq⟩ :=
    front_after_bodies v hm decl start bodies keep.toStable done.scope.plain.cur ordinary
  have stable : Stable st (finalState id st xs) :=
    keep.toStable.trans (Earlier.lowered (afterCovered id st xs) id (Nat.zero_le _)).toStable
  have plain := stable.plain ⟨declaration_effects v files hm decl,
    declaration_transparent v files hm decl, start.fresh.expected, start.fresh.monoExpected⟩
  have finalSlot := (scalar.transfer stable).slot sel.fields
  rw [sel.state] at finalSlot
  refine ⟨id, st, ready, scalar, start.fresh.synthetic, bodies, front, plain,
    scalar.transfer stable, finalSlot,
    by rw [stateless, finalState, finalReady.entries]; rfl, stateTy,
    type_ok_of (st := finalState id st xs) (id := id) plain.clear finalSlot ?_,
    refs, es, acceptEq⟩
  obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp (scalar.slot sel.fields)
  rw [final_units, declaration_units v files hm decl, Array.getElem?_replicate, ite_eq_left lt]

/-- The actual entry state, plus every recording at the end of this body
as observed on the single result of Front.run. -/
structure Site (s : Schema) (id : Nat) (h : Header) (c : CoveredBody h) (last : St) : Prop where
  visit : ∃ t hs, LoopReady s id (h :: hs) t ∧ Earlier h.2.span.hi (c.finish id t) last

theorem Traversal.site (pass : Traversal i src xs id st) (sel : Selection i src)
    {b name kind} (role : Role i b name kind)
    (order : (fileOf i).ast.items.flatMap headers = xs.map Sigma.fst) :
    ∃ c, Site src.layout id (some i.ty, b.decl) c (finalState id st xs) := by
  let h : Header := (some i.ty, b.decl)
  have mem : h ∈ (fileOf i).ast.items.flatMap headers :=
    List.mem_flatMap.mpr ⟨.impl i, .tail _ (.tail _ (.head _)), List.mem_map_of_mem role.mem⟩
  rw [order] at mem
  obtain ⟨⟨k, c⟩, visit, eq⟩ := List.mem_map.mp mem
  change k = h at eq
  subst k
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem visit
  have ready := pass.ready
  simp only [List.map_append, List.map_cons] at ready
  obtain ⟨_, atH, before, _⟩ := covered_prefix pre (h :: post.map Sigma.fst)
    ready pass.scalar pass.ordinary (cut := 0) (fun _ _ => Nat.zero_le _) []
  have scalar := pass.scalar.transfer before.toStable
  have tail := (c.advance atH scalar []).2
  let t := afterCovered id st pre
  have here := c.keeps id t (atH.inputs h (.head _)).1 (Nat.zero_le _)
  have rest := covered_prefix post [] (cut := h.2.span.hi) (st := c.finish id t)
    (by rw [List.append_nil]; exact tail) (scalar.transfer here.toStable)
    (c.restored id t) (List.pairwise_cons.mp atH.ordered).1 []
  have kept := rest.2.2.1
  have lower := Earlier.lowered (afterCovered id (c.finish id t) post) id (sel.early _ role.mem)
  refine ⟨c, ⟨t, _, atH, ?_⟩⟩
  simp only [finalState, afterCovered, List.foldl_append, List.foldl_cons]
  exact kept.trans lower

theorem Site.definition {c : CoveredBody h} (a : Site s id h c last) :
    last.fnDefs.get? (headerKey h) = some (h.2, 0) := by
  obtain ⟨t, _, ready, keep⟩ := a.visit
  obtain ⟨placed, _, _, _, hit⟩ := ready.inputs h (.head _)
  rw [keep.defs, (c.keeps id t placed (Nat.zero_le _)).defs, hit]

end Witness
end Pipeline.Surface.Tr.Fragment
