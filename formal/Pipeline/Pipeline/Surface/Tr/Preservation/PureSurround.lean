import Pipeline.Surface.Tr.Preservation.PureDecl

/-! # Experimental #249, relocating the file around a guarded choice

Arbitrary valid surrounding methods are handled by accepted_file.
When the methods stay in place, a single validity proof suffices
to move the outer declarations, implementation span and owner token.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
open _root_.Surface BlockAt

/-- Compare actual target evaluations via the same source, even at a
failed expansion. The ordered observation includes the disabled arms. -/
theorem FileAgreement.compare {d o h d' o' h' m u z x stmt ps e es w src t t'}
    (a : FileAgreement d o h m u z x stmt ps e es w src t)
    (b : FileAgreement d' o' h' m u z x stmt ps e es w src t') :
    (Pipeline.SafeC t.model.M ↔ Pipeline.SafeC t'.model.M) ∧
    ∀ n, after t.model.M.cfg n t.model.M.next = after t'.model.M.cfg n t'.model.M.next ∧
      t.model.M.evA (targetEnv n) t.model.M.next = t'.model.M.evA (targetEnv n) t'.model.M.next := by
  refine ⟨a.safety.symm.trans b.safety,fun n => ?_⟩
  obtain ⟨_,eq,events⟩ := a.ordered n
  refine ⟨eq.trans (b.ordered.snapshot events).symm,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,agree⟩ := a.accepted
  obtain ⟨ns,rows,_,_⟩ := agree n
  have raw : successors src (row "n" n) = (ns.map (row "n"), (successors src (row "n" n)).2) :=
    Prod.ext rows rfl
  exact (a.outcome raw).trans (b.outcome raw).symm

/-- The surrounding graph, independently of the chosen step. There is
no validity field. Every instantiation must still pass the actual reader. -/
structure FileSites where
  exterior : Outer
  owner : Nat
  methods : Surround

def FileSites.wide : FileSites := ⟨.standard, 42, ScalarDemo.Sites.spread⟩

namespace Returns

/-- Precisely the new file placement checks remain. Validity is part of
the conclusion because acceptance alone does not enforce these spans. -/
theorem move_file_iff {r : Returns} {d : Outer} {o : Nat} {h : Surround} {m : MethodSites}
    {u z : Span} {p : ActionSites} {c q b : Int} {src}
    (v : Valid (r.atFile d o h m u z p c q b) d.selection.key src) (d' : Outer) (o' : Nat) (region : Span) :
    (Valid (r.atFile d' o' {h with extent := region} m u z p c q b) d'.selection.key src ∧
      ∃ t t', FileAgreement d o h m u z p.binder p.stmt p.totals (p.init c)
          (r.arms p q b) (r.writes p) src t ∧
        FileAgreement d' o' {h with extent := region} m u z p.binder p.stmt p.totals (p.init c)
          (r.arms p q b) (r.writes p) src t' ∧
        (Pipeline.SafeC t.model.M ↔ Pipeline.SafeC t'.model.M) ∧
        ∀ n, after t.model.M.cfg n t.model.M.next = after t'.model.M.cfg n t'.model.M.next ∧
          t.model.M.evA (targetEnv n) t.model.M.next = t'.model.M.evA (targetEnv n) t'.model.M.next) ↔
    MethodSites.FitsFile d' h o' region := by
  have move := MethodSites.move_file (d := d) (o := o) (p := h) (m := m) (b := u)
    (ss := [p.binding c]) (e := ChoiceList.anyAt z (r.arms p q b)) v d' o' region
  refine ⟨fun moved => move.mp moved.1,fun fit => ?_⟩
  have v' : Valid (r.atFile d' o' {h with extent := region} m u z p c q b) d'.selection.key src :=
    move.mpr fit
  obtain ⟨t,a⟩ := accepted_file v
  obtain ⟨t',a'⟩ := accepted_file v'
  exact ⟨v',t,t',a,a',a.compare a'⟩

/-- Use the existing scalar surroundings with a final read beyond the
original allowed declaration's start. Both step boundaries touch. -/
def beyond : Returns := {extended with last.hi := 248, sibling := 246}

open ScalarDemo.Sites (across)

def surroundAt (f : FileSites) (m : MethodSites) (c b : Int) : Graph :=
  beyond.atFile f.exterior f.owner f.methods m ⟨73,250⟩ ⟨140,249⟩ near c 1 b

/-- The two offsets share the same geometry and opposite safety results. -/
theorem valid_surround :
    (∃ src, Valid (surroundAt .wide across (-1) 4) "demo" src) ∧
    (∃ src, Valid (surroundAt .wide across 0 4) "demo" src) := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  decide +kernel

/-- Exact window when the implementation touches the struct and spec.
The owner must precede start, including when the choice fails. -/
theorem owner_window (o : Nat) :
    MethodSites.FitsFile ScalarDemo.Sites.extended ScalarDemo.Sites.spread o ⟨14,340⟩ ↔
      14 ≤ o ∧ o ≤ 42 := by
  have placed : ScalarDemo.Sites.extended.placed := by decide +kernel
  simp only [MethodSites.FitsFile,placed,true_and]
  simp [ScalarDemo.Sites.extended,ScalarDemo.Sites.spread] <;> omega

theorem adjacent_overlaps :
    (¬ ∃ src, Valid (surroundAt .wide {across with extent.lo := 63} 0 4) "demo" src) ∧
    (¬ ∃ src, Valid (surroundAt .wide {across with extent.hi := 251} 0 4) "demo" src) := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  decide +kernel

end Returns
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
