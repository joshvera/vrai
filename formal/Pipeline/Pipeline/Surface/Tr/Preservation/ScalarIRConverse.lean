import Pipeline.Surface.Tr.Preservation.ScalarIRWitness

/-! # Experimental #249, completeness of the unary witness scan

A successful indexed replay identifies an admitted source path. Cutting
that path commutes with extending it by later visits. The same earliest
prefix is contained in every replayable named witness on that trace.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
open TypedTLA (Val)
open Pipeline (replayC SafeC)
open Pipeline.Witness (replayNamedInvC)
open Pipeline.Lowering (IRSafe)
open Dump

variable {f : FileSites} {k : Int} {src : Source} {t : TFull} {tr pre : List Val}

namespace Scan

/-- An accepted replay at any index supplies admission, even if the
endpoint fails expansion. All three scans retain its first counterexample
under any later visits. This gives no admission guarantee for the extension. -/
theorem from_replay (v : Valid (requestAt f k) f.exterior.selection.key src)
    (ok : accept (requestAt f k) f.exterior.selection.key = .ok t) {i : Nat}
    (bad : replayNamedInvC t.model.M tr i = true) :
    i = 0 ∧ SourceEnd src tr (fun _ => True) ∧
    (∃ pre, Visit tr pre ∧ sourcePrefixes src pre ∧
      SourceEnd src pre (fun r => predicate src.layout src.invariant r = some false) ∧
      replayNamedInvC t.model.M pre 0 = true ∧
      ∀ newer, scan (newer ++ tr) (fun p => sourceHit src p 0) = some pre ∧
        scan (newer ++ tr) (fun p => replayNamedInvC t.model.M p 0) = some pre ∧
        scan (newer ++ tr) (irHit (Unary.run k)) = some pre) ∧
    ¬ SourceSafe src ∧ ¬ SafeC t.model.M ∧ ¬ IRSafe (Unary.run k) := by
  obtain ⟨u,a,_,_,_,_,_,_,check⟩ := named_iff v
  obtain rfl : t = u := Except.ok.inj (ok.symm.trans a)
  obtain ⟨w,b,_,_,all⟩ := agreement v
  obtain rfl : t = w := Except.ok.inj (ok.symm.trans b)
  obtain ⟨z,d,_,_,_,_,_,sound⟩ := witness v
  obtain rfl : t = z := Except.ok.inj (ok.symm.trans d)
  obtain ⟨init,ls,r,rev,steps,_⟩ := ((check tr i).1.mp bad).2
  have path : SourceEnd src tr (fun _ => True) := ⟨init,ls,r,rev,steps,trivial⟩
  obtain ⟨index,first,pre,eq,ne,⟨prior,fail⟩,⟨before,hit⟩,_⟩ := extract_named v ok bad
  have visit : Visit tr pre := ⟨ne,first,eq⟩
  have found := (all tr).1.trans ((typed_first v ok).mpr ⟨visit,before,hit⟩)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,refutes⟩ := sound tr pre path found
  refine ⟨index,path,⟨pre,visit,prior,fail,hit,?_⟩,refutes⟩
  intro newer
  have extended : Visit (newer ++ tr) pre :=
    ⟨ne,newer ++ first,by rw [List.append_assoc,← eq]⟩
  have typed := (typed_first v ok).mpr ⟨extended,before,hit⟩
  obtain ⟨source,ir,_⟩ := all (newer ++ tr)
  exact ⟨source.trans typed,typed,ir.symm.trans typed⟩

/-- A hit is precisely a replayable segment from reset contained in
every named witness on the supplied list. Compare whole prefixes,
including all repeated visits, even when two bad endpoints coincide. -/
theorem least_replay (v : Valid (requestAt f k) f.exterior.selection.key src)
    (ok : accept (requestAt f k) f.exterior.selection.key = .ok t) :
    scan tr (fun p => sourceHit src p 0) = some pre ↔
      Visit tr pre ∧ (∃ i, replayNamedInvC t.model.M pre i = true) ∧
      ∀ p i, Visit tr p → replayNamedInvC t.model.M p i = true → Visit p pre := by
  constructor
  · intro found
    obtain ⟨u,a,_,_,all⟩ := agreement v
    obtain rfl : t = u := Except.ok.inj (ok.symm.trans a)
    obtain ⟨visit,_,hit⟩ := (typed_first v ok).mp ((all tr).1.symm.trans found)
    refine ⟨visit,⟨0,hit⟩,?_⟩
    rintro p i ⟨_,newer,rfl⟩ bad
    obtain ⟨_,_,⟨q,within,_,_,_,extend⟩,_⟩ := from_replay v ok bad
    obtain rfl := Option.some.inj ((extend newer).1.symm.trans found)
    exact within
  · rintro ⟨⟨_,newer,rfl⟩,⟨i,bad⟩,least⟩
    obtain ⟨_,_,⟨q,⟨ne,rest,eq⟩,_,_,hit,extend⟩,_⟩ := from_replay v ok bad
    have visit : Visit (newer ++ pre) q :=
      ⟨ne,newer ++ rest,by rw [List.append_assoc,← eq]⟩
    obtain ⟨_,extra,back⟩ := least q 0 visit hit
    have left : q <:+ pre := ⟨rest,eq.symm⟩
    have right : pre <:+ q := ⟨extra,back.symm⟩
    exact (extend newer).1.trans (congrArg some (left.eq_of_length_le right.length_le))

/-- Collect all indices and all nonempty chronological prefixes. Existence
agrees with each executable scan. On an admitted path a passing endpoint
can follow a witness, while an expansion-only failure has no such prefix. -/
theorem replay_exists (v : Valid (requestAt f k) f.exterior.selection.key src) :
    ∃ t, accept (requestAt f k) f.exterior.selection.key = .ok t ∧ t.invNames = ["safe"] ∧
      Pipeline.Lowering.checkLowering (Unary.run k) t.model.M = true ∧
      ∀ tr : List Val,
        let m := t.model.M
        let c := Unary.run k
        let found := ∃ p i, Visit tr p ∧ replayNamedInvC m p i = true
        let first := scan tr (fun p => sourceHit src p 0)
        (found ↔ first.isSome) ∧
        (found ↔ (scan tr (fun p => replayNamedInvC m p 0)).isSome) ∧
        (found ↔ (scan tr (irHit c)).isSome) ∧
        (found ↔ ∃ p, Visit tr p ∧ SourceEnd src p
          (fun r => predicate src.layout src.invariant r = some false)) ∧
        (found ↔ ∃ p, Visit tr p ∧ IREnd c p (fun s => c.predicate 1 s = .ok false)) ∧
        (SourceEnd src tr (fun _ => True) →
          (found → replayC m tr = false → ∃ p newer,
            first = some p ∧ tr = newer ++ p ∧ newer ≠ [] ∧ replayC m p = true) ∧
          (¬ found ∧ replayC m tr = true ↔ 1 < k ∧ IREnd c tr (faultAt c))) := by
  obtain ⟨t,ok,label,pass,all⟩ := agreement v
  obtain ⟨u,a,_,_,_,_,_,_,check⟩ := named_iff v
  obtain rfl : t = u := Except.ok.inj (ok.symm.trans a)
  refine ⟨t,ok,label,pass,?_⟩
  intro tr m c found first
  obtain ⟨st,ti,_,_⟩ := all tr
  have existsFirst : found ↔ first.isSome := by
    rw [Option.isSome_iff_exists]
    constructor
    · rintro ⟨p,i,⟨_,newer,rfl⟩,bad⟩
      obtain ⟨_,_,⟨pre,_,_,_,_,extend⟩,_⟩ := from_replay v ok bad
      exact ⟨pre,(extend newer).1⟩
    · rintro ⟨pre,eq⟩
      obtain ⟨visit,⟨i,bad⟩,_⟩ := (least_replay v ok).mp eq
      exact ⟨pre,i,visit,bad⟩
  have typed := existsFirst
  unfold first at typed
  rw [st] at typed
  refine ⟨existsFirst,typed,by rw [← ti]; exact typed,?_,?_,?_⟩
  · constructor
    · rintro ⟨p,i,visit,bad⟩
      exact ⟨p,visit,((check p i).1.mp bad).2⟩
    · rintro ⟨p,visit,h⟩
      exact ⟨p,0,visit,(check p 0).1.mpr ⟨rfl,h⟩⟩
  · constructor
    · rintro ⟨p,i,visit,bad⟩
      exact ⟨p,visit,(named_results v ok p false).2.mp ((check p i).1.mp bad).2⟩
    · rintro ⟨p,visit,h⟩
      exact ⟨p,0,visit,(check p 0).1.mpr ⟨rfl,(named_results v ok p false).2.mpr h⟩⟩
  · intro path
    constructor
    · intro existsBad last
      obtain ⟨p,eq⟩ := Option.isSome_iff_exists.mp (existsFirst.mp existsBad)
      have ordinary := ordinary_first v ok path
      rw [st.symm.trans eq] at ordinary
      obtain ⟨⟨_,newer,cut⟩,hit,_⟩ := (scan_some _).mp ordinary
      refine ⟨p,newer,eq,cut,?_,hit⟩
      rintro rfl
      obtain rfl : tr = p := cut
      exact Bool.false_ne_true (last.symm.trans hit)
    · rw [typed,Option.not_isSome_iff_eq_none]
      exact miss_replay v ok path

end Scan
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
