import Pipeline.Surface.Tr.Whole.Records.BodySlotVisit

/-! F0019, #440. Project the checker mode out of slot preservation.
An address outside the current unit, with a monomorphic owner, is
inactive both here and in every declaration home. Thus the projection
requires no assumptions on source spans or on the caller's caches. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory.Slots

private theorem inactive (s : St) : ∃ k : Focus, State k s ∧ ¬ k.live := by
  let units := s.cur :: s.monoClash.toList.map (·.2.1)
  let u := units.sum + 1
  have fresh : u ∉ units := by
    have bound (xs : List Nat) (h : u ∈ xs) : u ≤ xs.sum := by
      induction xs with
      | nil => contradiction
      | cons x xs ih =>
        rw [List.sum_cons]
        rcases List.mem_cons.mp h with rfl | h
        · exact Nat.le_add_right _ _
        · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)
    intro h
    exact Nat.not_succ_le_self _ (bound units h)
  let a : Address := ⟨u,some "",⟨0,0⟩,s.monoTy.get? ("",u,0,0),none⟩
  let k : Focus := ⟨a,Mode.ofState s⟩
  refine ⟨k,⟨Tables.inactive _ (fun _ live => by cases live.2),rfl,⟨rfl,?_⟩,Outside.free,
    fun _ eq => by cases eq⟩,
    fun live => fresh (List.mem_cons.mpr (.inl live.1.symm))⟩
  apply Bool.eq_false_iff.mpr
  intro hit
  have mem := Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hit)
  exact fresh (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,mem,rfl⟩))

private theorem ownerOf {α : Type} [Support α] {f : Check.M α} {s t : St} {a}
    (h : ∀ {k : Focus}, ¬ k.live → BodyHistory.Slots.Safe k f)
    (run : f.run s = .ok (a,t)) : t.within = s.within := by
  obtain ⟨k,init,off⟩ := inactive s
  exact ((h off init run).1.within).trans init.within.symm

variable {s t : St} {d : Nat} {ann : Option TypeExpr} {e : Expr} {w : Option Check.Ty}

theorem annotationOwner (run : (ann.mapM (Check.tyAt d)).run s = .ok (w,t)) :
    t.within = s.within :=
  ownerOf (fun off => optMap (x := ann) (fun _ _ => .source fun live => (off live).elim)
    (fun a ha => (step d).tyAt a ha)) run

theorem actionCallOwner {call} (run : (Check.actionCallAt d e).run s = .ok (call,t)) :
    t.within = s.within :=
  ownerOf (fun off => (step d).actionCallAt e (.inr fun live => (off live).elim)) run

theorem stepStmtOwner {stmt} (run : (Check.stepStmtAt d stmt).run s = .ok ((),t)) :
    t.within = s.within :=
  ownerOf (fun off => (step d).stepStmtAt stmt
    (child.stmt (d := d) fun live => (off live).elim)) run

theorem exprBodyOwner {v} (run : (Check.exprBodyAt d e w).run s = .ok (v,t)) :
    t.within = s.within :=
  ownerOf (fun off => (step d).exprBodyAt e w (.inr fun live => (off live).elim)) run

theorem exprOwner {v} (run : (Check.exprAt d e w).run s = .ok (v,t)) :
    t.within = s.within :=
  ownerOf (fun off => (step d).exprAt e w (.inr fun live => (off live).elim)) run

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
