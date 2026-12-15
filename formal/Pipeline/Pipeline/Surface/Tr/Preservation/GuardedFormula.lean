import Pipeline.Surface.Tr.Preservation.GuardedOperands

/-! Experimental F0019. A grouped formula uses the actual reverse write
schedule, including the missing roots on the left of a conjunction. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Builder
open _root_.Surface Mixed

variable {s : Schema} {i d k n : Nat} {key : String} {cx : Cx} {p : Span}
  {e : SExpr} {ps qs : TypeWrites} {xs : LocalWrites}

theorem Site.neg {sp} (input : Site s p (d+1) (.mk (.unary .not e) sp)) :
    Site s p d e := by
  obtain ⟨⟨_,_,_,_,hit⟩,walk,loc⟩ := input
  rw [expr] at hit
  obtain ⟨_,sub,_⟩ := Option.bind_eq_some_iff.mp hit
  exact ⟨⟨_,_,_,_,sub⟩,walk.unary,loc.unary⟩

theorem guard_of_grouped (tree : GroupedFormula e ps qs xs n)
    (input : Site s p d e) (layout : Layout s i cx key)
    (safe : ∀ q, Syntax.Inside p q → bvAt cx q = none)
    (seen : Reads i cx ps ∨ Reads i cx qs)
    (empty : ∀ _ ∈ xs, False) (fuel : 3*n ≤ k) :
    ∃ t, Guard i cx key Γ d k e t := by
  induction tree generalizing d k with
  | lit b sp =>
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt input.visited.pos)
    obtain ⟨k,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    exact ⟨_,.lit sp b⟩
  | test sp cmp left right =>
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt input.visited.pos)
    obtain ⟨k,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
    obtain ⟨a,b⟩ := input.pair
    obtain ⟨sl,sr⟩ := Mixed.separate (List.forall_mem_cons.mp (or_self_iff.mp seen)).2
    obtain ⟨nl,nr⟩ := Mixed.separate empty
    obtain ⟨_,rhs⟩ := number_of_grouped right b layout safe sr nr (k := k) (by omega)
    have vl := safe _ (within a.loc)
    have vr := safe _ (within b.loc)
    rcases cmp with rfl | rfl
    · obtain ⟨_,lhs⟩ := number_of_grouped left a layout safe sl nl (k := k) (by omega)
      exact ⟨_,.lt sp lhs rhs vl vr⟩
    · obtain ⟨_,lhs⟩ := number_of_grouped left a layout safe sl nl (k := k+1) (by omega)
      exact ⟨_,.intEq sp lhs rhs vl vr⟩
  | neg sp _ ih | group sp _ _ ih =>
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt input.visited.pos)
    obtain ⟨k,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
    have saved := (List.forall_mem_cons.mp (or_self_iff.mp seen)).2
    obtain ⟨_,arg⟩ := ih (k := k) (d := d) (by first | exact input.neg | exact input.group)
      (.inl saved) empty (by omega)
    first | exact ⟨_,.neg sp arg⟩ | exact ⟨_,.group sp _ arg⟩
  | equal sp _ _ il ir =>
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt input.visited.pos)
    obtain ⟨k,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
    obtain ⟨a,b⟩ := input.pair
    obtain ⟨sr,sl⟩ := List.forall_mem_append.mp (List.forall_mem_cons.mp (or_self_iff.mp seen)).2
    obtain ⟨nr,nl⟩ := List.forall_mem_append.mp empty
    obtain ⟨_,lhs⟩ := il a (.inl sl) nl (k := k+1) (by omega)
    obtain ⟨_,rhs⟩ := ir b (.inl sr) nr (k := k) (by omega)
    exact ⟨_,.equal sp lhs rhs (safe _ (within a.loc)) (safe _ (within b.loc))⟩
  | conj sp _ _ il ir =>
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt input.visited.pos)
    obtain ⟨k,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
    obtain ⟨a,b⟩ := input.pair
    obtain ⟨sr,sl⟩ := List.forall_mem_append.mp
      (seen.elim (fun x => (List.forall_mem_cons.mp x).2) (fun x => x))
    obtain ⟨nr,nl⟩ := List.forall_mem_append.mp empty
    obtain ⟨_,lhs⟩ := il a (.inr sl) nl (k := k) (by omega)
    obtain ⟨_,rhs⟩ := ir b (.inl sr) nr (k := k) (by omega)
    exact ⟨_,.conj sp lhs rhs (safe _ (within a.loc)) (safe _ (within b.loc))⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Builder
