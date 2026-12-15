import Pipeline.Surface.Tr.FragmentFormulaInit

/-! # Experimental F0019 / #248, exact inclusion of the previous mixed route -/

namespace Pipeline.Surface.Tr.Fragment.Sorted
open _root_.Surface LocalTail
open Series (Info Parse)
open DualTail (Context)

def Preserves (old new : Parse) :=
  ∀ {ρ e a}, old ρ e = some a → new ρ e = some a

variable {ρ : Context} {e : SExpr} {a : Info} {ss : List SStmt}

theorem keep_pick {u v : Parse} {pair} (keep : Preserves u v)
    (ok : basic.pick u ρ e = some pair) : formulas.pick v ρ e = some pair := by
  change choose u ρ e = _ at ok
  have map {x : SExpr} (run : (u ρ x).map (Prod.mk DualTail.Kind.num) = some pair) :
      (v ρ x).map (Prod.mk DualTail.Kind.num) = some pair := by
    obtain ⟨_,sub,rfl⟩ := Option.map_eq_some_iff.mp run
    rw [keep sub]
    rfl
  have hit : choose v ρ e = some pair := by
    unfold choose at ok ⊢
    split at ok
    · exact ok
    · split at ok
      · rw [ite_eq_left (by assumption)]
        exact ok
      · rw [ite_eq_right (by assumption)]
        exact map ok
    · exact map ok
  change pickFormula v ρ e = _
  rw [pickFormula,hit]

/-- Lift preservation of individual choices through any statement suffix.
Only the tail parser is independent of the initializer policy. -/
theorem walk_of {I J : Initializers} {u v l r : Parse}
    (step : ∀ {ρ e pair}, I.pick u ρ e = some pair → J.pick v ρ e = some pair)
    (last : Preserves l r)
    (ok : I.walk u l ρ ss e = some a) : J.walk v r ρ ss e = some a := by
  induction ss generalizing ρ a with
  | nil => exact last ok
  | cons st ss ih =>
    simp only [Initializers.walk] at ok ⊢
    split at ok <;> try contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨⟨_,_⟩,init,_,tail,rfl⟩ := ok
    simp only [step init,Option.bind_eq_bind,Option.bind_some,ih tail,pure]

/-- The prefix and final expression policies can be extended separately. -/
theorem inspectWith_of {I J : Initializers} {l r : Parse}
    (step : ∀ {ρ e pair}, I.pick (I.number 16) ρ e = some pair →
      J.pick (J.number 16) ρ e = some pair)
    (last : Preserves l r) (ok : I.inspectWith l e = some a) : J.inspectWith r e = some a := by
  rw [Initializers.inspectWith.eq_def] at ok ⊢
  split at ok <;> try contradiction
  obtain ⟨_,run,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [walk_of (I := I) (J := J) step last run]
  rfl

section
variable {I J : Initializers}
  (step : ∀ {d}, Preserves (I.number d) (J.number d) →
    ∀ {ρ e pair}, I.pick (I.number d) ρ e = some pair → J.pick (J.number d) ρ e = some pair)
include step

theorem number_of (d : Nat) : Preserves (I.number d) (J.number d) := by
  induction d with
  | zero => intro _ _ _ ok; contradiction
  | succ d ih =>
    intro ρ e a ok
    rw [Initializers.number] at ok ⊢
    dsimp only at ok ⊢
    split at ok
    · obtain ⟨_,run,rfl⟩ := Option.map_eq_some_iff.mp ok
      rw [walk_of (step ih) ih run]
      rfl
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
      obtain ⟨_,l,_,r,rfl⟩ := ok
      simp only [ih l,ih r,Option.bind_eq_bind,Option.bind_some,pure]
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
      obtain ⟨_,l,_,r,rfl⟩ := ok
      simp only [ih l,ih r,Option.bind_eq_bind,Option.bind_some,pure]
    · exact ok

theorem finish_of : Preserves I.finish J.finish := by
  intro ρ e a ok
  unfold Initializers.finish at ok ⊢
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
  obtain ⟨_,l,_,r,rfl⟩ := ok
  rw [ite_eq_left (by assumption)]
  simp only [number_of step 15 l,number_of step 15 r,Option.bind_eq_bind,Option.bind_some,pure]

theorem inspect_of (ok : I.scanner.inspect e = some a) : J.scanner.inspect e = some a :=
  inspectWith_of (I := I) (J := J) (step (number_of step 16)) (finish_of step) ok

end

theorem keep_walk {u v l r : Parse} (keep : Preserves u v) (last : Preserves l r)
    (ok : basic.walk u l ρ ss e = some a) : formulas.walk v r ρ ss e = some a := by
  exact walk_of (I := basic) (J := formulas) (keep_pick keep) last ok

theorem keep_number (d : Nat) : Preserves (basic.number d) (formulas.number d) :=
  number_of (fun keep => keep_pick keep) d

theorem keep_finish : Preserves basic.finish formulas.finish :=
  finish_of (fun keep => keep_pick keep)

theorem keep_inspect (ok : scanner.inspect e = some a) : formulas.scanner.inspect e = some a :=
  inspect_of (I := basic) (J := formulas) (fun keep => keep_pick keep) ok

section
variable {F G : Series.Scanner} (keep : ∀ {x b}, F.inspect x = some b → G.inspect x = some b)
include keep

theorem analysis_of {sp : Span} {w : Writes} (ok : F.analyze sp ss = some w) :
    G.analyze sp ss = some w ∧ G.budget ss = F.budget ss := by
  unfold Series.Scanner.budget
  induction ss generalizing w with
  | nil => exact ⟨ok,rfl⟩
  | cons st ss ih =>
    cases st <;> try contradiction
    simp only [Series.Scanner.analyze,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨_,head,_,tail,rfl⟩ := ok
    obtain ⟨run,cost⟩ := ih tail
    refine ⟨?_,?_⟩
    · simp [Series.Scanner.analyze,keep head,run]
    · simp only [Series.Scanner.cost,keep head,head]
      omega

theorem coverage_of {g : Graph} (old : F.family.Coverage g) :
    G.family.Coverage g := by
  intro f mem h atH
  rcases old f mem h atH with prev | ⟨act,ss,sp,outer,body,forms⟩
  · exact .inl prev
  refine .inr ⟨act,ss,sp,outer,body,?_⟩
  intro st inside
  obtain ⟨c,q,a,eq,run⟩ := forms st inside
  exact ⟨c,q,a,eq,keep run⟩

end

theorem keep_analysis {sp : Span} {w : Writes} (ok : scanner.analyze sp ss = some w) :
    formulas.scanner.analyze sp ss = some w ∧ formulas.scanner.budget ss = scanner.budget ss :=
  analysis_of (F := scanner) (G := formulas.scanner) keep_inspect ok

theorem keep_coverage {g : Graph} (old : scanner.family.Coverage g) :
    formulas.scanner.family.Coverage g :=
  coverage_of (F := scanner) (G := formulas.scanner) keep_inspect old

end Pipeline.Surface.Tr.Fragment.Sorted
