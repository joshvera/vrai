import Pipeline.Surface.Tr.FragmentEqualityInit

/-! # Experimental F0019 / #248, typed Boolean formulas as final guards -/

namespace Pipeline.Surface.Tr.Fragment.Sorted
open _root_.Surface LocalTail
open Series (Info Parse)
open DualTail (Context)

variable {I : Initializers} {ρ : Context} {e : SExpr} {a : Info}

/-- A block tail is always a direct visit. Keep the flattened trace
inside the Boolean induction until the entire tail has been recognized. -/
def Initializers.finalFlag (I : Initializers) : Parse := fun ρ e =>
  (logicWith true I 16 ρ e).map fun t => {t with flat := ⟨[],[]⟩}

theorem Initializers.finalFlag_sound (run : I.finalFlag ρ e = some a) : Value .flag ρ e a := by
  obtain ⟨u,ok,rfl⟩ := Option.map_eq_some_iff.mp run
  obtain ⟨_,tree,depth⟩ := logicWith_sound ok
  have v := tree.value (a := u) depth
  exact ⟨v.size,v.range,v.run,v.translate⟩

def Initializers.finalScanner (I : Initializers) : Series.Scanner :=
  I.scanWith I.finalFlag (fun _ _ => Initializers.finalFlag_sound (I := I))

/-- The old tail is a path conjoined with a comparison. In particular
its numeric operands still have depth 15 even under the conjunction. -/
theorem Initializers.keep_final (I : Initializers) : Preserves I.finish I.finalFlag := by
  intro ρ e a ok
  unfold Initializers.finish at ok
  split at ok <;> try contradiction
  rename_i x path ref l r sp root
  split at ok <;> try contradiction
  rename_i hit
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
  obtain ⟨_,left,_,right,rfl⟩ := ok
  have flag : logicAt false true I 15 ρ (.mk (.path ⟨[x],path⟩) ref) =
      some (flagInfo (Series.flag ⟨x,path,ref⟩) 1) := by
    rw [logicAt]
    simp only [formula,ite_eq_left hit]
  unfold Initializers.finalFlag logicWith
  rw [logicAt]
  simp only [flag,Option.bind_eq_bind,Option.bind_some]
  rw [logicAt]
  simp only [numericPair,left,right,Option.bind_eq_bind,Option.bind_some,pure]
  rfl

theorem Initializers.final_inspect (ok : I.scanner.inspect e = some a) :
    I.finalScanner.inspect e = some a :=
  inspectWith_of (I := I) (J := I) (fun init => init) I.keep_final ok

theorem Initializers.final_analysis {ss sp w} (ok : I.scanner.analyze sp ss = some w) :
    I.finalScanner.analyze sp ss = some w ∧ I.finalScanner.budget ss = I.scanner.budget ss :=
  analysis_of (F := I.scanner) (G := I.finalScanner) (Initializers.final_inspect (I := I)) ok

theorem Initializers.final_coverage {g : Graph} (old : I.scanner.family.Coverage g) :
    I.finalScanner.family.Coverage g :=
  coverage_of (F := I.scanner) (G := I.finalScanner) (Initializers.final_inspect (I := I)) old

/-- Extend the final expression only. Try the previous syntax once at
the root to keep its exact choice even in an arbitrary input context.
The recursive block case uses the same typed walk as the prefix. -/
def Initializers.scopedFlag (I : Initializers) : Parse := fun ρ e =>
  match I.finalFlag ρ e with
  | some a => some a
  | none => (logicAt true true I 16 ρ e).map fun t => {t with flat := ⟨[],[]⟩}

theorem Initializers.scopedFlag_sound (run : I.scopedFlag ρ e = some a) : Value .flag ρ e a := by
  unfold Initializers.scopedFlag at run
  split at run
  · cases run
    exact Initializers.finalFlag_sound (I := I) (by assumption)
  · obtain ⟨u,ok,rfl⟩ := Option.map_eq_some_iff.mp run
    obtain ⟨_,tree,depth⟩ := logicAt_sound (by decide) ok
    have v := tree.value (a := u) depth
    exact ⟨v.size,v.range,v.run,v.translate⟩

def Initializers.scopedScanner (I : Initializers) : Series.Scanner :=
  I.scanWith I.scopedFlag (fun _ _ => Initializers.scopedFlag_sound (I := I))

theorem Initializers.scoped_inspect (ok : I.finalScanner.inspect e = some a) :
    I.scopedScanner.inspect e = some a := by
  refine inspectWith_of (I := I) (J := I) (l := I.finalFlag) (r := I.scopedFlag)
    (fun init => init) ?_ ok
  intro ρ e a hit
  rw [Initializers.scopedFlag,hit]

theorem Initializers.scoped_analysis {ss sp w} (ok : I.finalScanner.analyze sp ss = some w) :
    I.scopedScanner.analyze sp ss = some w ∧ I.scopedScanner.budget ss = I.finalScanner.budget ss :=
  analysis_of (F := I.finalScanner) (G := I.scopedScanner) (Initializers.scoped_inspect (I := I)) ok

theorem Initializers.scoped_coverage {g : Graph} (old : I.finalScanner.family.Coverage g) :
    I.scopedScanner.family.Coverage g :=
  coverage_of (F := I.finalScanner) (G := I.scopedScanner) (Initializers.scoped_inspect (I := I)) old

end Pipeline.Surface.Tr.Fragment.Sorted
