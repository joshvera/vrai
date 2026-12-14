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
  have flag : logicWith true I 15 ρ (.mk (.path ⟨[x],path⟩) ref) =
      some (flagInfo (Series.flag ⟨x,path,ref⟩) 1) := by
    rw [logicWith]
    simp only [formula,ite_eq_left hit]
  unfold Initializers.finalFlag
  rw [logicWith]
  simp only [flag,Option.bind_eq_bind,Option.bind_some]
  rw [logicWith]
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

end Pipeline.Surface.Tr.Fragment.Sorted
