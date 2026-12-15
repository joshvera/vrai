import Pipeline.Surface.Tr.FragmentGuardStep
import Pipeline.Surface.Tr.FragmentFuelWitness

/-! # Experimental F0019 / #248, two guarded models outside prior coverage -/

namespace Pipeline.Surface.Tr.Fragment.Witness.FuelCases
open _root_.Surface

def file (late : Bool) := (graph late).files[0]'(by cases late <;> decide)

def item (late : Bool) (i : Fin 4) : Header :=
  (file late).ast.items.flatMap headers |>.get ⟨i.val,by cases late <;> exact i.isLt⟩

theorem coverage (late : Bool) : Guarded.Coverage (graph late) := by
  intro f mem
  change f ∈ [file late] at mem
  obtain rfl := List.mem_singleton.mp mem
  change ∀ h ∈ [item late 0,item late 1,item late 2,item late 3], _
  simp only [List.forall_mem_cons,List.not_mem_nil]
  have old {h} (c : CoveredBody h) : Guarded.Prior h :=
    .inl (.inl (.inl (.inl (.inl ⟨c⟩))))
  exact ⟨.inl (old (.literal Capture.init rfl (sp := ⟨70,84⟩) rfl)),
    .inr ⟨rfl,if late then 7 else 6,by cases late <;> rfl⟩,
    .inl (old (.visit (.predicate rfl (outer := ⟨263,271⟩)
      (e := .mk (.bool true) ⟨265,269⟩) rfl (.lit _ _)))),
    .inl (old (.visit (.predicate rfl (outer := ⟨298,312⟩)
      (e := .mk (.block (.mk [] (negations 302 1) ⟨300,309⟩)) ⟨300,309⟩)
      rfl (.group _ _ (.neg _ (.lit _ _)))))),fun _ bad => bad.elim⟩

theorem outside (late : Bool) : ¬ Guarded.Prior (item late 1) :=
  Guarded.outside (c := negations 128 (if late then 0 else 1))
    (p := ⟨120,120+(if late then 0 else 1)+13⟩)
    (ss := [checkAt 140 0,checkAt 160 (if late then 1 else 0)])
    (e := .mk .selfValue ⟨180,184⟩) (outer := ⟨112,233⟩) rfl rfl

def order (late : Bool) : List Span :=
  if late then [⟨128,132⟩,⟨148,152⟩,⟨169,173⟩,⟨168,173⟩]
  else [⟨129,133⟩,⟨128,133⟩,⟨148,152⟩,⟨168,172⟩]

theorem positions {late ss sp outer ps}
    (body : (item late 1).2.body = .mk ss (.mk .selfValue sp) outer)
    (trace : Guarded.Trace ss ps) : ps = order late ∧ sp = ⟨180,184⟩ := by
  cases late <;> cases body <;>
    cases trace with | cons a _ t =>
    cases t with | cons b _ u =>
    cases u with | cons c _ v =>
    cases v
    cases b
    cases a <;> cases c <;> cases ‹BoolNest _ _› <;> exact ⟨rfl,rfl⟩

end Pipeline.Surface.Tr.Fragment.Witness.FuelCases
