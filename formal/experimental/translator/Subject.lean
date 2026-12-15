import Lean.Elab.Command
import Pipeline.Constrained
import Pipeline.Surface.Limits

namespace Pipeline.Witness

open TypedTLA

def clean (M : Model) (tr : List Val) : Bool :=
  M.assumes.all (fun φ => isTrue (M.ev (fun _ => none) φ)) &&
  !(M.evA (fun _ => none) M.init).2 &&
  tr.tail.all (fun s => !(M.evA (Model.env s) M.next).2)

def replayNamedInvC (M : Model) (tr : List Val) (i : Nat) : Bool :=
  clean M tr && isTraceCB M tr &&
    match tr.head?, M.invs[i]? with
    | some s, some φ =>
      match M.ev (Model.env s) φ with
      | .ok (.bool false) => true
      | _ => false
    | _, _ => false

theorem replayNamedInvC_sound {M : Model} {tr : List Val} {i : Nat}
    (h : replayNamedInvC M tr i = true) :
    clean M tr = true ∧ IsTraceC M tr ∧
    (∃ s φ, tr.head? = some s ∧ M.invs[i]? = some φ ∧
      M.ev (Model.env s) φ = .ok (.bool false)) ∧ ¬ SafeC M := by
  simp only [replayNamedInvC, Bool.and_eq_true] at h
  obtain ⟨⟨hc, ht⟩, hf⟩ := h
  refine ⟨hc, isTraceCB_sound ht, ?_⟩
  split at hf
  · next s φ hs hp =>
    split at hf
    · next he =>
      refine ⟨⟨s, φ, hs, hp, he⟩, replayC_refutes (tr := tr) ?_⟩
      have bad : M.invs.all (fun e => isTrue (M.ev (Model.env s) e)) = false := by
        apply Bool.eq_false_iff.2
        intro hall
        have hh := List.all_eq_true.1 hall φ (List.mem_of_getElem? hp)
        rw [he] at hh
        cases hh
      simp [replayC, ht, hs, localCB, bad]
    · cases hf
  · cases hf

end Pipeline.Witness

/- An experimental consumer of the constrained replay API. Traces are newest first.
   The caller binds the invariant index and expression to the requested declaration. -/
namespace ReplayE
open Pipeline Pipeline.Witness TypedTLA

def gates (M : Model) (tr : List Val) : Bool :=
  (M.evA (fun _ => none) M.init).1.all (fun s => (M.stateIn s).isSome) &&
    tr.tail.all fun s =>
      (M.evA (Model.env s) M.next).1.all fun t => (M.inModel s t).isSome

def PrefixOK (M : Model) (tr : List Val) : Prop :=
  (∀ a ∈ M.assumes, M.ev (fun _ => none) a = .ok (.bool true)) ∧
  (M.evA (fun _ => none) M.init).2 = false ∧
  (∀ s ∈ tr.tail, (M.evA (Model.env s) M.next).2 = false) ∧
  (∀ s, M.Init s → M.stateIn s ≠ none) ∧
  (∀ s ∈ tr.tail, ∀ t, M.Next s t → M.inModel s t ≠ none)

theorem prefix_ok {M : Model} {tr : List Val}
    (h : clean M tr = true) (g : gates M tr = true) : PrefixOK M tr := by
  simp only [clean, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', isTrue_iff] at h
  simp only [gates, Bool.and_eq_true, List.all_eq_true, Option.isSome_iff_ne_none] at g
  exact ⟨h.1.1,h.1.2,h.2,g.1,g.2⟩

def excludedB (M : Model) : List Val → Bool
  | [] => false
  | [s] => memB s (M.evA (fun _ => none) M.init).1 && M.stateIn s == some false
  | s :: t :: xs => isTraceCB M (t :: xs) &&
      memB s (M.evA (Model.env t) M.next).1 && M.inModel t s == some false

def Excluded (M : Model) : List Val → Prop
  | [] => False
  | [s] => M.Init s ∧ M.stateIn s = some false
  | s :: t :: xs => IsTraceC M (t :: xs) ∧ M.Next t s ∧ M.inModel t s = some false

theorem excluded_sound {M : Model} {tr : List Val} (h : excludedB M tr = true) :
    Excluded M tr ∧ (SafeC M → ∀ s, tr.head? = some s → M.Holds s) := by
  match tr with
  | [] => cases h
  | [s] =>
    simp only [excludedB, Bool.and_eq_true, beq_iff_eq] at h
    have raw : M.Init s := memB_sound h.1
    exact ⟨⟨raw,h.2⟩,fun safe _ e => by cases e; exact (safe.1.2.2 _ raw).2 h.2⟩
  | s :: t :: xs =>
    simp only [excludedB, Bool.and_eq_true, beq_iff_eq] at h
    have ht := isTraceCB_sound h.1.1
    have raw : M.Next t s := memB_sound h.1.2
    refine ⟨⟨ht,raw,h.2⟩,?_⟩
    intro safe y e
    cases e
    exact ((safe.2 t (isTraceC_reachable ht t rfl)).2.2.2 _ raw).2.1 h.2

def check (M : Model) (tr : List Val) (i : Nat) : Bool :=
  gates M tr && (replayNamedInvC M tr i ||
    (clean M tr && excludedB M tr &&
      match tr.head?, M.invs[i]? with
      | some s, some φ => match M.ev (Model.env s) φ with
        | .ok (.bool false) => true
        | _ => false
      | _, _ => false))

theorem sound {M : Model} {tr : List Val} {i : Nat} (ok : check M tr i = true) :
    PrefixOK M tr ∧ (IsTraceC M tr ∨ Excluded M tr) ∧
    (∃ s φ, tr.head? = some s ∧ M.invs[i]? = some φ ∧
      M.ev (Model.env s) φ = .ok (.bool false)) ∧ ¬ SafeC M := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true] at ok
  obtain ⟨g,ad | ⟨⟨c,x⟩,bad⟩⟩ := ok
  · obtain ⟨h,t,f,u⟩ := replayNamedInvC_sound ad
    exact ⟨prefix_ok h g,.inl t,f,u⟩
  obtain ⟨e,holds⟩ := excluded_sound x
  refine ⟨prefix_ok c g,.inr e,?_⟩
  split at bad
  · rename_i s φ hs hi
    split at bad
    · rename_i hf
      refine ⟨⟨s,φ,hs,hi,hf⟩,fun safe => ?_⟩
      have h := holds safe s hs φ (List.mem_of_getElem? hi)
      rw [hf] at h
      cases h
    · cases bad
  · cases bad

#print axioms prefix_ok
#print axioms excluded_sound
#print axioms sound
end ReplayE

-- A closed TypedTLA term for direct checking with the subject's replay definitions.
-- Kernel.lean attempts definitional equality with the translated model.
namespace ReplayE
open Pipeline TypedTLA

def inv : Expr := .lt (.var "self") (.intLit 2)

def scalarModel : Model :=
  { init := .ret (.intLit 0)
    next := .letAct "step.x" (.add (.add (.var "self") (.intLit 1)) (.intLit 1))
      (.letAct "step.x" (.intLit 2) (.ret (.var "step.x")))
    constraints := [.boolLit true]
    invs := [inv]
    deadlock := true
    cfg := Pipeline.Surface.elabCfg }

theorem fixed :
    scalarModel.GlobalC ∧ scalarModel.LocalC (.int 0) ∧
    PrefixOK scalarModel [.int 2,.int 0] ∧ IsTraceC scalarModel [.int 2,.int 0] ∧
    scalarModel.invs = [inv] ∧ scalarModel.ev (Model.env (.int 2)) inv = .ok (.bool false) ∧
    ¬ SafeC scalarModel := by
  let t : VTree := Tree.ofList [.int 0,.int 2]
  have glob : checkGlobalC scalarModel t = true := by decide +kernel
  have loc : checkAtC scalarModel t (.int 0) = true := by decide +kernel
  have hit : Witness.replayNamedInvC scalarModel [.int 2,.int 0] 0 = true := by decide +kernel
  obtain ⟨clean,tr,_,bad⟩ := Witness.replayNamedInvC_sound hit
  exact ⟨(checkGlobalC_sound glob).1,(checkAtC_sound loc).1,prefix_ok clean (by decide +kernel),
    tr,rfl,rfl,bad⟩

#print axioms fixed
end ReplayE
