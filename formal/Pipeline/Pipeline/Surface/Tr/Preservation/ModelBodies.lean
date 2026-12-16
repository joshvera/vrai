import Pipeline.Surface.Tr.Preservation.ModelExtension
import Pipeline.Surface.Tr.Preservation.Actions

/-! Experimental #249. Consume the existing singleton body contracts. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Extension
open _root_.Surface TypedTLA

def integer (key : String) : Packing Int where
  row := Preservation.row key
  encode := Val.int
  consistent := by
    intro a b eq
    simp [Preservation.row] at eq
    rw [eq]

/-- `FirstMatch.preserves` gives this next-body premise for the fragment
evaluator. For calls, use `Composition.selected` with the source evaluator
that expands the helpers. Either can use BodyBuilder for the leaves. -/
theorem singleton {f : _root_.Surface.File} {m : ModelItem} {ps : Models}
    {st : Check.St} {q : Settings} {u : Nat} {c : Check.Ty} {x : Checks .int}
    {i n : ResolvedFn} {bi bn : Binding} {key : String} {ev : Eval}
    (chain : Chain f m ps) (record : Check.resolveModel f m.name.text = .ok st.model)
    (expansion : Expansion st (compose (m :: ps).reverse) q u)
    (no : st.effects = []) (state : stateOf st = .ok (c,.int))
    (init : Selected f q st u "init" bi i) (next : Selected f q st u "next" bn n)
    (built : Built st q u i.2.1 c x)
    (first : ∃ a, stepActOf st .int (bi.decl,i.2) (fun _ => none) false = .ok a ∧
      Same key (ev bi none) (evalActionM elabCfg (fun _ => none) a.a))
    (later : ∃ b, stepActOf st .int (bn.decl,n.2) Γ true = .ok b ∧ ∀ j,
      Same key (ev bn (some (row key j))) (evalActionM elabCfg (targetEnv j) b.a)) :
    ∃ t, trModel st = .ok t ∧ t.S = .int ∧ Preserved f q ev (integer key) t.M := by
  obtain ⟨_,_,t,_,_,ok,ty,_,sem⟩ := preserves (p := integer key) (ev := ev)
    chain record expansion no state init next built first later
  exact ⟨t,ok,ty,sem⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Extension
