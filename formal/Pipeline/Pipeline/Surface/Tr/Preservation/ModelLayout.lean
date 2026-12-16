import Pipeline.Surface.Tr.Preservation.ModelExtension
import Pipeline.Surface.Tr.Preservation.MixedLayout

/-! Experimental #249. Use the inherited declaration order for source
observations and target values, including boolean and variant fields. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Extension
open _root_.Surface TypedTLA MixedLayout

variable {σ : Kinds} {ks : List String} {cx : Cx} {s : Schema} {id : Nat}

theorem inheritedState (layout : MixedLayout.Layout σ ks s cx id)
    (state : cx.st.stateTy = some (.def_ id)) :
    stateOf cx.st = .ok (.def_ id,shape σ ks) := by
  have lay := layout.lay
  unfold Cx.lay at lay
  unfold stateOf
  simp only [state]
  cases h : Front.lay cx.st Front.layDepth (.def_ id) with
  | none => rw [h] at lay; contradiction
  | some t =>
    rw [h] at lay
    have eq : t = shape σ ks := Except.ok.inj lay
    rw [eq]
    rfl

private theorem scalar {t : Kind} {a b : t.Data} {w : Nat}
    (valid : t.Installed s cx.st w) (eq : t.scalar a = t.scalar b) :
    t.encode a = t.encode b := by
  cases t with
  | int => exact congrArg Val.int (Scalar.int.inj eq)
  | bool => exact congrArg Val.bool (Scalar.bool.inj eq)
  | tag owner j cs =>
    have nd : cs.Nodup := valid.1
    have same : a = b := by
      apply Fin.ext
      apply nd.getElem_inj.mp
      exact (Scalar.tag.inj eq).2
    rw [same]

def columns (layout : MixedLayout.Layout σ ks s cx id) : Packing (Assignment σ) where
  row := rowOf ks
  encode := tuple ks
  consistent := by
    intro a b eq
    apply congrArg tupV
    apply List.map_congr_left
    intro x mem
    apply scalar (layout.valid x mem)
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    have atI := congrArg (fun xs : Record => xs[i]?) eq
    simp only [rowOf,List.getElem?_map,hi,Option.map_some,Option.some.injEq,Prod.mk.injEq] at atI
    exact atI.2

/-- Every inherited column is present at the declared position in the
checker and in the source row. -/
theorem column (layout : MixedLayout.Layout σ ks s cx id) {x : String} (mem : x ∈ ks)
    (a : Assignment σ) :
    ∃ i, (fields σ ks).findIdx? (·.name == x) = some i ∧
      ((columns layout).row a)[i]? = some (x,(σ x).scalar (a x)) ∧
      (values ks a)[i]? = some ((σ x).encode (a x)) := by
  obtain ⟨i,slot,hit⟩ := MixedLayout.index σ mem
  exact ⟨i,slot,by simp [columns,rowOf,hit],by simp [values,hit]⟩

/-- For the fragment evaluator, in the declared layout, the actual Next
relation contains exactly the encoded successors of the winning source
body. The two local proofs concern only the selected declarations. -/
theorem mixed {f : _root_.Surface.File} {m : ModelItem} {ps : Models}
    {q : Settings} {u : Nat} {i n : ResolvedFn} {bi bn : Binding} {x : Checks (shape σ ks)}
    (chain : Chain f m ps) (record : Check.resolveModel f m.name.text = .ok cx.st.model)
    (expansion : Expansion cx.st (compose (m :: ps).reverse) q u)
    (no : cx.st.effects = []) (layout : MixedLayout.Layout σ ks s cx id)
    (state : cx.st.stateTy = some (.def_ id))
    (init : Selected f q cx.st u "init" bi i) (next : Selected f q cx.st u "next" bn n)
    (built : Built cx.st q u i.2.1 (.def_ id) x)
    (first : ∃ a, stepActOf cx.st (shape σ ks) (bi.decl,i.2) (fun _ => none) false = .ok a ∧
      Ordered (columns layout) (run s bi []) (evalActionM elabCfg (fun _ => none) a.a))
    (later : ∃ b, stepActOf cx.st (shape σ ks) (bn.decl,n.2) (Pipeline.Model.selfTy (shape σ ks)) true =
      .ok b ∧ ∀ d : Assignment σ, Ordered (columns layout)
        (run s bn (entry bn.decl (rowOf ks d)))
        (evalActionM elabCfg (Pipeline.Model.env (tuple ks d)) b.a)) :
    ∃ t, trModel cx.st = .ok t ∧ t.S = shape σ ks ∧
      Preserved f q (fragment s) (columns layout) t.M ∧
      ∀ (d : Assignment σ) v, t.M.Next (tuple ks d) v ↔ Reaches (columns layout)
        (observe f q (fragment s) "next" (some (rowOf ks d))) v := by
  obtain ⟨_,_,t,_,_,ok,ty,_,sem⟩ := preserves (p := columns layout) (ev := fragment s)
    chain record expansion no (inheritedState layout state) init next built first later
  exact ⟨t,ok,ty,sem,sem.next⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Extension
