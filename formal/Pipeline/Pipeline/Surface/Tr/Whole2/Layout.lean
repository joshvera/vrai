import Pipeline.Surface.Tr.Whole2.Model
import Pipeline.Surface.Tr.Preservation.MixedCorrespondence

/-! #379 layouts at the model boundary. Nullary variants, Bool and Int
contribute no implicit range predicate, even below tuple projections. -/

namespace Pipeline.Surface.Tr.Fragment.Whole2
open _root_.Surface TypedTLA
open Preservation MixedLayout

variable {σ : Kinds} {ks : List String} {st : Check.St} {id u : Nat} {s : Schema}

def typeCx (st : Check.St) (u : Nat) : Cx := { st, unit := u, fn := "type_ok" }

private theorem constants {α β : Type} (xs : List α) (v : β) :
    xs.mapM (fun _ => Except.ok (ε := String) v) = .ok (xs.map fun _ => v) := by
  induction xs with
  | nil => rfl
  | cons a as ih => rw [List.mapM_cons,ih]; rfl

private theorem noBound {t : Kind} {w : Nat} (v : SOpen .empty)
    (valid : t.Installed s st w) :
    tyOk (typeCx st u) u 399 t.check v = .ok none := by
  cases t with
  | int | bool => rfl
  | tag o i cs =>
    have hit : (typeCx st u).st.types[i]? = some ⟨o,.variant (ctors cs)⟩ := valid.2.2.2.1
    have clear : (typeCx st u).st.opaqueTys.contains i = false := valid.2.2.2.2.1
    rw [Kind.check,tyOk]
    simp only [natNested,clear,Bool.false_eq_true,↓reduceIte,hit,Cx.payloadTys,Cx.ctors,
      ctors,List.mapM_map,List.map_map,Function.comp_def,List.map_nil,List.mapM_nil,
      List.zipIdx_nil,List.filterMap_nil,Bind.bind,Except.bind,pure,Except.pure]
    simp [constants]

theorem noBounds (l : MixedLayout.Layout σ ks s (typeCx st u) id)
    (unit : st.typeUnits[id]? = some u) :
    typeOkOf st (.def_ id) (shape σ ks) u = .ok none := by
  let cx := typeCx st u
  let v : SOpen .empty := fun _ => Tm.var "self"
  have noneOf (xs : List String) (sub : xs ⊆ ks) (i : Nat) :
      (((fields σ xs).map (·.ty)).zipIdx i).mapM
        (fun (c,j) => tyOk cx u 399 c (fieldS (types σ ks) j v)) =
        .ok (xs.map fun _ => none) := by
    induction xs generalizing i with
    | nil => rfl
    | cons x xs ih =>
      simp only [fields,List.map_cons,List.zipIdx_cons,List.mapM_cons]
      erw [noBound (st := st) (u := u) _ (l.valid x (sub (.head _))),ih (fun _ m => sub (.tail _ m))]
      rfl
  have laid : ((fields σ ks).map (·.ty)).mapM cx.lay = .ok (types σ ks) := by
    rw [List.mapM_map]
    exact l.layout_fields
  have noRange : tyOk cx u 400 (.def_ id) v = .ok none := by
    have home : cx.st.typeUnits[id]? = some u := unit
    rw [tyOk]
    have clear : cx.st.opaqueTys.contains id = false := l.clear
    have slot : cx.st.types[id]? = some ⟨s.state, .struct (fields σ ks)⟩ := l.slot
    simp only [show natNested (.def_ id) = false by rfl,clear,Bool.false_eq_true,↓reduceIte,slot,home,bne_self_eq_false,
      laid,Bind.bind,Except.bind,noneOf ks (fun _ m => m) 0]
    have empty {α : Type} (xs : List String) : xs.filterMap (fun _ => (none : Option α)) = [] := by
      induction xs with
      | nil => rfl
      | cons a as ih => simp [ih]
    simp [empty,pure,Except.pure]
  change (do match ← tyOk cx u 400 (.def_ id) v with
          | some p => return some (← p _)
          | none => return none) = _
  rw [noRange]
  rfl

theorem state (l : MixedLayout.Layout σ ks s (typeCx st u) id)
    (ty : st.stateTy = some (.def_ id)) :
    stateOf st = .ok (.def_ id,shape σ ks) := by
  have h := l.lay
  unfold Cx.lay typeCx at h
  simp only at h
  unfold stateOf
  simp only [ty]
  cases eq : Front.lay st Front.layDepth (.def_ id) <;> rw [eq] at h
  · contradiction
  · cases h; rfl

end Pipeline.Surface.Tr.Fragment.Whole2
