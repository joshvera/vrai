import Pipeline.Surface.Tr.Whole.Records.BodyLimits

/-! F0019, #440. The path to a range in a generated state check.
Foreign structures, opaque handles and types skipped by natNested have
no outgoing edges. Sibling fields receive the same remaining depth. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open Front (CTy)
open BodyLimits (ScanCx ValueVisit bounds eachScan splitRun)

inductive FieldOf (c : ScanCx) : CTy → CTy → Prop where
  | set : FieldOf c (.set t) t
  | seq : FieldOf c (.seq t) t
  | option : FieldOf c (.option t) t
  | key : FieldOf c (.map k v) k
  | value : FieldOf c (.map k v) v
  | tuple (item : t ∈ ts) : FieldOf c (.tuple ts) t
  | field (visible : c.st.opaqueTys.contains i = false)
      (decl : c.st.types[i]? = some ⟨name,.struct fs⟩)
      (localUnit : c.st.typeUnits[i]? = some c.unit)
      (item : f ∈ fs) : FieldOf c (.def_ i) f.ty
  | payload (visible : c.st.opaqueTys.contains i = false)
      (decl : c.st.types[i]? = some ⟨name,.variant cs⟩)
      (ctor : k ∈ cs) (item : f ∈ k.fields) : FieldOf c (.def_ i) f.ty

inductive Path (c : ScanCx) (depth : Nat) (root : CTy) : Nat → CTy → Prop where
  | here : Path c depth root depth root
  | child (parent : Path c depth root (n+1) t) (active : natNested t = false)
      (edge : FieldOf c t u) : Path c depth root n u

variable {c : ScanCx} {visit : ValueVisit} {s : Span} {depth n : Nat} {root t u : CTy}

private theorem members {α : Type} {xs : List α} {f : α → BodyLimits.Result}
    (ok : xs.forM f = .ok ()) : ∀ x ∈ xs, f x = .ok () := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change (f x >>= fun _ => xs.forM f) = .ok () at ok
    obtain ⟨_,head,tail⟩ := splitRun ok
    exact List.forall_mem_cons.mpr ⟨head,ih tail⟩

theorem FieldOf.scanned (edge : FieldOf c t u) (active : natNested t = false)
    (ok : bounds visit c s (n+1) t = .ok ()) : bounds visit c s n u = .ok () := by
  cases edge <;> rw [bounds] at ok <;>
    simp only [active,Bool.false_eq_true,↓reduceIte] at ok <;> try exact ok
  case key => exact (splitRun ok).choose_spec.1
  case value => exact (splitRun ok).choose_spec.2
  case tuple item => exact members ok _ item
  case field visible decl localUnit item =>
    simp only [visible,decl,localUnit,beq_self_eq_true,Bool.false_eq_true,↓reduceIte] at ok
    obtain ⟨_,fields,_⟩ := splitRun ok
    exact eachScan (f := fun f : Check.Field => bounds visit c s n f.ty) fields _ item
  case payload visible decl ctor item =>
    simp only [visible,decl,Bool.false_eq_true,↓reduceIte] at ok
    obtain ⟨_,rows,_⟩ := splitRun ok
    have fields := eachScan (f := fun k : Check.Ctor =>
      forIn k.fields PUnit.unit fun f _ => do
        bounds visit c s n f.ty
        pure (.yield PUnit.unit)) rows _ ctor
    exact eachScan (f := fun f : Check.Field => bounds visit c s n f.ty) fields _ item

theorem Path.scanned (path : Path c depth root n t)
    (ok : bounds visit c s depth root = .ok ()) : bounds visit c s n t = .ok () := by
  induction path with
  | here => exact ok
  | child _ active edge ih => exact edge.scanned active ih

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
