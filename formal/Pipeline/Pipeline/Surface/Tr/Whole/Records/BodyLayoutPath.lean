import Pipeline.Surface.Tr.Whole.Records.BodyLimits
import Pipeline.Surface.Tr.Whole.Records.CheckerIndexVisits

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

/-- Every recorded struct has a declaring unit. The generated check
descends into its fields only when that unit is the selected one. -/
theorem Path.structFields {g m i name fs} (path : Path c depth root (n+1) (.def_ i))
    (w : BodyHistory.History g m c.st) (visible : c.st.opaqueTys.contains i = false)
    (decl : c.st.types[i]? = some ⟨name,.struct fs⟩) :
    ∃ u, c.st.typeUnits[i]? = some u ∧ (u = c.unit → ∀ f ∈ fs, Path c depth root n f.ty) := by
  obtain ⟨u,home⟩ := BodyHistory.Index.typeHome w decl
  refine ⟨u,home,?_⟩
  intro localUnit f item
  rw [localUnit] at home
  exact .child path rfl (.field visible decl home item)

/-- Range endpoints retain the unit, specialized recording owner and
annotation scope that were saved with the bound. -/
def endpoint (c : ScanCx) (key : String) (u : Nat) : ScanCx :=
  { c with
    unit := u, key := c.st.boundOwner key
    source := Thunk.mk fun _ => some (c.st.boundContext key) }

theorem Path.positive (path : Path c depth root n t)
    (ok : bounds visit c s depth root = .ok ()) : 0 < n := by
  cases n with
  | zero =>
    have hit := path.scanned ok
    rw [bounds] at hit
    contradiction
  | succ => exact Nat.zero_lt_succ _

/-- Both children of a reached range receive the full bound budget,
including when the range occurs below a map or variant. -/
theorem Path.bound {lo hi key : String} (path : Path c depth root n (.range lo hi))
    (ok : bounds visit c s depth root = .ok ()) (side : key ∈ [lo,hi]) :
    ∃ e u adjust, c.st.boundExprs.get? key = some (e,u,adjust) ∧
      visit (endpoint c key u) (1000-2) e = .ok () := by
  have hit := path.scanned ok
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 (path.positive ok))
  | succ n =>
    rw [bounds] at hit
    let probe (k : String) : Except BodyLimits.Problem (ForInStep PUnit) := do
      let some (e,u,_) := c.st.boundExprs.get? k | BodyLimits.missing c s s!"range bound {k}"
      visit (endpoint c k u) (1000-2) e
      pure (.yield PUnit.unit)
    change (forIn [lo,hi] PUnit.unit (fun k _ => probe k) >>= fun _ => pure ()) = .ok () at hit
    have step {k a} (read : probe k = .ok a) :
        a = .yield PUnit.unit ∧ ∃ e u adjust, c.st.boundExprs.get? k = some (e,u,adjust) ∧
          visit (endpoint c k u) (1000-2) e = .ok () := by
      unfold probe at read
      split at read
      · obtain ⟨_,child,last⟩ := splitRun read
        cases last
        exact ⟨rfl,_,_,_,by assumption,child⟩
      · contradiction
    obtain ⟨_,loop,_⟩ := splitRun hit
    rw [List.forIn_cons] at loop
    obtain ⟨a,left,rest⟩ := splitRun loop
    obtain ⟨rfl,first⟩ := step left
    rcases List.mem_cons.mp side with rfl | last
    · exact first
    obtain rfl := List.mem_singleton.mp last
    dsimp only at rest
    rw [List.forIn_cons] at rest
    obtain ⟨_,right,_⟩ := splitRun rest
    exact (step right).2

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
