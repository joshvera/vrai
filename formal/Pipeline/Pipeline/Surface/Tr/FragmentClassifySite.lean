import Pipeline.Surface.Tr.FragmentClassify
import Pipeline.Surface.Tr.FragmentVariantVisit

/-! # Experimental F0019 / #248, recover equality sites without supplied owners -/

namespace Pipeline.Surface.Tr.Fragment.Classify
open _root_.Surface LocalTail Sequential Variant
open Inference (Inspect Gap walk)

/-- Syntax alone. Both sorts of equality use the same inspection. -/
def comparison : Inspect := fun ns e =>
  match e with
  | .mk (.binary .eq l r) _ => side 15 ns l ++ side 15 ns r
  | .mk (.binary .lt l r) _ => Inference.gaps 15 ns l ++ Inference.gaps 15 ns r
  | _ => [.comparison e]

def residual (b : _root_.Surface.Block) : List Gap :=
  match b with
  | .mk ss tail _ => walk (Inference.gaps 16) comparison [] ss tail

def Form (h : Header) : Prop :=
  Nonempty (CoveredBody h) ∨ h.2.kind = .fn ∧ residual h.2.body = []

/-- The independently inferred side determines the tag. Do not report
sites for predicates outside this scan or for actions. -/
def pick (s : Schema) (h : Header) : _root_.Surface.Block → Variant.Site
  | .mk ss (.mk (.binary .eq l r) _) _ =>
    match anchor s h (extend [] ss) 15 l r with
    | some (.tag owner) => some (owner,l,r)
    | _ => none
  | _ => none

def site (s : Schema) (h : Header) : Variant.Site :=
  match h.2.kind with
  | .fn => if (residual h.2.body).isEmpty then pick s h h.2.body else none
  | .action => none

variable {s : Schema} {h : Header} {ns : List String} {e l r : SExpr} {sp : Span}
  {label : String} {t : Typed} {d : Nat}

/-- Unlike a decomposition that forgets which side was inferred first,
retain the exact unselected result as well as both successful runs. -/
theorem eq_inputs {want}
    (run : expr s h.1.isSome (d+1) (Sequential.locals h ns) false want
      (.mk (.binary .eq l r) sp) = some t) :
    ∃ i j wl wr,
      expr s h.1.isSome d (Sequential.locals h ns) false wl l = some i ∧
      expr s h.1.isSome d (Sequential.locals h ns) false wr r = some j ∧
      i.ty = j.ty ∧ i.ty ≠ .state ∧ anchor s h ns d l r = some i.ty := by
  have nonstate {a b out} (ok : binary .eq a b = some out) : a ≠ .state := by
    intro eq
    have same := same_sort ok
    subst a
    subst b
    contradiction
  rw [expr] at run
  dsimp only at run
  unfold anchor rhsFirst
  simp only [show (_root_.Surface.BinaryOp.eq == .eq) = true from rfl,Bool.true_and] at run
  cases dir : needsContext d l && !needsContext d r <;>
    simp only [dir,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,
      Option.bind_eq_some_iff,pure,Option.some.injEq] at run ⊢
  · obtain ⟨i,hi,j,hj,_,rfl,_,ok,rfl⟩ := run
    exact ⟨_,_,_,_,hi,hj,same_sort ok,nonstate ok,by rw [hi]; rfl⟩
  · obtain ⟨j,hj,i,hi,_,rfl,_,ok,rfl⟩ := run
    exact ⟨_,_,_,_,hi,hj,same_sort ok,nonstate ok,by rw [hj,same_sort ok]; rfl⟩

theorem classify_eq {want}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)])
    (run : expr s h.1.isSome 16 (Sequential.locals h ns) false want
      (.mk (.binary .eq l r) sp) = some t)
    (seen : side 15 ns l ++ side 15 ns r = []) :
    (anchor s h ns 15 l r = some .int ∧ Inference.gaps 15 ns l ++ Inference.gaps 15 ns r = []) ∨
    ∃ owner, anchor s h ns 15 l r = some (.tag owner) ∧
      Deep.gaps 15 ns l ++ Deep.gaps 15 ns r = [] := by
  obtain ⟨left,right⟩ := List.append_eq_nil_iff.mp seen
  obtain ⟨i,j,_,_,x,y,same,noState,tag⟩ := eq_inputs run
  obtain ⟨noBool,li,lv⟩ := side_sort placed sig kind fields (by decide) x left
  obtain ⟨_,ri,rv⟩ := side_sort placed sig kind fields (by decide) y right
  cases ty : i.ty with
  | bool => exact (noBool ty).elim
  | state => exact (noState ty).elim
  | int => exact .inl ⟨tag.trans (congrArg some ty),
      List.append_eq_nil_iff.mpr ⟨li ty,ri (same.symm.trans ty)⟩⟩
  | tag owner => exact .inr ⟨owner,tag.trans (congrArg some ty),
      List.append_eq_nil_iff.mpr ⟨lv _ ty,rv _ (same.symm.trans ty)⟩⟩

/-- Recover the previous syntax and anchor obligations after the entire
outer prefix, using the same source inference as the two producers. -/
theorem classify {want ss outer}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)]) (shape : h.2.body = .mk ss e outer)
    (run : scanAt 16 s h.1.isSome (Sequential.locals h []) false want [] ss e = some t)
    (seen : residual h.2.body = []) :
    Deep.SourceCase s h (site s h) := by
  rw [site,kind,seen,shape]
  simp only [List.isEmpty_nil,↓reduceIte]
  rw [shape,residual] at seen
  obtain ⟨v,last,_⟩ := scan_end placed sig kind fields (by decide) run seen
  obtain ⟨ok,change⟩ := terminal seen
  unfold comparison at ok
  split at ok
  · rename_i l r sp
    rcases classify_eq placed sig kind fields last ok with ⟨num,both⟩ | ⟨owner,tag,both⟩
    · rw [pick,num]
      exact .inr ⟨kind,by rw [shape]; exact change Inference.comparison both⟩
    · rw [pick,tag]
      refine ⟨ss,sp,outer,shape,kind,change (Deep.ends s h owner l r) ?_⟩
      simp only [Deep.ends,tag,↓reduceIte,both]
  · exact .inr ⟨kind,by rw [shape]; exact change Inference.comparison ok⟩
  · contradiction

/-- Every previously covered predicate remains covered, including
comparisons whose syntax admits both candidate scans. -/
theorem of_previous {mark} (prior : Deep.SourceCase s h mark) : Form h := by
  rcases mark with _ | ⟨owner,l,r⟩
  · rcases prior with old | ⟨kind,seen⟩
    · exact .inl old
    refine .inr ⟨kind,?_⟩
    cases shape : h.2.body with
    | mk ss e outer =>
      rw [shape,Inference.residual] at seen
      obtain ⟨ok,change⟩ := terminal seen
      apply change comparison
      unfold Inference.comparison at ok
      split at ok
      · obtain ⟨a,b⟩ := List.append_eq_nil_iff.mp ok
        exact List.append_eq_nil_iff.mpr ⟨side_iff.mpr (.inl a),side_iff.mpr (.inl b)⟩
      · exact ok
      · contradiction
  · obtain ⟨ss,sp,outer,shape,kind,seen⟩ := prior
    refine .inr ⟨kind,?_⟩
    rw [shape]
    obtain ⟨ok,change⟩ := terminal seen
    unfold Deep.ends at ok
    split at ok <;> try contradiction
    obtain ⟨a,b⟩ := List.append_eq_nil_iff.mp ok
    exact change comparison (List.append_eq_nil_iff.mpr
      ⟨side_iff.mpr (.inr a),side_iff.mpr (.inr b)⟩)

end Pipeline.Surface.Tr.Fragment.Classify
