import Pipeline.Surface.Tr.FragmentVariantDerive

/-! # Experimental F0019 / #248, lexical classification of comparison operands -/

namespace Pipeline.Surface.Tr.Fragment.Classify
open _root_.Surface LocalTail Sequential Variant
open Inference (Inspect Gap walk)

/-- Source names in lookup order. Only used after the statement scan
proves that the simple lets have integer initializers. -/
def extend (ns : List String) : List SStmt → List String
  | [] => ns
  | .let_ (.mk (.path ⟨[x],_⟩) _) none _ _ :: ss => extend (x.text :: ns) ss
  | _ => ns

variable {s : Schema} {h : Header} {ns : List String} {ss : List SStmt} {e : SExpr}
  {d : Nat} {t : Typed} {label : String} {finish visit : Inspect}

/-- Separate the last inspection from the unchanged initializer scan. -/
theorem terminal (seen : walk visit finish ns ss e = []) :
    finish (extend ns ss) e = [] ∧
    ∀ other : Inspect, other (extend ns ss) e = [] → walk visit other ns ss e = [] := by
  induction ss generalizing ns with
  | nil => exact ⟨seen,fun _ h => h⟩
  | cons st ss ih =>
    generalize eq : st :: ss = all at seen
    unfold walk at seen
    split at seen <;> try contradiction
    rename_i _ x lhs pat val span rest
    cases eq
    obtain ⟨init,tail⟩ := List.append_eq_nil_iff.mp seen
    obtain ⟨hit,change⟩ := ih tail
    exact ⟨hit,fun other ok => List.append_eq_nil_iff.mpr ⟨init,change other ok⟩⟩

theorem endpoint {K n} (chain : Deep.Chain s h d K ns ss n) : ∃ i, K (extend ns ss) i := by
  induction chain with
  | done endpt => exact ⟨_,endpt⟩
  | step _ _ _ ih => exact ih

/-- Recover the actual tail judgment, including its inherited expectation.
The previous costed induction justifies the integer environment, including
repeated names, before any anchor is evaluated. -/
theorem scan_end {want sizes} (placed : Syntax.Placed h.2) (sig : Signature s h)
    (kind : h.2.kind = .fn) (fields : s.fields = [(label,.int)]) (lim : d ≤ 16)
    (run : scanAt d s h.1.isSome (Sequential.locals h ns) false want sizes ss e = some t)
    (seen : walk (Inference.gaps d) finish ns ss e = []) :
    ∃ v, expr s h.1.isSome d (Sequential.locals h (extend ns ss)) false want e = some v ∧
      v.ty = t.ty := by
  obtain ⟨_,chain,_⟩ := Deep.deriveChain (test := (· = t.ty))
    (K := fun ys _ => ∃ v, expr s h.1.isSome d (Sequential.locals h ys) false want e = some v ∧
      v.ty = t.ty) placed sig kind fields lim
    (fun input ty _ => ⟨0,⟨_,input,ty⟩,Nat.zero_le _⟩) run rfl seen
  exact (endpoint chain).choose_spec

theorem constructor_tag {p want ty} (hit : constructor s p want = some ty) :
    ∃ owner, ty = .tag owner := by
  unfold constructor at hit
  split at hit
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit
    obtain ⟨_,_,_,_,rfl⟩ := hit
    exact ⟨_,rfl⟩
  · split at hit
    · dsimp only at hit
      split at hit
      · cases hit; exact ⟨_,rfl⟩
      · obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
        split at rest <;> try contradiction
        cases rest; exact ⟨_,rfl⟩
    · obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
      split at rest <;> try contradiction
      cases rest; exact ⟨_,rfl⟩
  · contradiction

/-- A path in this environment may also name a state parameter. That
possibility is excluded by the equality rule, not by path syntax. -/
theorem path_sort {p sp want ty}
    (hit : resolveValue s (Sequential.locals h ns) p want = some ty) :
    ty ≠ .bool ∧ (ty = .int → Inference.gaps (d+1) ns (.mk (.path p) sp) = []) := by
  unfold resolveValue at hit
  split at hit
  · rename_i x eq
    cases p with
    | mk xs q =>
      change xs = _ at eq
      subst xs
      split at hit
      · rename_i z hx
        cases hit
        constructor
        · intro bad
          subst ty
          obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hx
          have mem : (x.text,SortTy.bool) ∈ Sequential.locals h ns := by rw [eq]; simp
          simp only [Sequential.locals,List.mem_append,List.mem_map] at mem
          rcases mem with ⟨_,_,no⟩ | ⟨_,_,no⟩ <;> cases no
        · intro num
          have present : x.text ∈ ns := (path_iff (s := s) (h := h) (want := want)
            (⟨x,q,sp⟩ : LocalRef) (by simp only [resolveValue,hx]; rfl)).mp num
          simp [Inference.gaps,Inference.children,present]
      · obtain ⟨_,rfl⟩ := constructor_tag hit
        simp
  · obtain ⟨_,rfl⟩ := constructor_tag hit
    simp

/-- Paths and blocks are intentionally allowed to overlap the numeric
syntax. Independent inference determines which proof applies. -/
def side (d : Nat) : Inspect := fun ns e =>
  if (Inference.gaps d ns e).isEmpty then [] else Deep.gaps d ns e

theorem side_iff : side d ns e = [] ↔ Inference.gaps d ns e = [] ∨ Deep.gaps d ns e = [] := by
  simp [side]
  by_cases a : Inference.gaps d ns e = [] <;> simp [a]

theorem path_tail {want} (placed : Syntax.Placed h.2) (sig : Signature s h)
    (kind : h.2.kind = .fn) (fields : s.fields = [(label,.int)]) (lim : d ≤ 16)
    (run : expr s h.1.isSome d (Sequential.locals h ns) false want e = some t)
    (seen : Deep.gaps d ns e = []) :
    t.ty ≠ .bool ∧ (t.ty = .int → Inference.gaps d ns e = []) := by
  induction d generalizing e ns t with
  | zero => contradiction
  | succ d ih =>
    simp only [Deep.gaps] at seen
    split at seen <;> try contradiction
    · rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,hit,rfl⟩ := run
      exact path_sort hit
    · rename_i ss tail outer sp
      rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨v,body,rfl⟩ := run
      obtain ⟨x,ok,ty⟩ := scan_end (t := v) (d := d) (sizes := []) placed sig kind fields
        (by omega) body seen
      obtain ⟨last,change⟩ := terminal seen
      obtain ⟨nb,num⟩ := ih (by omega) ok last
      exact ⟨fun bad => nb (ty.trans bad),fun int => change (Inference.gaps d) (num (ty.trans int))⟩

theorem side_sort {want} (placed : Syntax.Placed h.2) (sig : Signature s h)
    (kind : h.2.kind = .fn) (fields : s.fields = [(label,.int)]) (lim : d ≤ 16)
    (run : expr s h.1.isSome d (Sequential.locals h ns) false want e = some t)
    (seen : side d ns e = []) :
    t.ty ≠ .bool ∧ (t.ty = .int → Inference.gaps d ns e = []) ∧
      (∀ owner, t.ty = .tag owner → Deep.gaps d ns e = []) := by
  rcases side_iff.mp seen with num | deep
  · have ty := ((Inference.source_traces placed sig kind fields d lim).1 run num).1
    simp [ty,num]
  · obtain ⟨nb,int⟩ := path_tail placed sig kind fields lim run deep
    exact ⟨nb,int,fun _ _ => deep⟩

end Pipeline.Surface.Tr.Fragment.Classify
