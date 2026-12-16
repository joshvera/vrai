import Pipeline.Surface.Tr.Binders.Visits
import Pipeline.Surface.Tr.Collections.Set

/-! Experimental F0019 / #249. Integer collections use increasing order
with one visit per distinct value. Compute this on the source integers,
then prove the target sort agrees. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Binders
open _root_.Surface TypedTLA Std.Do Collections

private def insert (i : Int) : List Int → List Int
  | [] => [i]
  | j :: js =>
    if i < j then i :: j :: js else if i = j then j :: js else j :: insert i js

def order (xs : List Int) := xs.foldr insert []

private theorem memInsert (x i : Int) (xs : List Int) :
    x ∈ insert i xs ↔ x = i ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insert]
  | cons j js ih =>
    rw [insert]
    split
    · simp
    split
    · subst j; simp
    · simp [ih, or_left_comm]

private theorem increasing (i : Int) {xs : List Int} (h : xs.Pairwise (· < ·)) :
    (insert i xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [insert]
  | cons j js ih =>
    obtain ⟨lt, tail⟩ := List.pairwise_cons.mp h
    rw [insert]
    split
    · refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro x mem
      rcases List.mem_cons.mp mem with rfl | mem
      · assumption
      · exact Int.lt_trans (by assumption) (lt x mem)
    split
    · exact h
    · refine List.pairwise_cons.mpr ⟨?_,ih tail⟩
      intro x mem
      rcases (memInsert x i js).mp mem with rfl | mem
      · omega
      · exact lt x mem

theorem ordered (xs : List Int) :
    sortVals (canonSet (xs.map Val.int)) = (order xs).map Val.int := by
  have asc : (order xs).Pairwise (· < ·) := by
    induction xs with
    | nil => exact .nil
    | cons x _ ih => exact increasing x ih
  have mem (x : Int) : x ∈ order xs ↔ x ∈ xs := by
    clear asc
    induction xs with
    | nil => rfl
    | cons i is ih =>
      change x ∈ insert i (order is) ↔ _
      rw [memInsert, ih, List.mem_cons]
  rw [IR.sortVals_inc (IR.inc_canonSet _)]
  exact IR.canonSet_eq_of (List.pairwise_map.mpr (asc.imp fun h => IR.cmp_int_lt h))
    fun v => by simp only [List.mem_map, mem]

structure Site where
  name : Ident
  pathSpan : Span
  patSpan : Span
  span : Span

def Site.pat (x : Site) : _root_.Surface.Pattern :=
  .mk (.path ⟨[x.name], x.pathSpan⟩) x.patSpan

def Site.binder (x : Site) (dom : _root_.Surface.Domain) : SBinder := ⟨x.pat, dom, x.span⟩

def Site.push (x : Site) (ρ : Locals) (v : Scalar) : Locals :=
  (x.name.text, .scalar v) :: ρ

structure Reads (cx : Cx) (x : Site) : Prop where
  name : x.name.text ≠ "self"
  target : cx.name x.name.text ≠ "self"
  pattern : cx.patTyRec cx.unit x.patSpan = some .int

abbrev Source := Locals → Option (List Int)

/-- Domain proof at the common fuel boundary of trAny and trQuant.
The special maps(d,r) choice has a different translation. -/
structure Ready (s : Schema) (id : Nat) (key : String) (cx : Cx) (Δ : TyEnv)
    (k : Nat) (x : Site) (dom : _root_.Surface.Domain) (t : Tm .empty Δ (.set .int))
    (source : Source) : Prop where
  ordinary : mapsBinder (x.binder dom) = none
  domain : ∀ Q : PostCond (STm .empty Δ × Front.CTy × Bool) (.except String .pure),
    Triple (binderDom (k+4) .empty Δ cx x.pat.sp dom)
      (Q.1 (⟨.set .int, t⟩, .int, false)) Q
  layout : Layout s id (cx.bind x.name.text) key
  visits : ∀ {ρ η}, RelatedEnv key cx ρ η → Visits .int (source ρ) (evalM elabCfg .empty η t.e)
  extend : ∀ {ρ η}, RelatedEnv key cx ρ η → ∀ i : Int,
    RelatedEnv key (cx.bind x.name.text) (x.push ρ (.int i)) (η.extend (cx.name x.name.text) (.int i))

variable {s : Schema} {id k : Nat} {key : String} {cx : Cx} {Δ : TyEnv}

theorem interval {b : Domains.Interval} (h : Domains.Derivation s id key cx Δ k b) :
    Ready s id key cx Δ k ⟨b.name,b.pathSpan,b.patSpan,b.binderSpan⟩ b.domain (b.term Δ)
      (fun _ => some b.values) where
  ordinary := rfl
  domain := h.domain
  layout := h.layout
  visits := by
    intro ρ η _
    obtain ⟨xs, ev, sorted⟩ := h.enumeration η
    rw [ev]
    exact .ok sorted
  extend := h.extend

theorem fromSet {x : Site} {e : SExpr} {t : Tm .empty Δ (.set .int)} {src : Source}
    (layout : Layout s id cx key) (r : Reads cx x)
    (ordinary : mapsBinder (x.binder (.in_ e)) = none)
    (built : Built key cx Δ (k+3) e t src asSet) :
    Ready s id key cx Δ k x (.in_ e) t (fun ρ => (src ρ).map order) where
  ordinary := ordinary
  domain Q := by
    have spec := built.translate
    rw [binderDom.eq_def]
    simp only [Site.pat, _root_.Surface.Pattern.sp, r.pattern]
    mvcgen [spec] <;> exact fun hp => hp
  layout := ⟨layout.fields, ⟨layout.target.plain, layout.target.slot⟩, layout.self⟩
  visits := by
    intro ρ η env
    rw [built.evaluate env]
    cases src ρ with
    | none => exact .error
    | some ns => exact .ok (ordered ns)
  extend env := env.extend r.name r.target

end Pipeline.Surface.Tr.Fragment.Preservation.Binders
