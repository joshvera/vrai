import Pipeline.Surface.Tr.Preservation.GuardedRegroup

/-! # Experimental F0019 / #249, reuse of guarded regroupings at greater depth -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive
open TypedTLA Reuse FiniteEdits

namespace GuardedRegroup

/-- Extra depth reaches the test, children and trailing siblings.
A group still consumes one level and a guarded choice consumes two. -/
theorem Forest.mono {d D xs ys} (f : Forest d xs ys) (room : d ≤ D) : Forest D xs ys := by
  induction f generalizing D with
  | nil => exact .nil
  | leaf ready _ ih =>
    obtain ⟨lo,hi,a,code,need⟩ := ready
    exact .leaf ⟨lo,hi,a,code,Nat.le_trans need room⟩ (ih room)
  | guard p r b need _ _ children siblings =>
    obtain ⟨k,rfl⟩ : ∃ k, D = k+2 := ⟨D-2,by omega⟩
    exact .guard (d := k) p r b (by omega) (children (by omega)) (siblings room)
  | group _ _ inside siblings =>
    obtain ⟨k,rfl⟩ : ∃ k, D = k+1 := ⟨D-1,by omega⟩
    exact .group (d := k) (inside (by omega)) (siblings room)

/-- The typed grouping is independent of source depth. -/
theorem Grouped.mono {d D base z} (g : Grouped d base z) (room : d ≤ D) :
    Grouped D base z :=
  ⟨g.1.mono room,g.2⟩

/-- Compare the same edit at two depths through the original forest
evaluated at the larger depth. This keeps both ordered lists and flags. -/
theorem Grouped.observe_mono {d D base z} (g : Grouped d base z) (room : d ≤ D)
    (s : Schema) (cfg : Cfg) (n : Int) :
    observe s cfg D n z = observe s cfg d n z := by
  rw [(g.mono room).observe_eq s cfg n]
  refine Prod.ext ?_ (g.2.run cfg n)
  simpa [observe,segment,combine] using g.1.tail s n room []

end GuardedRegroup

/-- A discrepancy at depth k rules out every witness up to k. -/
theorem GuardedRegroup.Forest.lower_bound {d k xs ys} {s : Schema} {n : Int}
    (f : GuardedRegroup.Forest d xs ys)
    (diff : segment s n xs k ≠ segment s n ys k) : k < d := by
  apply Nat.lt_of_not_le
  intro short
  have lifted := f.mono short
  apply diff
  simpa [segment,combine] using lifted.tail s n (Nat.le_refl k) []

namespace NestedExample
open GuardedRegroup
open SpockIR (i64min i64max)

/-- The wrapped literal return has enough depth at five, but the
comparison does not. The disabled guard becomes an error there. -/
theorem test_boundary (d : Nat) :
    GuardedRegroup.Forest d light [choice light] ↔ 6 ≤ d := by
  constructor
  · intro f
    obtain ⟨src,_,off,err,_⟩ := depth_controls .demo
    exact f.lower_bound (s := src.layout) (n := 0) (k := 5) (by simp [off,err])
  · intro room
    have original : GuardedRegroup.Forest 5 light light :=
      .guard (d := 3) 115 225 (.add 1 1) (by decide)
        (.leaf (Regroup.literal 158 7 (by decide)) .nil) .nil
    exact original.wrap.mono room

/-- At seven the grouped shifts lose all three ordered rows and set
the error flag. At eight the actual last edit already fits. -/
theorem child_boundary (d : Nat) :
    GuardedRegroup.Forest d steps [choice [inside]] ↔ 8 ≤ d := by
  constructor
  · intro f
    obtain ⟨src,_,_,_,_,rows,err,_⟩ := depth_controls .demo
    exact f.lower_bound (s := src.layout) (n := -1) (k := 7) (by simp [rows,err])
  · intro room
    obtain ⟨_,_,_,test,bs,_⟩ := control .demo
    have last := grouped_guard test bs (Nat.le_refl 8)
      ([choice [inside]],[.any [.req test (.any bs)]]) (by simp [changes])
    exact last.1.mono room

/-- Compute the original source at eight. Lift that same grouping
certificate to fifteen and recover the target from the accepted guard.
The slice, children and surrounding path are fixed throughout. -/
theorem reuse_eight (req : InputFile := .demo) :
    ∃ src t as test bs, Valid (nestedFor req) req.key src ∧ accept (nestedFor req) req.key = .ok t ∧
      t.model.M.next = .any as ∧ as[0]? = some (.req test (.any bs)) ∧
      let base : Site := (steps,[.req test (.any bs)])
      let zs := changes test bs
      let see := observe src.layout t.model.M.cfg
      (∀ n, FiniteEdits.Stable (see 15 n) base zs) ∧
      ¬ FiniteEdits.Stable (see 7 (-1)) base zs ∧
      ∀ z ∈ base :: zs, Grouped 8 base z ∧ Grouped 15 base z ∧
        (∀ n, see 15 n z = see 8 n z) ∧
        see 15 (-1) z = (([-2,-3,-2].map (row "n"),false),([.int (-2),.int (-3),.int (-2)],false)) ∧
        see 15 0 z = (([],false),([],false)) ∧ see 15 i64max z = (([],true),([],true)) ∧
        see 15 (i64min+1) z = (([i64min,i64min].map (row "n"),true),([.int i64min,.int i64min],true)) := by
  obtain ⟨src,t,as,test,bs,v,ok,next,slot,g,_⟩ := control req
  let base : Site := (steps,[.req test (.any bs)])
  let see := observe src.layout t.model.M.cfg
  have eight := grouped_guard test bs (Nat.le_refl 8)
  have room : 8 ≤ 15 := by decide
  have lifted : ∀ z ∈ base :: changes test bs, Grouped 15 base z :=
    fun z hz => (eight z hz).mono room
  have hits : (bounded (nestedFor req) req.key).map (fun s =>
      [segment s.layout (-1) steps 8,segment s.layout 0 steps 8,
       segment s.layout i64max steps 8,segment s.layout (i64min+1) steps 8]) =
      some [([-2,-3,-2].map (row "n"),false),([],false),([],true),
        ([i64min,i64min].map (row "n"),true)] := by
    rw [nestedFor,bounded_at]
    decide +kernel
  rw [bounded_iff.mpr v,Option.map_some] at hits
  simp only [Option.some.injEq,List.cons.injEq] at hits
  obtain ⟨on,off,fail,mixed,_⟩ := hits
  have atBase {n : Int} {ns : List Int} {err : Bool} (raw : segment src.layout n steps 8 = (ns.map (row "n"),err)) :
      see 15 n base = ((ns.map (row "n"),err),(ns.map Val.int,err)) := by
    have same : Same "n" (see 15 n base).1 (see 15 n base).2 := by
      have arm := g.slice 225 n 0 3
      have len : bs.length = 3 := g.children.cuts.1
      rw [List.drop_zero,List.drop_zero,List.take_of_length_le (show bs.length ≤ 3 by omega)] at arm
      exact arm.append (show Same "n" ([],false) ([],false) from ⟨[],rfl,rfl,rfl⟩)
    have cross : see 15 n base = see 8 n base :=
      (eight base List.mem_cons_self).observe_mono room src.layout t.model.M.cfg n
    have hit : (see 15 n base).1 = (ns.map (row "n"),err) := (congrArg Prod.fst cross).trans raw
    obtain ⟨ms,rows,vals,flag⟩ := same
    rw [hit] at rows flag
    have ordered : ns = ms := (List.map_inj_right (f := row "n") (by simp [row])).mp rows
    exact Prod.ext hit (Prod.ext (ordered.symm ▸ vals) flag.symm)
  refine ⟨src,t,as,test,bs,v,ok,next,slot,
    fun n => GuardedRegroup.stable lifted src.layout t.model.M.cfg n,?_,?_⟩
  · obtain ⟨other,h,_,_,_,_,_,_,neg⟩ := depth_controls req
    have eq := Option.some.inj ((bounded_iff.mpr h).symm.trans (bounded_iff.mpr v))
    subst other
    exact (neg t.model.M.cfg test bs).2
  · intro z hz
    have toBase := (lifted z hz).observe_eq src.layout t.model.M.cfg
    exact ⟨eight z hz,lifted z hz,(eight z hz).observe_mono room src.layout t.model.M.cfg,
      (toBase (-1)).trans (atBase on),(toBase 0).trans (atBase (ns := []) off),
      (toBase i64max).trans (atBase (ns := []) fail),(toBase (i64min+1)).trans (atBase mixed)⟩
end NestedExample
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive
