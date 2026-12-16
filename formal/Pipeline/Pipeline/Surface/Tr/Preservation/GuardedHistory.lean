import Pipeline.Surface.Tr.Preservation.GuardedDepth

/-! # Experimental F0019 / #249, independent depth bounds on one retained path -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive
open TypedTLA Reuse FiniteEdits

namespace GuardedRegroup

/-- The two group trees need only fit at their own depths. Compare
through the common forest at the larger of those depths. -/
theorem Grouped.agree {d e flat x y} (a : Grouped d flat x) (b : Grouped e flat y)
    (s : Schema) (cfg : Cfg) (n : Int) :
    observe s cfg d n x = observe s cfg e n y := by
  have l := Nat.le_max_left d e
  have r := Nat.le_max_right d e
  calc
    _ = observe s cfg (max d e) n x := (a.observe_mono l s cfg n).symm
    _ = observe s cfg (max d e) n flat := (a.mono l).observe_eq s cfg n
    _ = observe s cfg (max d e) n y := ((b.mono r).observe_eq s cfg n).symm
    _ = _ := b.observe_mono r s cfg n

/-- Annotate occurrences, so even a repeated site can have different bounds. -/
abbrev Stage := Nat × Site

def maxDepth : List Stage → Nat
  | [] => 0
  | u :: us => max u.1 (maxDepth us)

theorem maxDepth_le {us : List Stage} {D : Nat} :
    maxDepth us ≤ D ↔ ∀ u ∈ us, u.1 ≤ D := by
  induction us with
  | nil => simp [maxDepth]
  | cons u us ih => simp only [maxDepth,Nat.max_le,List.forall_mem_cons,ih]

/-- Drop just the depth annotations. Every occurrence fits at the
original site's budget, including the initial stage and interior edits. -/
theorem at_budget {us : List Stage} {flat D}
    (groups : ∀ u ∈ us, Grouped u.1 flat u.2) (room : maxDepth us ≤ D) :
    ∀ z ∈ us.map Prod.snd, Grouped D flat z := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  exact (groups u hu).mono (maxDepth_le.mp room u hu)

variable {w : Nat → Nat} {ps : TypeWrites} {f : Labels} {src : Source}
  {es : List SExpr} {path : List Nat} {pick : Nat → Nat → List SExpr}

/-- Only the common comparison uses a maximum. Actual replay and the
enclosing step use the original path, its residual depth and its frames. -/
theorem history_step {req : InputFile} (shape : CheckedBranches w es ps f)
    (v : Valid (graphAt req [] (choice es)) req.key src) (sel : GuardPath es path pick) :
    ∃ t as out, Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t ∧
      t.model.M.next = .any as ∧ Along src.layout t.model.M.cfg 15 es as path pick out ∧
      ∀ i j, ∃ depth k xs ys putS putT,
        locate sourceFrame i j es path = some (xs,putS) ∧
        locate targetFrame i j as path = some (ys,putT) ∧
        depth + path.length * 2 = 15 ∧ k ≤ i ∧ (xs ≠ [] → k = i) ∧
        ∀ (flat : Site) (d : Nat) (us : List Stage),
          let all := (d,(xs,ys)) :: us
          (∀ u ∈ all, Grouped u.1 flat u.2) → maxDepth all ≤ depth →
          let zs := us.map Prod.snd
          let states := (es,as) :: zs.map (rebuild putS putT)
          replay path k i j j (es,as) zs = some states ∧
          ∀ n, let see := fun D => observe src.layout t.model.M.cfg D n
            FiniteEdits.Stable (see depth) (xs,ys) zs ∧
            (∀ u ∈ all, see u.1 u.2 = see depth (xs,ys) ∧
              Same "n" (see u.1 u.2).1 (see u.1 u.2).2) ∧
            ∀ state ∈ states, Preserved src t n state := by
  obtain ⟨t,as,out,corr,next,h,cuts⟩ := finite_step shape v sel
  refine ⟨t,as,out,corr,next,h,fun i j => ?_⟩
  obtain ⟨D,k,xs,ys,p,q,l,r,fuel,le,start,many⟩ := cuts i j
  refine ⟨D,k,xs,ys,p,q,l,r,fuel,le,start,fun flat d us groups room => ?_⟩
  have lifted : ∀ z ∈ (xs,ys) :: us.map Prod.snd, Grouped D flat z :=
    at_budget groups room
  obtain ⟨trace,each⟩ := many (us.map Prod.snd)
  refine ⟨trace,fun n => ?_⟩
  have ok := stable lifted src.layout t.model.M.cfg n
  obtain ⟨initial,keep⟩ := each n
  refine ⟨ok,fun u hu => ?_,(keep ok).2⟩
  have eq := (groups u hu).agree (lifted (xs,ys) List.mem_cons_self) src.layout t.model.M.cfg n
  exact ⟨eq,by dsimp only; rw [eq]; exact initial⟩

end GuardedRegroup

namespace NestedExample
open GuardedRegroup
open SpockIR (i64min i64max)

def originalSite (test : TypedTLA.Expr) (bs : List TypedTLA.Action) : Site :=
  (steps,[.req test (.any bs)])

def innerSite (test : TypedTLA.Expr) (bs : List TypedTLA.Action) : Site :=
  ([inside],[.req test (.any [.any bs])])

def outerSite (test : TypedTLA.Expr) (bs : List TypedTLA.Action) : Site :=
  ([choice [inside]],[.any [.req test (.any bs)]])

/-- The largest bound occurs in the middle. Both endpoints fit at seven. -/
def editsAtDepth (test : TypedTLA.Expr) (bs : List TypedTLA.Action) : List Stage :=
  [(7,innerSite test bs),(8,outerSite test bs),(7,innerSite test bs)]

theorem stage_bounds (test : TypedTLA.Expr) (bs : List TypedTLA.Action) :
    let base := originalSite test bs
    let all := (6,base) :: editsAtDepth test bs
    innerSite test bs ≠ outerSite test bs ∧ maxDepth all = 8 ∧
      ∀ u ∈ all, Grouped u.1 base u.2 := by
  have shifts : GuardedRegroup.Forest 4 children children :=
    .leaf (Regroup.shift 158 1 (-1) (by decide))
      (.leaf (Regroup.shift 178 1 (-2) (by decide))
        (.leaf (Regroup.shift 198 1 (-1) (by decide)) .nil))
  have inner : Grouped 7 (originalSite test bs) (innerSite test bs) :=
    ⟨.guard (d := 5) 115 225 (.add 1 1) (by decide) shifts.wrap .nil,
      .guard test (GuardedRegroup.Target.refl bs).wrap .nil⟩
  refine ⟨?_,rfl,?_⟩
  · intro h
    cases h
  intro u hu
  simp only [editsAtDepth,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact ⟨.guard (d := 4) 115 225 (.add 1 1) (by decide) shifts .nil,
      GuardedRegroup.Target.refl _⟩
  · exact inner
  · exact ⟨(child_boundary 8).mpr (Nat.le_refl 8),(GuardedRegroup.Target.refl _).wrap⟩
  · exact inner

/-- Seven fits the first edit and the return to it, but the intervening
edit needs eight. At their own depths all stages retain both flags,
including a middle underflow between equal successful returns. -/
theorem unequal_depths (req : InputFile := .demo) :
    ∃ src t as test bs, Valid (nestedFor req) req.key src ∧ accept (nestedFor req) req.key = .ok t ∧
      t.model.M.next = .any as ∧ as[0]? = some (.req test (.any bs)) ∧
      let base := originalSite test bs
      let us := editsAtDepth test bs
      let see := observe src.layout t.model.M.cfg
      innerSite test bs ≠ outerSite test bs ∧
      (∀ n, see 7 n (innerSite test bs) = see 8 n (outerSite test bs)) ∧
      ¬ maxDepth ((6,base) :: us) ≤ 7 ∧
      ¬ FiniteEdits.Stable (see 7 (-1)) base (us.map Prod.snd) ∧
      (∀ D, 8 ≤ D → ∀ n, FiniteEdits.Stable (see D n) base (us.map Prod.snd)) ∧
      ∀ u ∈ (6,base) :: us,
        see u.1 (-1) u.2 = (([-2,-3,-2].map (row "n"),false),([.int (-2),.int (-3),.int (-2)],false)) ∧
        see u.1 0 u.2 = (([],false),([],false)) ∧ see u.1 i64max u.2 = (([],true),([],true)) ∧
        see u.1 (i64min+1) u.2 =
          (([i64min,i64min].map (row "n"),true),([.int i64min,.int i64min],true)) := by
  obtain ⟨src,t,as,test,bs,v,ok,next,slot,_,short,hits⟩ := reuse_eight req
  obtain ⟨distinct,peak,groups⟩ := stage_bounds test bs
  have first := groups (7,innerSite test bs) (by simp [editsAtDepth])
  have second := groups (8,outerSite test bs) (by simp [editsAtDepth])
  refine ⟨src,t,as,test,bs,v,ok,next,slot,distinct,first.agree second src.layout t.model.M.cfg,
    ?_,?_,?_,?_⟩
  · rw [peak]
    decide
  · intro bad
    exact short ⟨bad.1,bad.2.1,True.intro⟩
  · intro D fit n
    have room : maxDepth ((6,originalSite test bs) :: editsAtDepth test bs) ≤ D := peak.symm ▸ fit
    exact GuardedRegroup.stable (at_budget groups room) src.layout t.model.M.cfg n
  · intro u hu
    obtain ⟨_,base15,_,on,off,fail,mixed⟩ := hits (originalSite test bs) List.mem_cons_self
    have eq := (groups u hu).agree base15 src.layout t.model.M.cfg
    exact ⟨(eq (-1)).trans on,(eq 0).trans off,(eq i64max).trans fail,(eq (i64min+1)).trans mixed⟩

def swapKids := [guardedAt 115 225 (.add 1 1)
  [shiftSite 178 1 (-2),shiftSite 158 1 (-1),shiftSite 198 1 (-1)]]
def dropDup := [guardedAt 115 225 (.add 1 1) [shiftSite 158 1 (-1),shiftSite 178 1 (-2)]]
def dropMiddle := [guardedAt 115 225 (.add 1 1) [shiftSite 158 1 (-1),shiftSite 198 1 (-1)]]

/-- No common forest can explain a swap, lost duplicate or missing
underflow, even allowing the typed lists to vary independently. -/
theorem reject_mutations (req : InputFile := .demo) :
    ∃ src, Valid (nestedFor req) req.key src ∧
      segment src.layout (-1) steps 6 = ([-2,-3,-2].map (row "n"),false) ∧
      segment src.layout (-1) swapKids 8 = ([-3,-2,-2].map (row "n"),false) ∧
      segment src.layout (-1) dropDup 8 = ([-2,-3].map (row "n"),false) ∧
      segment src.layout (i64min+1) steps 6 = ([i64min,i64min].map (row "n"),true) ∧
      segment src.layout (i64min+1) dropMiddle 8 = ([i64min,i64min].map (row "n"),false) ∧
      ∀ flat ys zs, Grouped 6 flat (steps,ys) →
        ¬ Grouped 8 flat (swapKids,zs) ∧ ¬ Grouped 8 flat (dropDup,zs) ∧
        ¬ Grouped 8 flat (dropMiddle,zs) := by
  have parts : (bounded (nestedFor req) req.key).map (fun s =>
      [segment s.layout (-1) steps 6,segment s.layout (-1) swapKids 8,
       segment s.layout (-1) dropDup 8,segment s.layout (i64min+1) steps 6,
       segment s.layout (i64min+1) dropMiddle 8]) =
      some [([-2,-3,-2].map (row "n"),false),([-3,-2,-2].map (row "n"),false),
        ([-2,-3].map (row "n"),false),([i64min,i64min].map (row "n"),true),
        ([i64min,i64min].map (row "n"),false)] := by
    rw [nestedFor,bounded_at]
    decide +kernel
  obtain ⟨src,bound,hits⟩ := Option.map_eq_some_iff.mp parts
  simp only [List.cons.injEq] at hits
  obtain ⟨orig,order,loss,err,clean,_⟩ := hits
  obtain ⟨_,t,_⟩ := control req
  refine ⟨src,bounded_iff.mp bound,orig,order,loss,err,clean,fun flat ys zs base => ⟨?_,?_,?_⟩⟩
  · intro h
    have eq := congrArg Prod.fst (h.agree base src.layout t.model.M.cfg (-1))
    change segment src.layout (-1) swapKids 8 = segment src.layout (-1) steps 6 at eq
    simp [order,orig,row] at eq
  · intro h
    have eq := congrArg Prod.fst (h.agree base src.layout t.model.M.cfg (-1))
    change segment src.layout (-1) dropDup 8 = segment src.layout (-1) steps 6 at eq
    simp [loss,orig,row] at eq
  · intro h
    have eq := congrArg Prod.fst (h.agree base src.layout t.model.M.cfg (i64min+1))
    change segment src.layout (i64min+1) dropMiddle 8 = segment src.layout (i64min+1) steps 6 at eq
    simp [clean,err] at eq

end NestedExample
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive
