import Pipeline.Surface.Tr.FragmentVariantDeep

/-! # Experimental F0019 / #248, rejoin the two recursive operands -/

namespace Pipeline.Surface.Tr.Fragment.Variant.Deep
open _root_.Surface _root_.Surface.Check Syntax LocalTail CoveredBody TypedTLA

def comparison (h : Header) (owner : String) (l r : SExpr) : Target :=
  ⟨owner,fun _ => some .bool,fun _ => .bool,fun eid last =>
    Recorded h last owner eid (leafAt 15 l) ∧ Recorded h last owner eid (leafAt 15 r),
    fun _ _ τ => τ = .bool⟩

variable {s : Schema} {h : Header} {ns : List String} {owner : String} {sel : Bool}
  {n a b id eid : Nat} {e l r : SExpr} {last : St} {sp : Span}

theorem render_side {Γ cx} {fuel}
    (root : ∀ x : Cx, x.key = headerKey h → {x with st := last}.tyAtRec 0 e.sp = some (.def_ eid))
    (ok : Rendered s h ns id (3*n) (tag h owner sel (leafAt 15 e) e) eid last (term e))
    (env : Scope.VisibleAt h ns Γ cx) (state : cx.st = last) (unit : cx.unit = 0)
    (key : cx.key = headerKey h) (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (lim : 3*n ≤ fuel) :
    bvAt cx e.sp = none ∧ ∃ ds, cx.st.types[eid]? = some ⟨owner,.variant (tagLayout ds)⟩ ∧
      ∃ t : Tm .empty Γ (Front.sumTy (payloads ds)), tr fuel .empty Γ cx e = .ok ⟨_,t⟩ := by
  obtain ⟨τ,⟨ds,slot,rfl⟩,tm,run⟩ := ok env state unit key plain scalar fuel lim
  rw [← state] at slot
  refine ⟨variant_not_bv slot (by rw [state]; exact plain.clear) ?_,ds,slot,tm,run⟩
  have read := root cx key
  rw [← state] at read
  rw [unit]
  exact read

theorem join (left : Tree s h ns owner (rhsFirst 15 l r) 15 l a)
    (right : Tree s h ns owner (!rhsFirst 15 l r) 15 r b) :
    TailRun s h ns id (max a b + 1) (comparison h owner l r) (.mk (.binary .eq l r) sp) := by
  intro p st d loc input fuel
  obtain ⟨j,rfl⟩ : ∃ j, d = j+6 := ⟨d-6,by omega⟩
  obtain ⟨t,eid,run,named,f,basis,lhs,rhs,root⟩ :=
    pair_of_sides (left.side id) (right.side id) loc input (d := j) (by omega)
  have own : Inside sp sp := ⟨Nat.le_refl _,loc.span.2.1,Nat.le_refl _⟩
  have slot := fresh input own f basis root
  refine ⟨_,eid,bool_of_pair run slot,named,f.trans (type_frame t own _ _),(saved basis slot .bool).1,?_⟩
  intro base hs mid last ready sub reg body
  obtain ⟨ll,rr,ln,rn⟩ := children loc
  obtain ⟨⟨lx,ly⟩,lt⟩ := lhs ready (sub.trans (Mixed.within ll)) (reg.inner own (Mixed.within ll) ln) body
  obtain ⟨⟨rx,ry⟩,rt⟩ := rhs ready (sub.trans (Mixed.within rr)) (reg.inner own (Mixed.within rr) rn) body
  refine ⟨⟨lx,rx⟩,?_⟩
  intro Γ cx env state unit key plain scalar fuel lim
  obtain ⟨k,rfl⟩ : ∃ k, fuel = k+3 := ⟨fuel-3,by omega⟩
  obtain ⟨x,ds,sx,i,lhs⟩ := render_side ly lt env state unit key plain scalar (fuel := k+1) (by omega)
  obtain ⟨y,cs,sy,j,rhs⟩ := render_side ry rt env state unit key plain scalar (fuel := k) (by omega)
  have same : tagLayout cs = tagLayout ds := by simpa using sy.symm.trans sx
  have names : payloads cs = payloads ds := by
    have sizes := congrArg List.length same
    simp only [tagLayout,List.length_map] at sizes
    simp [payloads,List.map_const',sizes]
  generalize payloads cs = ys at j rhs names
  subst ys
  refine ⟨_,rfl,Tm.eq i j,?_⟩
  have clear : NamedLt.Plain cx.st := by rw [state]; exact plain
  rw [term,tr,clear.want]
  change trBinary (k+2) .empty Γ cx .eq l r = _
  rw [trBinary]
  simp only [x,y,lhs,Bind.bind,Except.bind,at_sum rhs]
  rfl

end Pipeline.Surface.Tr.Fragment.Variant.Deep
