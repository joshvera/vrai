import Pipeline.Surface.Tr.FragmentCompareInit

/-! # Experimental F0019 / #248, Boolean structure over typed comparison leaves -/

namespace Pipeline.Surface.Tr.Fragment.Sorted
open _root_.Surface _root_.Surface.Check TypedTLA Mixed LocalTail Sequential CoveredBody
open BoolTail.ByLookup (Direct Flat stop conjunction)
open BoolTail (atBool)
open Scope (Seen)
open Series (Info Parse test)
open DualTail (Context)
open CompareGuards (view)

/-- The last two indices separate execution cost from Boolean probe depth.
An integer block may have many statements even at a shallow comparison.
A comparison stops conjunction flattening and contributes all its writes. -/
inductive Logic (ρ : Context) : SExpr → Writes → Writes → Nat → Nat → Prop where
  | base {e w f n} (tree : LinkTail.Formula (ρ .flag) e w f n) : Logic ρ e w f n n
  | cmp {l r u v} (sp : Span) (left : Numeric 15 ρ l u) (right : Numeric 15 ρ r v) :
      Logic ρ (.mk (.binary .lt l r) sp) (test sp l r u v).marks (test sp l r u v).marks
        (test sp l r u v).height 1
  | intEq {l r u v} (sp : Span) (left : Numeric 15 ρ l u) (right : Numeric 15 ρ r v) :
      Logic ρ (.mk (.binary .eq l r) sp) (test sp l r u v).marks (test sp l r u v).marks
        (test sp l r u v).height 1
  | neg {e w f n d} (sp : Span) (inner : Logic ρ e w f n d) :
      Logic ρ (.mk (.unary .not e) sp) (w.mark sp .flag) (w.mark sp .flag) (n+1) (d+1)
  | group {e w f n d} (sp body : Span) (inner : Logic ρ e w f n d) :
      Logic ρ (.mk (.block (.mk [] e body)) sp) (w.mark sp .flag) (w.mark sp .flag) (n+1) (d+1)
  | equal {l r u v lf rf a b i j} (sp : Span)
      (left : Logic ρ l u lf a i) (right : Logic ρ r v rf b j) :
      Logic ρ (.mk (.binary .eq l r) sp)
        ((Wrapped.order 16 l r u v).mark sp .flag) ((Wrapped.order 16 l r u v).mark sp .flag)
        (max a b+1) (max i j+1)
  | conj {l r u v lf rf a b i j} (sp : Span)
      (left : Logic ρ l u lf a i) (right : Logic ρ r v rf b j) :
      Logic ρ (.mk (.binary .and l r) sp)
        ((lf.thenWrite v).mark sp .flag) (lf.thenWrite v) (max a b+1) (max i j+1)

variable {s : Schema} {h : Header} {ρ : Context} {e : SExpr} {a : Info}
  {w f : Writes} {n d id : Nat} {outer p : Span} {cx : Cx} {Γ : TyEnv}

theorem Logic.nodes (tree : Logic ρ e w f n d)
    {m depth env want t} (run : expr s m depth env false want e = some t) : n ≤ t.size.nodes := by
  induction tree generalizing depth want t with
  | base a => exact a.nodes run
  | cmp sp l r => exact (lessThan sp l r).size run
  | intEq sp l r => exact (compareValue sp (.inr rfl) l r).size run
  | neg _ _ ih =>
    cases depth with
    | zero => contradiction
    | succ =>
      rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,sub,_,_,rfl⟩ := run
      have bound := ih sub
      simp [node]; omega
  | group _ _ _ ih =>
    cases depth with
    | zero => contradiction
    | succ =>
      rw [expr] at run
      simp only [block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
        Option.bind_eq_some_iff,Option.some.injEq] at run
      obtain ⟨_,⟨_,sub,rfl⟩,rfl⟩ := run
      have bound := ih sub
      simp [node]; omega
  | equal _ _ _ il ir | conj _ _ _ il ir =>
    cases depth with
    | zero => contradiction
    | succ =>
      obtain ⟨_,_,_,_,l,r,_,size,_⟩ := Operands.sizes_of run
      have left := il l
      have right := ir r
      simp [size,node]; omega

theorem Logic.ranges (tree : Logic ρ e w f n d) (loc : Syntax.Located p e) :
    Fits e.sp w ∧ Fits e.sp f := by
  induction tree generalizing p with
  | base a => exact a.ranges loc
  | cmp sp l r =>
    have fit := (lessThan sp l r).range loc
    exact ⟨fit,fit⟩
  | intEq sp l r =>
    have fit := (compareValue sp (.inr rfl) l r).range loc
    exact ⟨fit,fit⟩
  | @neg e _ _ _ _ sp _ ih =>
    cases e
    have a := (ih loc.unary).1
    have b := loc.tight.unary.span
    have fit := And.intro (enclose (mark := .flag) a.1 b (.inl loc.unary_start)) (widen a b).2
    exact ⟨fit,fit⟩
  | @group e _ _ _ _ sp _ _ ih =>
    cases e
    have a := (ih loc.group).1
    have b := loc.tight.group.span
    have fit := And.intro (enclose (mark := .flag) a.1 b (.inr loc.group_end)) (widen a b).2
    exact ⟨fit,fit⟩
  | equal _ _ _ il ir =>
    obtain ⟨l,r⟩ := operands loc
    have fit := (Wrapped.fits_order (depth := 16) loc (il l).1 (ir r).1 .flag).1
    exact ⟨fit,fit⟩
  | conj _ _ _ il ir =>
    obtain ⟨l,r⟩ := operands loc
    have fit := (pair_fit loc (il l).2 (ir r).1 .flag).2
    exact ⟨fit,LocalTail.drop fit⟩

theorem Logic.probes (tree : Logic ρ e w f n d) :
    LinkTail.Probes (Fusion.access h ρ) e w d := by
  induction tree with
  | base a => exact (Fusion.Formula.lift (ρ := ρ) a).probes
  | group _ _ _ ih =>
    intro st id k fuel seen small enough
    cases k <;> try contradiction
    cases fuel <;> try contradiction
    exact ⟨(ih seen (by omega) (by omega)).1,rfl,rfl⟩
  | _ =>
    intro st id k fuel seen small enough
    cases k <;> cases fuel <;> first | omega | exact ⟨rfl,rfl,rfl⟩

theorem Logic.runs (tree : Logic ρ e w f n d) (small : d ≤ 16) (loc : Syntax.Located p e) :
    Direct s (view h) (Fusion.access h ρ) e w n ∧ Flat s (view h) (Fusion.access h ρ) e f n := by
  induction tree generalizing p with
  | base a => exact (Fusion.Formula.lift (ρ := ρ) a).runs small loc
  | cmp sp l r =>
    exact stop (by intro tail; rw [chain.go.eq_def]; rfl) (comparison l r loc)
  | intEq sp l r =>
    exact stop (by intro tail; rw [chain.go.eq_def]; rfl) (compareAt (.inr rfl) l r loc)
  | neg sp _ ih => exact LinkTail.negBy sp (ih (by omega) loc.unary).1
  | group sp body _ ih =>
    exact LinkTail.groupBy sp body (fun seen => seen) (ih (by omega) loc.group).1
  | equal sp left right il ir =>
    obtain ⟨l,r⟩ := operands loc
    apply stop (by intro tail; rw [chain.go.eq_def] <;> rfl)
    exact LinkTail.equalityAt sp left.probes right.probes small (il (by omega) l).1 (ir (by omega) r).1
  | conj sp _ _ il ir =>
    obtain ⟨l,r⟩ := operands loc
    exact conjunction sp (il (by omega) l).2 (ir (by omega) r).1

theorem Logic.translate (tree : Logic ρ e w f n d)
    (env : DualTail.Env h ρ Γ cx) (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (ok : Syntax.Located outer e) (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none)
    (saved : Seen id cx w ∨ Seen id cx f) (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t : Tm .empty Γ .bool, tr fuel .empty Γ cx e = .ok ⟨.bool,t⟩ := by
  induction tree generalizing fuel with
  | base a => exact (Fusion.Formula.lift a).translate env plain scalar ok safe saved fuel depth
  | cmp sp left right =>
    exact (lessThan sp left right).translate env plain scalar ok safe (or_self_iff.mp saved) fuel depth
  | intEq sp left right =>
    exact (compareValue sp (.inr rfl) left right).translate env plain scalar ok safe
      (or_self_iff.mp saved) fuel depth
  | neg _ _ ih =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨t,term⟩ := ih ok.unary (.inl (or_self_iff.mp saved).tail) d (by omega)
    refine ⟨Tm.not t,?_⟩
    rw [tr,plain.want]; simp only [atBool term]; rfl
  | group _ _ _ ih =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨t,term⟩ := ih ok.group (.inl (or_self_iff.mp saved).tail) d (by omega)
    refine ⟨t,?_⟩
    rw [tr,plain.want]
    simp only [trBlock,term]
  | @equal l r _ _ _ _ _ _ _ _ _ _ _ il ir =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    obtain ⟨left,right⟩ := operands ok
    obtain ⟨sl,sr⟩ := Wrapped.seen_order (or_self_iff.mp saved).tail
    obtain ⟨x,lhs⟩ := il left (.inl sl) (d+1) (by omega)
    obtain ⟨y,rhs⟩ := ir right (.inl sr) d (by omega)
    refine ⟨Tm.eq x y,?_⟩
    rw [tr,plain.want]
    change trBinary (d+2) .empty Γ cx .eq l r = _
    rw [trBinary]
    simp only [safe _ (within left),safe _ (within right),lhs,Bind.bind,Except.bind,atBool rhs]
    rfl
  | @conj l r _ _ _ _ _ _ _ _ _ _ _ il ir =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    obtain ⟨left,right⟩ := operands ok
    obtain ⟨sl,sr⟩ := (saved.elim (fun r => r.tail) (fun r => r)).seq
    obtain ⟨x,lhs⟩ := il left (.inr sl) d (by omega)
    obtain ⟨y,rhs⟩ := ir right (.inl sr) d (by omega)
    refine ⟨Tm.and x y,?_⟩
    rw [tr,plain.want]
    change trBinary (d+2) .empty Γ cx .and l r = _
    rw [trBinary]
    simp only [safe _ (within left),safe _ (within right),atBool lhs,atBool rhs]
    rfl

theorem Logic.value (tree : Logic ρ e a.marks a.flat a.height d) (small : d ≤ 16) :
    Value .flag ρ e a where
  size ok := tree.nodes ok
  range loc := (tree.ranges loc).1
  run loc slots fuel ctx := ⟨none,none,((tree.runs small loc).1 slots fuel ctx).1⟩
  translate env plain scalar loc safe seen := tree.translate env plain scalar loc safe (.inl seen)

end Pipeline.Surface.Tr.Fragment.Sorted
