import Pipeline.Surface.Tr.FragmentAnnotatedCompare

/-! # Experimental F0019 / #248, Boolean operators over annotated scopes -/

namespace Pipeline.Surface.Tr.Fragment.Annotated
open _root_.Surface _root_.Surface.Check TypedTLA Mixed LocalTail Sequential CoveredBody
open BoolTail.ByLookup (DirectIf FlatIf stopIf conjunctionIf)
open BoolTail (atBool)
open Scope (Seen)
open Series (Info)
open DualTail (Context)
open CompareGuards (view)

/-- Keep a complete earlier Boolean derivation as one leaf. A chain
is another leaf, even when it hides many statements. Its probe depth
is one, and its full height is charged to checking and translation. -/
inductive Formula (ρ : Context) : SExpr → Writes → Writes → Nat → Nat → Prop where
  | prior {e w f n d} (tree : Sorted.LogicTree true ρ e w f n d) : Formula ρ e w f n d
  | block {stmt ss e a} (sp body : Span) (line : Chain .flag ρ (stmt :: ss) e a) :
      Formula ρ (.mk (.block (.mk (stmt :: ss) e body)) sp)
        (a.marks.mark sp .flag) (a.marks.mark sp .flag) (a.height+1) 1
  | numeric {op : _root_.Surface.BinaryOp} {l r u v} (sp : Span) (kind : op = .lt ∨ op = .eq)
      (left : Operand ρ l u) (right : Operand ρ r v) :
      Formula ρ (.mk (.binary op l r) sp) (Series.test sp l r u v).marks
        (Series.test sp l r u v).marks (Series.test sp l r u v).height 1
  | neg {e w f n d} (sp : Span) (inner : Formula ρ e w f n d) :
      Formula ρ (.mk (.unary .not e) sp) (w.mark sp .flag) (w.mark sp .flag) (n+1) (d+1)
  | group {e w f n d} (sp body : Span) (inner : Formula ρ e w f n d) :
      Formula ρ (.mk (.block (.mk [] e body)) sp) (w.mark sp .flag) (w.mark sp .flag) (n+1) (d+1)
  | equal {l r u v lf rf a b i j} (sp : Span)
      (left : Formula ρ l u lf a i) (right : Formula ρ r v rf b j) :
      Formula ρ (.mk (.binary .eq l r) sp)
        ((Wrapped.order 16 l r u v).mark sp .flag) ((Wrapped.order 16 l r u v).mark sp .flag)
        (max a b+1) (max i j+1)
  | conj {l r u v lf rf a b i j} (sp : Span)
      (left : Formula ρ l u lf a i) (right : Formula ρ r v rf b j) :
      Formula ρ (.mk (.binary .and l r) sp)
        ((lf.thenWrite v).mark sp .flag) (lf.thenWrite v) (max a b+1) (max i j+1)

variable {s : Schema} {h : Header} {ρ : Context} {e : SExpr} {a : Info}
  {w f : Writes} {n d id : Nat} {outer p : Span} {cx : Cx} {Γ : TyEnv}

theorem Formula.nodes (tree : Formula ρ e w f n d)
    {m depth env want t} (run : expr s m depth env false want e = some t) : n ≤ t.size.nodes := by
  induction tree generalizing depth want t with
  | prior tree => exact tree.nodes run
  | block _ _ line => exact line.block.size run
  | numeric sp kind left right => exact (compareValue sp kind left right).size run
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
      simp only [Fragment.block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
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

theorem Formula.ranges (tree : Formula ρ e w f n d) (loc : Syntax.Located p e) :
    Fits e.sp w ∧ Fits e.sp f := by
  induction tree generalizing p with
  | prior tree => exact tree.ranges loc
  | block _ _ line => exact ⟨line.block.range loc,line.block.range loc⟩
  | numeric sp kind left right =>
    have fit := (compareValue sp kind left right).range loc
    exact ⟨fit,fit⟩
  | @neg e _ _ _ _ sp _ ih =>
    cases e
    have a := (ih loc.unary).1
    have b := loc.tight.unary.span
    have fit := And.intro (Mixed.enclose (mark := .flag) a.1 b (.inl loc.unary_start)) (widen a b).2
    exact ⟨fit,fit⟩
  | @group e _ _ _ _ sp _ _ ih =>
    cases e
    have a := (ih loc.group).1
    have b := loc.tight.group.span
    have fit := And.intro (Mixed.enclose (mark := .flag) a.1 b (.inr loc.group_end)) (widen a b).2
    exact ⟨fit,fit⟩
  | equal _ _ _ il ir =>
    obtain ⟨l,r⟩ := operands loc
    have fit := (Wrapped.fits_order (depth := 16) loc (il l).1 (ir r).1 .flag).1
    exact ⟨fit,fit⟩
  | conj _ _ _ il ir =>
    obtain ⟨l,r⟩ := operands loc
    have fit := (pair_fit loc (il l).2 (ir r).1 .flag).2
    exact ⟨fit,LocalTail.drop fit⟩

theorem Formula.probes (tree : Formula ρ e w f n d) :
    LinkTail.Probes (Fusion.access h ρ) e w d := by
  induction tree with
  | prior tree => exact tree.probes
  | group _ _ _ ih =>
    intro st id k fuel seen small enough
    cases k <;> try contradiction
    cases fuel <;> try contradiction
    exact ⟨(ih seen (by omega) (by omega)).1,rfl,rfl⟩
  | _ =>
    intro st id k fuel seen small enough
    cases k <;> cases fuel <;> first | omega | exact ⟨rfl,rfl,rfl⟩

theorem Formula.runs (tree : Formula ρ e w f n d) (small : d ≤ 16) (loc : Syntax.Located p e) :
    DirectIf PlainScope s (view h) (Fusion.access h ρ) e w n ∧
      FlatIf PlainScope s (view h) (Fusion.access h ρ) e f n := by
  induction tree generalizing p with
  | prior tree =>
    obtain ⟨direct,flat⟩ := tree.runs (s := s) (h := h) small loc
    exact ⟨direct.restrict PlainScope,flat.restrict PlainScope⟩
  | block _ _ line =>
    exact stopIf (by intro tail; rw [chain.go.eq_def] <;> rfl) (line.flagBlock loc)
  | numeric sp kind left right =>
    apply stopIf
    · rcases kind with rfl | rfl <;> intro tail <;> rw [chain.go.eq_def] <;> rfl
    exact Sorted.compareAtIf scope_write kind left.input right.input loc
  | neg sp _ ih => exact LinkTail.negIf sp (ih (by omega) loc.unary).1
  | group sp body _ ih =>
    exact LinkTail.groupIf (fun z => ⟨z.cur,z.root,z.subs,z.structs,z.types⟩) sp body
      (fun seen => seen) (ih (by omega) loc.group).1
  | equal sp left right il ir =>
    obtain ⟨l,r⟩ := operands loc
    apply stopIf (by intro tail; rw [chain.go.eq_def] <;> rfl)
    exact LinkTail.equalityIf scope_write sp left.probes right.probes small
      (il (by omega) l).1 (ir (by omega) r).1
  | conj sp _ _ il ir =>
    obtain ⟨l,r⟩ := operands loc
    exact conjunctionIf scope_write sp (il (by omega) l).2 (ir (by omega) r).1

theorem Formula.translate (tree : Formula ρ e w f n d)
    (env : DualTail.Env h ρ Γ cx) (scope : PlainScope cx.st) (unit : cx.unit = 0)
    (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (ok : Syntax.Located outer e) (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none)
    (saved : Seen id cx w ∨ Seen id cx f) (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t : Tm .empty Γ .bool, tr fuel .empty Γ cx e = .ok ⟨.bool,t⟩ := by
  induction tree generalizing fuel with
  | prior tree => exact tree.translate env plain scalar ok safe saved fuel depth
  | block _ _ line =>
    exact line.block.translate env scope unit plain scalar ok safe (or_self_iff.mp saved) fuel depth
  | numeric sp kind left right =>
    exact (compareValue sp kind left right).translate env scope unit plain scalar ok safe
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

theorem Formula.value (tree : Formula ρ e a.marks a.flat a.height d) (small : d ≤ 16) :
    ScopedValue .flag ρ e a where
  size ok := tree.nodes ok
  range loc := (tree.ranges loc).1
  run loc plain slots fuel ctx := ⟨none,none,((tree.runs small loc).1 slots plain fuel ctx).1⟩
  translate env scope unit plain scalar loc safe seen :=
    tree.translate env scope unit plain scalar loc safe (.inl seen)

end Pipeline.Surface.Tr.Fragment.Annotated
