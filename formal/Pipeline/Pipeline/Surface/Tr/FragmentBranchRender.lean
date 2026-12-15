import Pipeline.Surface.Tr.FragmentInterleaveSource
import Pipeline.Surface.Tr.FragmentTypedCompare

/-! # Experimental F0019 / #248, a translation budget for both prefix consumers -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain.Branch
open _root_.Surface _root_.Surface.Check Variant TypedTLA

variable {last : St} {h : Header} {s : Schema} {ρ : Env} {Γ : TyEnv} {cx : Cx}
  {o : String} {e : SExpr} {sel copies : Bool} {ps ws : List Mark} {n k d : Nat}

def Renders (h : Header) (last : St) (K : TraceEnd) (e : SExpr)
    (Q : TypedTLA.Ty → Prop) (c : Nat) :=
  ∀ {ρ ps ws n Γ cx k}, K ρ ps ws n → (∀ m ∈ ps, Read last h last m) →
    Visible last ρ Γ cx → AtHeader h last cx → n + c ≤ k →
    ∃ τ, Q τ ∧ ∃ t : Tm .empty Γ τ, tr k .empty Γ cx e = .ok ⟨τ,t⟩

inductive Represents (last : St) : SortTy → TypedTLA.Ty → Prop where
  | int : Represents last .int .int
  | tag {o τ} (typed : AsTag last o τ) : Represents last (.tag o) τ

def Bound (copies : Bool) (last : St) (ρ : Env) (Γ : TyEnv) (cx : Cx) :=
  Visible last ρ Γ cx ∧ (copies = true → ∀ x, ρ.lookup x = some .int →
    cx.locals.lookup x = some (cx.name x) ∧ Γ (cx.name x) = some .int)

theorem Bound.push {σ τ} (env : Bound copies last ρ Γ cx) (ty : Represents last σ τ) (x : String) :
    Bound copies last ((x,σ) :: ρ) (Γ.extend (cx.name x) τ) (cx.bind x) := by
  have apart (y) (ne : y ≠ x) : cx.name y ≠ cx.name x :=
    fun bad => ne ((String.append_right_inj _).mp bad)
  constructor
  · cases ty with
    | tag own => exact env.1.push own x
    | int =>
      intro y w hit
      by_cases eq : y = x
      · simp [eq] at hit
      have ne := beq_eq_false_iff_ne.mpr eq
      simp only [List.lookup_cons,ne] at hit
      obtain ⟨found,t,sort,owner⟩ := env.1 _ _ hit
      change ((x,cx.name x) :: cx.locals).lookup y = some (cx.name y) ∧
        ∃ t, Γ.extend (cx.name x) .int (cx.name y) = some t ∧ AsTag last w t
      exact ⟨by simp [List.lookup_cons,ne,found],t,by simp [TyEnv.extend,apart _ eq,sort],owner⟩
  · intro yes y hit
    change ((x,cx.name x) :: cx.locals).lookup y = some (cx.name y) ∧
      Γ.extend (cx.name x) τ (cx.name y) = some .int
    by_cases eq : y = x
    · cases ty <;> simp [eq,TyEnv.extend] at hit ⊢
    have ne := beq_eq_false_iff_ne.mpr eq
    simp only [List.lookup_cons,ne] at hit
    obtain ⟨found,sort⟩ := env.2 yes _ hit
    simp [List.lookup_cons,ne,found,TyEnv.extend,apart _ eq,sort]

def Produces (copies : Bool) (h : Header) (last : St) (K : TraceEnd) (e : SExpr)
    (Q : TypedTLA.Ty → Prop) (c : Nat) :=
  ∀ {ρ ps ws n Γ cx k}, K ρ ps ws n → (∀ m ∈ ps, Read last h last m) →
    Bound copies last ρ Γ cx → AtHeader h last cx → n + c ≤ k →
    ∃ τ, Q τ ∧ ∃ t : Tm .empty Γ τ, tr k .empty Γ cx e = .ok ⟨τ,t⟩

def RendersEntry (copies : Bool) (h : Header) (last : St) (I : Init) (limit d : Nat) :=
  ∀ {σ u ρ ps ws n Γ cx k}, Entry copies I σ u ρ ps ws n → n ≤ limit →
    (∀ m ∈ ps, Read last h last m) → Bound copies last ρ Γ cx → AtHeader h last cx →
    n+d ≤ k → ∃ τ, Represents last σ τ ∧ ∃ t : Tm .empty Γ τ, tr k .empty Γ cx u = .ok ⟨τ,t⟩

/-- Each initializer takes two of the available units before its
translation, the suffix takes one. Their budgets use the same maximum. -/
theorem Line.renderWith {I K ss c limit} {Q : TypedTLA.Ty → Prop}
    (chain : Line copies I K ρ ss ps ws n) (seen : ∀ m ∈ ps, Read last h last m)
    (env : Bound copies last ρ Γ cx) (ctx : AtHeader h last cx)
    (initial : RendersEntry copies h last I limit d) (small : n ≤ limit)
    (tail : ∀ {ρ ps ws n Γ cx k}, K ρ ps ws n → n ≤ limit → (∀ m ∈ ps, Read last h last m) →
      Bound copies last ρ Γ cx → AtHeader h last cx → n+c ≤ k →
      ∃ τ, Q τ ∧ ∃ t : Tm .empty Γ τ, tr k .empty Γ cx e = .ok ⟨τ,t⟩)
    (depth : d ≤ c) (fuel : n+c+1 ≤ k) :
    ∃ τ, Q τ ∧ ∃ t : Tm .empty Γ τ, trBlock k .empty Γ cx ss e = .ok ⟨τ,t⟩ := by
  unfold Line at chain
  generalize eq : () = z at chain
  clear eq
  induction chain generalizing Γ cx k with
  | done endpoint =>
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    rw [trBlock.eq_def]
    exact tail endpoint small seen env ctx (by omega)
  | @step b _ ρ n w xs us ps ws ss i name init rest ih =>
    obtain ⟨here,later⟩ := List.forall_mem_append.mp seen
    obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
    obtain ⟨_,tag,v,value⟩ := initial init (by omega) here env ctx (k := j) (by omega)
    obtain ⟨_,sort,t,run⟩ := ih later (env.push tag b.binder.text)
      ⟨ctx.state,ctx.unit,ctx.key,ctx.plain⟩ (k := j+1) (by omega) (by omega)
    refine ⟨_,sort,Tm.letIn (cx.name b.binder.text) v t,?_⟩
    rw [trBlock.eq_def]
    simp only [Sequential.Binding.stmt,trLetValue,value,Bind.bind,Except.bind,run]
    rfl

theorem Entry.render {I σ} (init : Entry copies I σ e ρ ps ws n)
    (seen : ∀ m ∈ ps, Read last h last m) (env : Bound copies last ρ Γ cx)
    (ctx : AtHeader h last cx) (initial : ∀ w u, Produces copies h last (I w u) u (AsTag last w) d)
    (fuel : n+d ≤ k) :
    ∃ τ, Represents last σ τ ∧ ∃ t : Tm .empty Γ τ, tr k .empty Γ cx e = .ok ⟨τ,t⟩ := by
  induction n using Nat.strongRecOn generalizing σ e ρ ps ws Γ cx k with
  | ind n ih =>
    cases init with
    | variant v =>
      obtain ⟨_,tag,t,run⟩ := initial _ _ v seen env ctx fuel
      exact ⟨_,.tag tag,t,run⟩
    | literal v sp =>
      obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
      have read := seen _ (.head _) cx ctx.key
      rw [← ctx.state] at read
      exact ⟨_,.int,_,Witness.Action.literal j v ctx.plain (by rw [ctx.unit]; exact read)⟩
    | copy r enabled hit =>
      obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
      obtain ⟨found,ty⟩ := env.2 enabled _ hit
      have read := (seen _ (.head _) cx ctx.key).1
      rw [← ctx.state] at read
      refine ⟨_,.int,_,Sequential.read r j ctx.plain ?_ found ty⟩
      intro w mem
      obtain rfl := List.mem_singleton.mp mem
      rw [ctx.unit]
      exact read
    | @block ss e p sp ρ ps ws n body =>
      obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
      have recurse : RendersEntry copies h last I n d := by
        intro σ u env xs us i g c b value small
        exact ih i (by omega) value
      obtain ⟨_,ty,t,run⟩ := body.line.renderWith (Q := Represents last .int) (c := d) (e := e)
        (List.forall_mem_cons.mp seen).2 env ctx recurse (Nat.le_refl _)
        (fun v small => recurse v small) (Nat.le_refl _) (k := j) (by omega)
      refine ⟨_,ty,t,?_⟩
      rw [tr,ctx.plain.want]
      exact run

theorem Line.render {I K ss c} {Q : TypedTLA.Ty → Prop}
    (chain : Line copies I K ρ ss ps ws n) (seen : ∀ m ∈ ps, Read last h last m)
    (env : Bound copies last ρ Γ cx) (ctx : AtHeader h last cx)
    (initial : ∀ w u, Produces copies h last (I w u) u (AsTag last w) d)
    (tail : Produces copies h last K e Q c) (depth : d ≤ c) (fuel : n+c+1 ≤ k) :
    ∃ τ, Q τ ∧ ∃ t : Tm .empty Γ τ, trBlock k .empty Γ cx ss e = .ok ⟨τ,t⟩ := by
  exact chain.renderWith (Q := Q) (c := c) (d := d) (e := e) seen env ctx
    (fun v _ read bound atHead => v.render read bound atHead initial)
    (Nat.le_refl _) (fun v _ => tail v) depth fuel

theorem tree_term (copies h last s d sel o e) :
    Produces copies h last (Tree copies s d sel o e) e (AsTag last o) d := by
  induction d generalizing e o sel with
  | zero => intro _ _ _ _ _ _ _ bad; contradiction
  | succ d ih =>
    intro ρ ps ws n Γ cx k tree seen env ctx fuel
    rcases tree with ⟨_,a,rfl,_,rfl⟩ | ⟨ss,e,_,_,ps,ws,n,rfl,chain,rfl,_,rfl⟩
    · exact a.render (seen _ (.head _)) env.1 ctx (by omega)
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    obtain ⟨_,tag,t,run⟩ := chain.render (List.forall_mem_cons.mp seen).2 env ctx
      (ih false) (ih sel o e) (Nat.le_refl _) (k := j) (by omega)
    refine ⟨_,tag,t,?_⟩
    rw [tr,ctx.plain.want]
    exact run

theorem Tree.root (tree : Tree copies s d sel o e ρ ps ws n)
    (seen : ∀ m ∈ ps, Read last h last m) :
    Root h e.sp (.def_ (eid last o)) last := by
  cases d with
  | zero => contradiction
  | succ =>
    rcases tree with ⟨_,a,rfl,_,_⟩ | ⟨_,_,_,_,_,_,_,rfl,_,rfl,_,_⟩
    · cases a with
      | ctor => exact (seen _ (.head _)).2.ty
      | use => exact fun cx key => ((seen _ (.head _)).2 cx key).2
    exact (seen _ (.head _)).2

theorem Tree.render (tree : Tree copies s d sel o e ρ ps ws n)
    (seen : ∀ m ∈ ps, Read last h last m)
    (env : Bound copies last ρ Γ cx) (ctx : AtHeader h last cx) (fuel : n+d ≤ k) :
    bvAt cx e.sp = none ∧ ∃ τ, AsTag last o τ ∧
      ∃ t : Tm .empty Γ τ, tr k .empty Γ cx e = .ok ⟨τ,t⟩ := by
  have root := tree.root seen cx ctx.key
  rw [← ctx.state] at root
  have translated := tree_term copies _ _ _ _ _ _ _ tree seen env ctx fuel
  refine ⟨?_,translated⟩
  obtain ⟨_,⟨_,ds,slot,_⟩,_⟩ := translated
  rw [← ctx.state] at slot
  apply variant_not_bv slot ctx.plain.clear
  rw [ctx.unit]
  exact root

theorem Spine.render {I K ss c} {Q : TypedTLA.Ty → Prop}
    (chain : Spine I K ρ ss ps ws n) (seen : ∀ m ∈ ps, Read last h last m)
    (env : Visible last ρ Γ cx) (ctx : AtHeader h last cx)
    (initial : ∀ w u, Renders h last (I w u) u (AsTag last w) d)
    (tail : Renders h last K e Q c) (depth : d ≤ c) (fuel : n+c+1 ≤ k) :
    ∃ τ, Q τ ∧ ∃ t : Tm .empty Γ τ, trBlock k .empty Γ cx ss e = .ok ⟨τ,t⟩ := by
  exact (chain.line (J := I) (L := K) (fun v => v) (fun v => v)).render seen
    ⟨env,fun bad => by contradiction⟩ ctx
    (fun w u {_ _ _ _ _ _ _} a b c => initial w u a b c.1) (fun a b c => tail a b c.1) depth fuel

theorem term (h last s d sel o e) :
    Renders h last (Value s d sel o e) e (AsTag last o) d := by
  intro ρ ps ws n Γ cx k v seen env
  exact tree_term false _ _ _ _ _ _ _ v.tree seen ⟨env,fun bad => by contradiction⟩

theorem Value.root (tree : Value s d sel o e ρ ps ws n)
    (seen : ∀ m ∈ ps, Read last h last m) :
    Root h e.sp (.def_ (eid last o)) last := by
  exact tree.tree.root seen

theorem Value.render (tree : Value s d sel o e ρ ps ws n)
    (seen : ∀ m ∈ ps, Read last h last m)
    (env : Visible last ρ Γ cx) (ctx : AtHeader h last cx) (fuel : n+d ≤ k) :
    bvAt cx e.sp = none ∧ ∃ τ, AsTag last o τ ∧
      ∃ t : Tm .empty Γ τ, tr k .empty Γ cx e = .ok ⟨τ,t⟩ := by
  exact tree.tree.render seen ⟨env,fun bad => by contradiction⟩ ctx fuel

theorem render_equality (copies h last s l r o sp) :
    Produces copies h last (PairOf copies s l r o) (.mk (.binary .eq l r) sp) (· = .bool) 17 := by
  rintro ρ ps ws n Γ cx k ⟨xs,us,ys,vs,a,b,left,right,rfl,_,rfl⟩ seen env ctx fuel
  obtain ⟨j,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
  obtain ⟨ll,rr⟩ := List.forall_mem_append.mp seen
  obtain ⟨x,τ,u,i,lhs⟩ := left.render ll env ctx (k := j+1) (by omega)
  obtain ⟨y,υ,v,t,rhs⟩ := right.render rr env ctx (k := j) (by omega)
  obtain rfl := u.unique v
  obtain ⟨_,ds,_,rfl⟩ := u
  refine ⟨_,rfl,Tm.eq i t,?_⟩
  rw [tr,ctx.plain.want]
  change trBinary (j+2) .empty Γ cx .eq l r = _
  rw [trBinary]
  simp only [x,y,lhs,Bind.bind,Except.bind,at_sum rhs]
  rfl

theorem render_line {ss sp o l r}
    (chain : Line copies (Tree copies s 16 false) (PairOf copies s l r o) (Sequential.locals h []) ss ps ws n)
    (seen : Final h ps last) (plain : NamedLt.Plain last) (fuel : n+18 ≤ k) :
    ∃ t : Tm .empty (Pipeline.Model.selfTy .int) .bool,
      trBlock k .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) ss
        (.mk (.binary .eq l r) sp) = .ok ⟨.bool,t⟩ := by
  have env : Bound copies last (Sequential.locals h []) (Pipeline.Model.selfTy .int) (NamedLt.bound h last) := by
    constructor
    · intro x w hit
      obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
      have mem : (x,SortTy.tag w) ∈ Sequential.locals h [] := by rw [eq]; simp
      simp [Sequential.locals] at mem
    · intro _ x hit
      obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
      have mem : (x,SortTy.int) ∈ Sequential.locals h [] := by rw [eq]; simp
      simp [Sequential.locals] at mem
  have state : (NamedLt.bound h last).st = last := (Witness.Action.context_frame true h last).1
  have ctx : AtHeader h last (NamedLt.bound h last) :=
    ⟨state,(Witness.Action.context_frame true h last).2,Inventory.context_key true h last,
      by rw [state]; exact plain⟩
  obtain ⟨_,rfl,t,run⟩ := chain.render seen.2 env ctx
    (tree_term copies h last s 16 false) (render_equality copies h last s l r o sp) (by decide) fuel
  exact ⟨t,run⟩

theorem render_pair (h last s l r o sp) :
    Renders h last (Equal s l r o) (.mk (.binary .eq l r) sp) (· = .bool) 17 := by
  intro ρ ps ws n Γ cx k c seen env
  exact render_equality false _ _ _ _ _ _ _ c.pairOf seen ⟨env,fun bad => by contradiction⟩

theorem render_body {ss sp o l r}
    (chain : Spine (Value s 16 false) (Equal s l r o) (Sequential.locals h []) ss ps ws n)
    (seen : Final h ps last) (plain : NamedLt.Plain last) (fuel : n+18 ≤ k) :
    ∃ t : Tm .empty (Pipeline.Model.selfTy .int) .bool,
      trBlock k .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) ss
        (.mk (.binary .eq l r) sp) = .ok ⟨.bool,t⟩ := by
  exact render_line (chain.line (fun v => v.tree) (fun c => c.pairOf)) seen plain fuel

end Pipeline.Surface.Tr.Fragment.TypedChain.Branch
