import Pipeline.Surface.Tr.FragmentSortedGuard

/-! # Experimental F0019 / #248, Boolean formulas in typed initializers -/

namespace Pipeline.Surface.Tr.Fragment.LinkTail
open _root_.Surface LocalTail

/-- Charge the longest Boolean path against the nodes of the independently
inferred initializer, including both the group and its empty block. -/
theorem Formula.nodes {xs e w f n} (tree : Formula xs e w f n)
    {s m d env want t} (run : expr s m d env false want e = some t) : n ≤ t.size.nodes := by
  induction tree generalizing d want t with
  | path r _ =>
    cases r
    unfold LocalRef.name at run
    cases d with
    | zero => contradiction
    | succ =>
      rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,_,rfl⟩ := run
      simp [leaf,node]
  | lit =>
    cases d with
    | zero => contradiction
    | succ =>
      rw [expr] at run
      simp only [pure,Option.some.injEq] at run
      obtain ⟨_,_,rfl⟩ := run
      simp [leaf,node]
  | neg _ _ ih =>
    cases d with
    | zero => contradiction
    | succ =>
      rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,sub,_,_,rfl⟩ := run
      have bound := ih sub
      simp [node]; omega
  | group _ _ _ ih =>
    cases d with
    | zero => contradiction
    | succ =>
      rw [expr] at run
      simp only [block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
        Option.bind_eq_some_iff,Option.some.injEq] at run
      obtain ⟨_,⟨_,sub,rfl⟩,rfl⟩ := run
      have bound := ih sub
      simp [node]; omega
  | equal _ _ _ il ir | conj _ _ _ il ir =>
    cases d with
    | zero => contradiction
    | succ =>
      obtain ⟨_,_,_,_,l,r,_,size,_⟩ := Operands.sizes_of run
      have left := il l
      have right := ir r
      simp [size,node]; omega

end Pipeline.Surface.Tr.Fragment.LinkTail

namespace Pipeline.Surface.Tr.Fragment.Sorted
open _root_.Surface LocalTail Mixed
open Series (Info Parse)
open DualTail (Context Kind)

def flagInfo (w : Writes) (n : Nat) : Info := ⟨w,w,n⟩

/-- Preserve a separate flattened trace for a left conjunction. Boolean
equality uses the checker probe order even inside an initializer. -/
def formula : Nat → Parse
  | 0 => fun _ _ => none
  | d+1 => fun ρ e => match e with
    | .mk (.bool _) sp => some (flagInfo ⟨[(sp,.flag)],[]⟩ 1)
    | .mk (.path ⟨[x],p⟩) sp =>
      if x.text ∈ ρ .flag then some (flagInfo (Series.flag ⟨x,p,sp⟩) 1) else none
    | .mk (.unary .not e) sp | .mk (.block (.mk [] e _)) sp => do
      let a ← formula d ρ e
      return flagInfo (a.marks.mark sp .flag) (a.height+1)
    | .mk (.binary .eq l r) sp => do
      let a ← formula d ρ l
      let b ← formula d ρ r
      return flagInfo ((Wrapped.order 16 l r a.marks b.marks).mark sp .flag) (max a.height b.height+1)
    | .mk (.binary .and l r) sp => do
      let a ← formula d ρ l
      let b ← formula d ρ r
      let chain := a.flat.thenWrite b.marks
      return ⟨chain.mark sp .flag,chain,max a.height b.height+1⟩
    | _ => none

variable {ρ : Context} {e : SExpr} {a : Info} {d : Nat}

theorem formula_sound (run : formula d ρ e = some a) :
    LinkTail.Formula (ρ .flag) e a.marks a.flat a.height ∧ a.height ≤ d := by
  induction d generalizing e a with
  | zero => contradiction
  | succ d ih =>
    rw [formula] at run
    dsimp only at run
    split at run
    · cases run
      exact ⟨.lit _ _,Nat.succ_le_succ (Nat.zero_le _)⟩
    · rename_i x p sp
      split at run <;> try contradiction
      rename_i hit
      cases run
      exact ⟨.path ⟨x,p,sp⟩ hit,Nat.succ_le_succ (Nat.zero_le _)⟩
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,sub,rfl⟩ := run
      exact ⟨.neg _ (ih sub).1,Nat.succ_le_succ (ih sub).2⟩
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,sub,rfl⟩ := run
      exact ⟨.group _ _ (ih sub).1,Nat.succ_le_succ (ih sub).2⟩
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,l,_,r,rfl⟩ := run
      exact ⟨.equal _ (ih l).1 (ih r).1,Nat.succ_le_succ (Nat.max_le.mpr ⟨(ih l).2,(ih r).2⟩)⟩
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,l,_,r,rfl⟩ := run
      exact ⟨.conj _ (ih l).1 (ih r).1,Nat.succ_le_succ (Nat.max_le.mpr ⟨(ih l).2,(ih r).2⟩)⟩
    · contradiction

theorem formula_value (run : formula 16 ρ e = some a) : Value .flag ρ e a := by
  obtain ⟨tree,small⟩ := formula_sound run
  have lifted := Fusion.Formula.lift (ρ := ρ) tree
  exact {
    size := fun ok => tree.nodes ok
    range := fun loc => (tree.ranges loc).1
    run := fun loc slots fuel ctx => ⟨none,none,((lifted.runs small loc).1 slots fuel ctx).1⟩
    translate := fun env plain scalar loc safe seen => lifted.translate env plain scalar loc safe (.inl seen)
  }

/-- Prefer every existing numeric or atomic choice. Only an unrecognized
initializer is retried as a Boolean formula in the same incoming scope. -/
def pickFormula (num : Parse) (ρ : Context) (e : SExpr) : Option (Kind × Info) :=
  match choose num ρ e with
  | some u => some u
  | none => (formula 16 ρ e).map (Prod.mk .flag)

theorem pickFormula_sound {num : Parse} {j}
    (nums : ∀ {σ x b}, num σ x = some b → Value .num σ x b)
    (ok : pickFormula num ρ e = some (j,a)) : Value j ρ e a := by
  unfold pickFormula at ok
  split at ok
  · rename_i run
    cases ok
    exact choose_sound nums run
  · obtain ⟨_,run,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    exact formula_value run

def formulas : Initializers := ⟨pickFormula,fun nums ok => pickFormula_sound nums ok⟩

end Pipeline.Surface.Tr.Fragment.Sorted
