import Pipeline.Surface.Tr.FragmentDualTailCheck

/-! # Experimental F0019 / #248, typed translation under mixed shadowing -/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check TypedTLA Mixed LocalTail Sequential CoveredBody
open Scope (VisibleAt Seen)
open CompareGuards (view)

variable {s : Schema} {h : Header} {ρ : DualTail.Context} {ss : List SStmt} {e : SExpr}
  {w f : Writes} {n id : Nat} {outer p : Span} {cx : Cx} {Γ : TyEnv} {k : DualTail.Kind}

namespace DualTail

def target : Kind → TypedTLA.Ty
  | .num => .int
  | .flag => .bool

structure Env (h : Header) (ρ : Context) (Γ : TyEnv) (cx : Cx) : Prop where
  base : VisibleAt (view h) [] Γ cx
  locals : ∀ j, ∀ y ∈ ρ j, cx.locals.lookup y = some (cx.name y) ∧
    Γ (cx.name y) = some (target j)

theorem Env.push (a : Env h ρ Γ cx) (x : String) (k : Kind) :
    Env h (push ρ x k) (Γ.extend (cx.name x) (target k)) (cx.bind x) := by
  refine ⟨⟨by simp [Sequential.Visible],?_,a.base.receiver,fun _ _ bad => by contradiction⟩,?_⟩
  · have apart : "self" ≠ cx.name x := by
      intro same
      have dot : '.' ∈ "self".toList := by rw [same]; simp [Cx.name]
      exact (by decide : '.' ∉ "self".toList) dot
    simp [TyEnv.extend,a.base.state,apart]
  intro j y hit
  change ((x,cx.name x) :: cx.locals).lookup y = some (cx.name y) ∧
    Γ.extend (cx.name x) (target k) (cx.name y) = some (target j)
  rcases push_hit hit with ⟨rfl,rfl⟩ | ⟨ne,mem⟩
  · simp [TyEnv.extend]
  · obtain ⟨found,ty⟩ := a.locals j y mem
    have apart : cx.name y ≠ cx.name x := fun bad => ne ((String.append_right_inj _).mp bad)
    simp [List.lookup_cons,beq_eq_false_iff_ne.mpr ne,found,TyEnv.extend,ty,apart]

theorem Env.numbers (a : Env h ρ Γ cx) : VisibleAt (view h) (ρ .num) Γ cx :=
  ⟨a.locals .num,a.base.state,a.base.receiver,fun _ _ bad => by contradiction⟩

end DualTail

namespace Fusion
open DualTail (empty target)
open BoolTail (atBool)

/-- In a flattened left child the translator still descends through
the syntax, but the child's root need not have a type recording. -/
theorem Formula.translate (tree : Formula ρ e w f n)
    (env : DualTail.Env h ρ Γ cx) (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (ok : Syntax.Located outer e) (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none)
    (saved : Seen id cx w ∨ Seen id cx f) (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t : Tm .empty Γ .bool, tr fuel .empty Γ cx e = .ok ⟨.bool,t⟩ := by
  induction tree generalizing fuel with
  | wrapped sp cmp _ left right =>
    exact (Wrapped.Test.compare sp cmp left.trace right.trace).translate
      env.numbers plain scalar ok safe (or_self_iff.mp saved) fuel depth
  | test cmp =>
    exact (DualTail.test cmp).translate env.numbers plain scalar ok safe saved fuel depth
  | path r hit =>
    exact (FlagTail.Use.path r hit).translate (env.locals .flag) plain (or_self_iff.mp saved) fuel (by omega)
  | lit b =>
    cases fuel with
    | zero => contradiction
    | succ =>
      refine ⟨Tm.boolLit b,?_⟩
      rw [tr,plain.want]; rfl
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
  | @equal l r _ _ _ _ _ _ _ _ _ il ir =>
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
  | @conj l r _ _ _ _ _ _ _ _ _ il ir =>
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

theorem Value.translate (a : Value ρ k e w n) (env : DualTail.Env h ρ Γ cx)
    (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (loc : Syntax.Located outer e) (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none)
    (saved : Seen id cx w) (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t : Tm .empty Γ (target k), tr fuel .empty Γ cx e = .ok ⟨target k,t⟩ := by
  cases k with
  | num =>
    obtain ⟨_,tree⟩ := Value.numeric.mp a
    exact tree.trace.translate env.numbers plain scalar loc safe (.inl saved) fuel depth
  | flag =>
    cases a with | flag v =>
    exact v.translate env plain scalar loc safe (.inl saved) fuel depth

theorem Chain.translate {level : Nat} (ok : Chain (· ≤ 16) ρ ss e w)
    (env : DualTail.Env h ρ Γ cx) (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (sub : Syntax.Inside outer p) (loc : Syntax.SuffixAt level p ss e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none) (saved : Seen id cx w)
    (fuel : Nat) (depth : ss.length + 49 ≤ fuel) :
    ∃ t : Tm .empty Γ .bool, trBlock fuel .empty Γ cx ss e = .ok ⟨.bool,t⟩ := by
  induction ok generalizing Γ cx p fuel with
  | done tail small =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    obtain ⟨t,run⟩ := tail.translate env plain scalar (raiseLoc sub loc.nil) safe saved d (by omega)
    refine ⟨t,?_⟩
    rw [trBlock.eq_def]
    exact run
  | step b init small _ ih =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    simp only [List.length_cons] at depth
    obtain ⟨l,_,inside,_,r⟩ := binding_at (b := b) loc
    obtain ⟨i,run⟩ := init.translate env plain scalar (raiseLoc sub l) safe saved.seq.1 d (by omega)
    obtain ⟨t,tail⟩ := ih (env.push b.binder.text _) plain scalar (sub.trans inside) r safe
      saved.seq.2 (d+1) (by omega)
    refine ⟨Tm.letIn (cx.name b.binder.text) i t,?_⟩
    rw [trBlock.eq_def]
    simp only [Sequential.Binding.stmt,trLetValue,run,Bind.bind,Except.bind,tail]
    rfl

end Fusion

namespace DualTail

theorem Value.translate (a : Value ρ k e w n) (env : Env h ρ Γ cx)
    (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (loc : Syntax.Located outer e) (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none)
    (saved : Seen id cx w) (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t : Tm .empty Γ (target k), tr fuel .empty Γ cx e = .ok ⟨target k,t⟩ :=
  (Fusion.Value.lift a).translate env plain scalar loc safe saved fuel depth

theorem Chain.translate {level : Nat} (ok : Chain (· ≤ 16) ρ ss e w)
    (env : Env h ρ Γ cx) (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (sub : Syntax.Inside outer p) (loc : Syntax.SuffixAt level p ss e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none) (saved : Seen id cx w)
    (fuel : Nat) (depth : ss.length + 49 ≤ fuel) :
    ∃ t : Tm .empty Γ .bool, trBlock fuel .empty Γ cx ss e = .ok ⟨.bool,t⟩ :=
  (Fusion.Chain.lift ok).translate env plain scalar sub loc safe saved fuel depth

theorem Checked.translateAt {level : Nat} (ok : Checked s (view h) ss e w)
    (env : VisibleAt (view h) [] Γ cx) (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (sub : Syntax.Inside outer p) (loc : Syntax.SuffixAt level p ss e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none) (saved : Seen id cx w)
    (fuel : Nat) (depth : ss.length + 50 ≤ fuel) :
    ∃ t : Tm .empty Γ .bool, trBlock fuel .empty Γ cx ss e = .ok ⟨.bool,t⟩ := by
  cases ok with
  | previous old => exact old.translateAt env plain scalar sub loc safe saved fuel depth
  | mixed chain =>
    exact chain.translate ⟨env,by simp [empty]⟩ plain scalar sub loc safe saved fuel (by omega)

end DualTail

namespace Fusion
open DualTail (empty)

theorem Checked.translateAt {level : Nat} (ok : Checked s (view h) ss e w)
    (env : VisibleAt (view h) [] Γ cx) (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (sub : Syntax.Inside outer p) (loc : Syntax.SuffixAt level p ss e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none) (saved : Seen id cx w)
    (fuel : Nat) (depth : ss.length + 50 ≤ fuel) :
    ∃ t : Tm .empty Γ .bool, trBlock fuel .empty Γ cx ss e = .ok ⟨.bool,t⟩ := by
  cases ok with
  | previous old => exact old.translateAt env plain scalar sub loc safe saved fuel depth
  | mixed chain =>
    exact chain.translate ⟨env,by simp [empty]⟩ plain scalar sub loc safe saved fuel (by omega)

end Fusion

end Pipeline.Surface.Tr.Fragment
