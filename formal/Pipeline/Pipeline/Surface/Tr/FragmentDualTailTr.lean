import Pipeline.Surface.Tr.FragmentDualTailCheck

/-! # Experimental F0019 / #248, typed translation under mixed shadowing -/

namespace Pipeline.Surface.Tr.Fragment.DualTail
open _root_.Surface _root_.Surface.Check TypedTLA Mixed LocalTail Sequential CoveredBody
open Scope (VisibleAt Seen)
open CompareGuards (view)

variable {s : Schema} {h : Header} {ρ : Context} {ss : List SStmt} {e : SExpr}
  {w : Writes} {n id : Nat} {outer p : Span} {cx : Cx} {Γ : TyEnv} {k : Kind}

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

theorem Value.translate (a : Value ρ k e w n) (env : Env h ρ Γ cx)
    (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (loc : Syntax.Located outer e) (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none)
    (saved : Seen id cx w) (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t : Tm .empty Γ (target k), tr fuel .empty Γ cx e = .ok ⟨target k,t⟩ := by
  cases a with
  | num v => exact (number v).translate env.numbers plain scalar loc safe (.inl saved) fuel depth
  | test v => exact (DualTail.test v).translate env.numbers plain scalar loc safe (.inl saved) fuel depth
  | flag v => exact v.translate (env.locals .flag) plain loc safe (.inl saved) fuel depth

theorem Chain.translate {level : Nat} (ok : Chain (· ≤ 16) ρ ss e w)
    (env : Env h ρ Γ cx) (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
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

end Pipeline.Surface.Tr.Fragment.DualTail
