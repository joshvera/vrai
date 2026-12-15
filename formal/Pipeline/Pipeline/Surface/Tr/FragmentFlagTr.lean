import Pipeline.Surface.Tr.FragmentFlagCheck

/-! # Experimental F0019 / #248, consuming the final Boolean resolution table -/

namespace Pipeline.Surface.Tr.Fragment.FlagTail
open _root_.Surface _root_.Surface.Check TypedTLA Mixed LocalTail Sequential CoveredBody
open Scope (VisibleAt Seen)

variable {s : Schema} {h : Header} {ns xs : List String} {ss : List SStmt} {e : SExpr}
  {w : Writes} {n id : Nat} {outer p : Span} {cx : Cx} {Γ : TyEnv}

def Flags (xs : List String) (Γ : TyEnv) (cx : Cx) :=
  ∀ x ∈ xs, cx.locals.lookup x = some (cx.name x) ∧ Γ (cx.name x) = some .bool

theorem Flags.push (a : Flags xs Γ cx) (z : String) :
    Flags (z :: xs) (Γ.extend (cx.name z) .bool) (cx.bind z) := by
  intro y mem
  change ((z,cx.name z) :: cx.locals).lookup y = some (cx.name y) ∧
    Γ.extend (cx.name z) .bool (cx.name y) = some .bool
  by_cases eq : y = z
  · simp [eq,TyEnv.extend]
  · obtain ⟨found,ty⟩ := a y ((List.mem_cons.mp mem).resolve_left eq)
    simp [List.lookup_cons,beq_eq_false_iff_ne.mpr eq,found,TyEnv.extend,ty]

theorem Use.translate (tree : Use xs e w n) (env : Flags xs Γ cx)
    (plain : NamedLt.Plain cx.st) (saved : Seen id cx w) (fuel : Nat) (depth : 2 * n ≤ fuel) :
    ∃ t : Tm .empty Γ .bool, tr fuel .empty Γ cx e = .ok ⟨.bool,t⟩ := by
  induction tree generalizing fuel with
  | path r hit =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨found,ty⟩ := env _ hit
    have res : cx.res r.path = .ok (.local_ r.use.text) := by
      have atRes : cx.resAtRec cx.unit r.path = some (.local_ r.use.text) := saved.2 _ (.head _)
      rw [Cx.res,atRes]; rfl
    refine ⟨⟨.var (cx.name r.use.text),.var ty⟩,?_⟩
    rw [LocalRef.name,tr,plain.want]
    simp only [trPath,Bind.bind,Except.bind,res,found]
    unfold Tm.var
    split <;> rename_i he <;> rw [ty] at he
    · cases he; rfl
    · contradiction
  | neg _ _ ih =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨t,term⟩ := ih saved.tail d (by omega)
    refine ⟨Tm.not t,?_⟩
    rw [tr,plain.want]; simp only [BoolTail.atBool term]; rfl

theorem Suffix.translate (ok : Suffix (· ≤ 16) xs ss e w)
    (env : Flags xs Γ cx) (plain : NamedLt.Plain cx.st) (saved : Seen id cx w)
    (fuel : Nat) (depth : ss.length + 33 ≤ fuel) :
    ∃ t : Tm .empty Γ .bool, trBlock fuel .empty Γ cx ss e = .ok ⟨.bool,t⟩ := by
  induction ok generalizing Γ cx fuel with
  | done tail small =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    obtain ⟨t,run⟩ := tail.translate env plain saved d (by omega)
    refine ⟨t,?_⟩
    rw [trBlock.eq_def]
    exact run
  | step b init small _ ih =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    simp only [List.length_cons] at depth
    obtain ⟨i,run⟩ := init.translate env plain saved.seq.1 d (by omega)
    obtain ⟨t,tail⟩ := ih (env.push b.binder.text) plain saved.seq.2 (d+1) (by omega)
    refine ⟨Tm.letIn (cx.name b.binder.text) i t,?_⟩
    rw [trBlock.eq_def]
    simp only [Sequential.Binding.stmt,trLetValue,run,Bind.bind,Except.bind,tail]
    rfl

theorem Checked.translateAt {level : Nat} (ok : Checked s h ns ss e w)
    (env : VisibleAt h ns Γ cx) (plain : NamedLt.Plain cx.st) (scalar : Scalar s id cx.st)
    (sub : Syntax.Inside outer p) (loc : Syntax.SuffixAt level p ss e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none) (saved : Seen id cx w)
    (fuel : Nat) (depth : ss.length + 50 ≤ fuel) :
    ∃ t : Tm .empty Γ .bool, trBlock fuel .empty Γ cx ss e = .ok ⟨.bool,t⟩ := by
  induction ok generalizing Γ cx p fuel with
  | previous old => exact old.translateAt env plain scalar sub loc safe saved fuel depth
  | step b tree small _ ih =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨l,_,inside,_,r⟩ := binding_at (b := b) loc
    obtain ⟨i,run⟩ := tree.translate env plain scalar (raiseLoc sub l) safe (.inl saved.seq.1)
      d (by omega)
    obtain ⟨t,tail⟩ := ih (env.push b.binder.text) plain scalar (sub.trans inside) r safe
      saved.seq.2 (d+1) (by simp only [List.length_cons] at depth; omega)
    refine ⟨Tm.letIn (cx.name b.binder.text) i t,?_⟩
    rw [trBlock.eq_def]
    simp only [Sequential.Binding.stmt,trLetValue,run,Bind.bind,Except.bind,tail]
    rfl
  | start b tree small more =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain ⟨l,_,_,_,_⟩ := binding_at (b := b) loc
    obtain ⟨i,run⟩ := tree.translate env plain scalar (raiseLoc sub l) safe (.inl saved.seq.1)
      d (by omega)
    have empty : Flags [] Γ cx := by simp [Flags]
    obtain ⟨t,tail⟩ := more.translate (empty.push b.binder.text) plain saved.seq.2 (d+1)
      (by simp only [List.length_cons] at depth; omega)
    refine ⟨Tm.letIn (cx.name b.binder.text) i t,?_⟩
    rw [trBlock.eq_def]
    simp only [Sequential.Binding.stmt,trLetValue,run,Bind.bind,Except.bind,tail]
    rfl

end Pipeline.Surface.Tr.Fragment.FlagTail
