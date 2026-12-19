import Pipeline.Surface.Tr.Whole.Records.BodyEndpointMatchWrite

/-! F0019, #440. A qualified constructor in a pattern can force an
uncached alias. Follow the terminal type check through temporary
pattern locals and bare aliases, retaining the declaration unit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
open _root_.Surface BodyHistory
open _root_.Surface.Check (St M)
open BodyExpr.Lexical (Keeps)

variable {b a z : St} {u d n : Nat} {t : Span}

/-- A cached name does not perform a second check. Carry the actual
miss and its declaration unit back over any earlier scoped visits. -/
theorem AliasWrite.before (write : AliasWrite u t d a) (pre : Pass.Progress true b a) :
    AliasWrite u t d b := by
  obtain ⟨k,te,home,s,v,out,row,progress,miss,rest⟩ := write
  refine ⟨k,te,home,s,v,out,?_,pre.trans progress,miss,rest⟩
  rw [← (pre.tables rfl).names]
  exact row

namespace PatternAlias

/-- Drop temporary pattern bindings only. Alias resolution checks
its target in a fresh body, so this leaves the nested run unchanged. -/
private def clean (s : St) : St := {s with body := Check.freshBody .fn}

private def Replay {α : Type} (f : M α) : Prop :=
  ∀ ⦃s x z⦄, f.run s = .ok (x,z) → f.run (clean s) = .ok (x,clean z)

private theorem attempt {α : Type} (f : M α) (g : Check.Diag → M α) (s : St) :
    (tryCatch f g).run s = tryCatch (f.run s) (fun d => (g d).run s) := rfl

private theorem success {α : Type} (x : α) (g : Check.Diag → Except Check.Diag α) :
    tryCatch (Except.ok x) g = .ok x := rfl

private theorem declaration {α : Type} {f : M α} {i} :
    Replay (Check.inDeclaration i [] f) := by
  intro s x z run
  obtain ⟨out,inner,rfl⟩ := BoundOrigin.declarationExit run
  simp only [Check.inDeclaration,Check.inUnit,Check.withSubst,Check.withSelfTy,Check.withBody,
    StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,StateT.run_pure,attempt]
  erw [inner]
  simp only [success,okBind]
  rfl

private theorem link {j acc} : Replay (Pass.aliasLink d j acc) := by
  intro s x z run
  simp only [Pass.aliasLink,StateT.run_bind,StateT.run_get,pure_bind] at run ⊢
  split at run
  · rename_i id row
    cases run
    simp only [clean,row]; rfl
  · rename_i te home row
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run
    · rename_i ty hit
      cases run
      simp only [clean,row,StateT.run_bind,StateT.run_get,pure_bind,hit]; rfl
    rename_i miss
    have cold : s.aliasTys.get? acc.1 = none := by
      cases h : s.aliasTys.get? acc.1 with
      | none => rfl
      | some v => exact (miss v h).elim
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run
    · obtain ⟨_,_,bad,_⟩ := bindRun run; contradiction
    rename_i ok
    rw [StateT.run_bind,StateT.run_modify,pure_bind] at run
    obtain ⟨next,w,first,rest⟩ := bindRun run
    simp only [clean,row,StateT.run_bind,StateT.run_get,pure_bind,cold,ok,Bool.false_eq_true,↓reduceIte,
      StateT.run_modify]
    erw [declaration first,okBind]
    cases next with
    | some pair => cases pair; cases rest; rfl
    | none =>
      obtain ⟨v,y,last,ret⟩ := bindRun rest
      cases ret
      erw [StateT.run_bind,declaration last,okBind]
      rfl
  · rename_i row
    simp only [Check.q,Check.unit,StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind] at run
    split at run
    · rename_i h
      obtain ⟨res,w,read,tail⟩ := bindRun run
      have scalar : Replay (Check.scalarType? acc.2.1.text) := by
        intro b v a eq
        simp only [Check.scalarType?,Check.q,Check.unit,StateT.run_bind,StateT.run_get,
          StateT.run_pure,pure_bind,clean] at eq ⊢
        split at eq <;> rename_i test <;> simp only [test,Bool.false_eq_true,↓reduceIte] <;>
          cases eq <;> rfl
      simp only [clean,row,Check.q,Check.unit,StateT.run_bind,StateT.run_get,
        StateT.run_pure,pure_bind,h,↓reduceIte]
      erw [scalar read,okBind]
      cases res <;> cases tail
      rfl
    contradiction

private theorem links {ks : List Nat} {acc} :
    Replay (forIn ks acc (Pass.aliasLink d)) := by
  induction ks generalizing acc with
  | nil => rw [List.forIn_nil]; intro _ _ _ h; cases h; rfl
  | cons j ks ih =>
    rw [List.forIn_cons]
    intro s v z run
    obtain ⟨step,w,one,rest⟩ := bindRun run
    rw [StateT.run_bind,link one,okBind]
    cases step with
    | done => cases rest; rfl
    | yield => exact ih rest

private theorem lookup {key x} : Replay (Check.typeNamedAt (d+1) key x) := by
  intro s ty z run
  rw [Check.typeNamedAt.eq_def] at run ⊢
  dsimp only at run ⊢
  obtain ⟨r,w,loop,finish⟩ := bindRun run
  change (forIn [:checkDepth] (key,x,[],none,false) (Pass.aliasLink d)).run s = .ok (r,w) at loop
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop ⊢
  erw [StateT.run_bind,links loop,okBind]
  split at finish
  · rename_i ok
    cases finish
    simp only [ok,↓reduceIte]; rfl
  contradiction

/-- Before the first write, keep the declaration tables indexed
independently of the temporary locals. Once found, retain the original
writer even when a later alternative resolves the same alias. -/
private def Frame (b : St) (u : Nat) (t : Span) (n : Nat) (s : St) : Prop :=
  (∃ d, d + 3 ≤ n ∧ AliasWrite u t d b) ∨
  (s.tyAt.get? (u,t.lo,t.hi) = none ∧ Pass.Progress true b (clean s) ∧ Valid (clean s))

local notation "Tracks" => Keeps (Frame b u t n)

private theorem beginFrame (valid : Valid b) (hit : Written u t b z) : Frame b u t n b := by
  refine .inr ⟨hit.1,?_,?_⟩
  · apply Pass.sameFields <;> first | rfl | exact .same rfl rfl rfl
  unfold Valid clean
  unfold Valid at valid
  checker_index

private theorem named {key x} (le : d + 2 ≤ n) : Tracks (Check.typeNamedAt d key x) := by
  intro s prior ty y run
  cases d with
  | zero => rw [Check.typeNamedAt.eq_1] at run; contradiction
  | succ d =>
    rcases prior with found | ⟨empty,pre,valid⟩
    · exact .inl found
    have replay := lookup run
    by_cases vacant : y.tyAt.get? (u,t.lo,t.hi) = none
    · exact .inr ⟨vacant,pre.trans (((Pass.step _).typeNamedAt _ _).progress replay),
        ((Index.step _).typeNamedAt _ _ (Index.Extent.refl _) valid replay).2.1⟩
    have hit : Written u t (clean s) (clean y) := ⟨empty,vacant⟩
    exact .inl ⟨d,le,(hit.typeNamed valid replay).before pre⟩

private theorem roles {s : St} {roles} (h : Frame b u t n s) :
    Frame b u t n {s with patternRoles := roles} := by
  rcases h with found | ⟨empty,pre,valid⟩
  · exact .inl found
  refine .inr ⟨empty,pre.trans ?_,?_⟩
  · apply Pass.sameFields <;> first | rfl | exact .same rfl rfl rfl
  cases valid
  constructor <;> assumption

open Lean Elab Tactic in
local elab "pattern_alias_effect" : tactic => do
  let g ← getMainGoal
  BodyExpr.Lexical.preserveProof ((``Frame).getPrefix ++ `Safe) (fun goal => do
    if (← observing? goal.assumption).isSome then return
    for sub in ← goal.applyConst ``roles do sub.assumption) g
  replaceMainGoal []

private theorem resolve {path ty} (le : d + 1 ≤ n) :
    Tracks (Check.resolveCtorAt d path ty) := by
  cases d with
  | zero => rw [Check.resolveCtorAt.eq_1]; pattern_alias_effect
  | succ d =>
    have aliases : ∀ k x, Tracks (Check.typeNamedAt d k x) := fun _ _ => named le
    rw [Check.resolveCtorAt.eq_def]
    dsimp only
    unfold Check.variantCtors Check.defOf Check.scopedPath
    pattern_alias_effect

private theorem showType (ty : Check.Ty) : Tracks (Check.showTy ty) := by
  induction ty using Check.showTy.induct <;> rw [Check.showTy] <;>
    (try unfold Check.defOf) <;> pattern_alias_effect

set_option maxHeartbeats 2000000 in
private theorem patterns (d : Nat) (le : d ≤ n) (p : Pattern) ty env :
    Tracks (Check.patternAt d p ty env) := by
  induction d generalizing p ty env with
  | zero => rw [Check.patternAt.eq_1]; pattern_alias_effect
  | succ d ih =>
    have recur := ih (Nat.le_of_succ_le le)
    have ctor : ∀ x y, Tracks (Check.resolveCtorAt d x y) := fun _ _ => resolve le
    have shown : ∀ ty, Tracks (Check.showTy ty) := showType
    have fields : ∀ i fs path xs r sp, Tracks (Check.structPattern i fs path xs r sp) := by
      intros
      unfold Check.structPattern Check.qualify Check.scopedPath Check.defOf
      pattern_alias_effect
    rw [Check.patternAt.eq_def]
    dsimp only
    unfold Check.variantCtors Check.structFields Check.defOf Check.scope Check.enter Check.leave
      Check.bvWant Check.expectTy Check.showQ Check.bind
    pattern_alias_effect

end PatternAlias

/-- The same resolver runs before the fields of a named variant
and during a path lookup, without the outer pattern check. -/
theorem Written.constructorLookup {path w result} (hit : Written u t b z) (valid : Valid b)
    (run : (Check.resolveCtorAt d path w).run b = .ok (result,z)) :
    ∃ k, k + 2 ≤ d ∧ AliasWrite u t k b := by
  have atEnd := PatternAlias.resolve (Nat.le_refl (d+1))
    (PatternAlias.beginFrame valid hit) run
  obtain ⟨k,le,write⟩ := atEnd.resolve_right fun empty => hit.2 empty.1
  exact ⟨k,Nat.le_of_succ_le_succ le,write⟩

/-- Every ordinary type slot first populated during pattern checking
comes from a terminal alias body. The three enclosing calls are the
pattern check, constructor lookup and named type resolution. -/
theorem Written.pattern {p ty env result} (hit : Written u t b z) (valid : Valid b)
    (run : (Check.patternAt d p ty env).run b = .ok (result,z)) :
    ∃ k, k + 3 ≤ d ∧ AliasWrite u t k b := by
  have atEnd := PatternAlias.patterns d (Nat.le_refl _) p ty env
    (PatternAlias.beginFrame valid hit) run
  exact atEnd.resolve_right fun empty => hit.2 empty.1

/-- Classify the first write in the actual match schedule, including
type resolution under alternatives and nested constructor patterns. -/
theorem Written.matchInputs {x xs s w v} (hit : Written u t b z) (valid : Valid b)
    (good : Index.Good (Index.extent b) w)
    (body : (Check.exprBodyAt (d+1) (.mk (.match_ x xs) s) w).run b = .ok (v,z)) :
    ChildWrite u t b z (.mk (.match_ x xs) s) x ∨
    (∃ q e site, Arm.mk q e site ∈ xs ∧ ChildWrite u t b z (.mk (.match_ x xs) s) e) ∨
    ∃ k, k + 3 ≤ d ∧ AliasWrite u t k b := by
  rcases hit.matching valid good body with first | ⟨q,e,site,source,arm | pat⟩
  · exact .inl first
  · exact .inr (.inl ⟨q,e,site,source,arm⟩)
  obtain ⟨_,_,_,_,pre,ready,_,run,write⟩ := pat
  obtain ⟨k,le,alias⟩ := write.pattern ready run
  exact .inr (.inr ⟨k,le,alias.before pre⟩)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
