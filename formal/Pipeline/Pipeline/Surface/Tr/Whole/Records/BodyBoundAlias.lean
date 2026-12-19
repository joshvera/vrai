import Pipeline.Surface.Tr.Whole.Records.BodyBoundConstant

/-! F0019, #440. The alias loop follows bare names before visiting the
terminal type. Locate an inserted bound at that declaration, including
when an import supplies the target of an abstract type. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface BodyHistory
open _root_.Surface.Check (St BoundPayload)

namespace BoundOrigin
variable {s t st : St} {key k : String} {value : BoundPayload} {d : Nat} {x : Ident}

open BodyExpr.Lexical (Keeps) in
private theorem bareRead {a r} (run : (Check.bareAliasStepAt d a).run s = .ok (r,t)) :
    t = s := by
  cases d
  · rw [Check.bareAliasStepAt.eq_1] at run; contradiction
  rename_i n
  suffices Keeps (· = s) (Check.bareAliasStepAt (n+1) a) from this rfl run
  rw [Check.bareAliasStepAt.eq_def]
  unfold Check.qualify Check.scopedPath Check.scalarType? Check.q Check.unit
  lexical_effect

private theorem bareDeclaration {a u r}
    (run : (Check.inDeclaration u [] (Check.bareAliasStepAt d a)).run s = .ok (r,t)) :
    t = s := by
  obtain ⟨z,body,rfl⟩ := declarationExit run
  cases bareRead body
  rfl

/-- A fresh key requires a cache miss at the terminal declaration.
The only state accumulated on the way there is a stack of bare aliases. -/
def AliasWrite (s : St) (d : Nat) (key : String) (value : BoundPayload) (ty : Check.Ty) : Prop :=
  ∃ name target u stack z,
    s.names.get? name = some (.alias target u) ∧ s.aliasTys.get? name = none ∧
    let start := declarationStart {s with aliasStack := name :: (stack ++ s.aliasStack)} u []
    (Check.bareAliasStepAt d target).run start = .ok (none,start) ∧
    (Check.tyAt d target).run start = .ok (ty,z) ∧ Inserted key value start z

private theorem unchanged (hit : Inserted key value s s) : False := by
  cases hit.absent.symm.trans hit.present

set_option maxHeartbeats 1800000 in
private theorem walk {ks : List Nat} {old r}
    (run : (forIn ks (k,x,old,none,false) (Pass.aliasLink d)).run s = .ok (r,t))
    (hit : Inserted key value s t) : AliasWrite s d key value r.2.2.2.1.get! := by
  induction ks generalizing s k x old with
  | nil => rw [List.forIn_nil] at run; cases run; exact (unchanged hit).elim
  | cons a ks ih =>
    rw [List.forIn_cons] at run
    obtain ⟨o,m,one,tail⟩ := bindRun run
    clear run
    simp only [Pass.aliasLink,StateT.run_bind,StateT.run_get,pure_bind] at one
    split at one
    · cases one; cases tail; exact (unchanged hit).elim
    · rename_i target i found
      rw [StateT.run_bind,StateT.run_get,pure_bind] at one
      split at one
      · cases one; cases tail; exact (unchanged hit).elim
      rename_i miss
      have cold : s.aliasTys.get? k = none := by
        cases h : s.aliasTys.get? k with
        | none => rfl
        | some v => exact (miss v h).elim
      rw [StateT.run_bind,StateT.run_get,pure_bind] at one
      split at one
      · obtain ⟨_,_,bad,_⟩ := bindRun one; contradiction
      rw [StateT.run_bind,StateT.run_modify,pure_bind] at one
      obtain ⟨next,z,first,rest⟩ := bindRun one
      cases bareDeclaration first
      cases next with
      | some pair =>
        obtain ⟨j,y⟩ := pair
        cases rest
        obtain ⟨name,te,u,stack,w,row,uncached,write⟩ := ih tail ⟨hit.absent,hit.present⟩
        refine ⟨name,te,u,stack ++ [k],w,row,uncached,?_⟩
        rw [List.append_assoc]
        exact write
      | none =>
        obtain ⟨v,w,last,ret⟩ := bindRun rest
        cases ret; cases tail
        have inserted : Inserted key value {s with aliasStack := k :: s.aliasStack} t :=
          ⟨hit.absent,hit.present⟩
        obtain ⟨z,checked,new⟩ := inserted.declaration last
        obtain ⟨_,bare,_⟩ := declarationExit first
        cases bareRead bare
        exact ⟨k,target,i,[],z,found,cold,bare,checked,new⟩
    · obtain ⟨_,_,qrun,tailRun⟩ := bindRun one
      cases qrun
      split at tailRun
      · obtain ⟨_,_,sr,rest⟩ := bindRun tailRun
        split at rest
        · cases rest; cases tail
          have pureState {name result s m} (eq : (Check.scalarType? name).run s = .ok (result,m)) :
              m = s := by
            simp only [Check.scalarType?,StateT.run_bind,StateT.run_get,pure_bind,Check.q,Check.unit,
              StateT.run_pure] at eq
            split at eq <;> cases eq <;> rfl
          cases pureState sr
          exact (unchanged hit).elim
        · obtain ⟨_,_,bad,_⟩ := bindRun rest; contradiction
      · obtain ⟨_,_,bad,_⟩ := bindRun tailRun; contradiction

theorem Inserted.typeNamed {ty} (hit : Inserted key value s t)
    (run : (Check.typeNamedAt (d+1) k x).run s = .ok (ty,t)) :
    AliasWrite s d key value ty := by
  rw [Check.typeNamedAt.eq_def] at run
  dsimp only at run
  obtain ⟨r,z,loop,finish⟩ := bindRun run
  change (forIn [:checkDepth] (k,x,[],none,false) (Pass.aliasLink d)).run s = .ok (r,z) at loop
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
  split at finish
  · cases finish
    exact walk loop ⟨hit.absent,hit.present⟩
  · contradiction

theorem Inserted.named {ty} (hit : Inserted key value s t)
    (run : (Check.namedTypeAt (d+2) x).run s = .ok (ty,t)) :
    AliasWrite s d key value ty := by
  rw [Check.namedTypeAt.eq_def] at run
  dsimp only at run
  obtain ⟨_,_,read,next⟩ := bindRun run
  cases read
  exact hit.typeNamed next

/-- The owner prelude of a queued visit cannot contribute a bound.
An ordinary owner's write comes from resolving a cold alias. -/
theorem JobSource.resolve {v : Visit} (site : JobSource v key value) :
    (∃ ty, AliasWrite (v.job.localState v.before) (checkDepth - 2) key value ty) ∨
    ∃ q d, blockAt v = some q ∧ (checkBlock q.sig q.item).run q.start = .ok ((),d) ∧
      Inserted key value q.start d := by
  cases site with
  | owner _ run hit => exact .inl ⟨_,hit.named (d := checkDepth - 2) run⟩
  | body atBlock run hit => exact .inr ⟨_,_,atBlock,run,hit⟩

end BoundOrigin

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
