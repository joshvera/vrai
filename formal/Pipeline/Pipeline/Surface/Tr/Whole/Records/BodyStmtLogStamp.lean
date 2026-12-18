import Pipeline.Surface.Tr.Whole.Records.BodyStmtLogCore

/-! F0019, #440. Stamping computes signatures at declaration scope.
Their types can enqueue other methods before the current method is
appended, so carry the registry from the original lookup. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Log
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory

variable {α β : Type} {r s t : St} {locked : Bool} {u : Nat} {i : ImplItem}

private theorem members {xs : List α} {init : β} {step : α → β → M (ForInStep β)}
    (h : ∀ x ∈ xs, ∀ b, From locked r (step x b)) :
    From locked r (forIn xs init step) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; exact ret
  | cons x xs ih =>
    rw [List.forIn_cons]
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    apply seq (head _)
    intro a
    cases a
    · exact ret
    · exact ih tail

/-- The history starts at the inner scope. The registry still
starts at the earlier lookup, before the loop over impls. -/
private def snapshot (r s : St) :=
  {s with genericImpls := r.genericImpls, builtinImpls := r.builtinImpls, pending := r.pending}

private theorem stampScope {sub ty} {f : M α} (reg : Registered locked r u i)
    (inner : ∀ a, Registered locked a u i → From locked a f) :
    From locked r (Check.inDeclaration u sub (Check.withSelfTy ty f)) := by
  intro s pre v t run
  simp only [Check.inDeclaration,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at run
  obtain ⟨⟨_,z⟩,good,last⟩ := bindResult run
  cases last
  obtain ⟨y,inside,rfl⟩ := Pass.inUnitEffect (Pass.uncatch good (fun _ => ⟨_,rfl⟩))
  simp only [Check.withSubst,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at inside
  obtain ⟨⟨_,_⟩,one,last⟩ := bindResult inside
  cases last
  have h := Pass.uncatch one (fun _ => ⟨_,rfl⟩)
  simp only [Check.withSelfTy,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at h
  obtain ⟨⟨_,_⟩,two,last⟩ := bindResult h
  cases last
  have h := Pass.uncatch two (fun _ => ⟨_,rfl⟩)
  simp only [Check.withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at h
  obtain ⟨⟨_,_⟩,three,last⟩ := bindResult h
  cases last
  have h := Pass.uncatch three (fun _ => ⟨_,rfl⟩)
  simp only [StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at h
  obtain ⟨⟨_,_⟩,four,last⟩ := bindResult h
  cases last
  let a := {s with
    cur := u, within := none, inMono := false, synthetic := false
    tySubst := sub, selfTy? := ty, body := Check.freshBody .fn}
  have before : Progress locked (snapshot r a) a :=
    ⟨⟨rfl,rfl,fun _ => id,fun _ _ => id,fun _ _ => id,fun _ _ => id,fun _ _ h _ => ⟨_,h,rfl⟩⟩,
      rfl,rfl,rfl,(fun _ _ _ => rfl),
      fun e => frame (pre.origins e) (.same rfl rfl rfl) (.same rfl rfl rfl)⟩
  have valid : Registered locked (snapshot r a) u i :=
    fun e P src => reg e P (Registry.Keep.same (s := snapshot r a) (t := r) rfl rfl rfl P src)
  have p := inner _ valid before (Pass.uncatch four (fun _ => ⟨_,rfl⟩))
  exact ⟨pre.toHistory.trans ⟨p.tables,p.ops,p.clean,p.mono,p.instances,p.constants,p.ordinary⟩,
    pre.mode,pre.subst,pre.self,
    (fun k off j => (p.other k (by simp [snapshot,a,owner]) j).trans (pre.other k off j)),
    fun e => frame (p.origins e) (.same rfl rfl rfl) (.same rfl rfl rfl)⟩

private theorem push {mb : Check.Pending} (prior : Progress locked r s)
    (valid : locked = true → ∀ P, Registry.Sources P r → P mb.unit mb.item) :
    Progress locked r {s with pending := s.pending ++ [mb]} :=
  ⟨⟨prior.tables,prior.ops,prior.clean,prior.mono,prior.instances,prior.constants,prior.ordinary⟩,
    prior.mode,prior.subst,prior.self,prior.other,fun h P src =>
      (prior.origins h P src).push (valid h P src)⟩

theorem advance_stampImplAt {n} (ih : Step n) u imp ty sub :
    ∀ locked r, Registered locked r u imp →
      From locked r (Check.stampImplAt (n+1) u imp ty sub) := by
  rw [Check.stampImplAt.eq_def]
  dsimp only
  intro locked r reg
  apply seq (Safe.showTy _ _ _)
  intro name
  apply stampScope reg
  intro a valid
  apply seq
  · apply members
    intro f mem acc s pre v t run
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    dsimp only at run
    split at run
    · obtain ⟨_,_,bad,_⟩ := bindRun run
      contradiction
    obtain ⟨⟨⟩,z,decl,last⟩ := bindRun run
    cases last
    exact push (ih.declareMonoAt _ _ _ locked a pre decl) (fun h P src => valid h P src f mem)
  · intro; exact ret

theorem advance_ensureMonoAt {n} (ih : Step n) a : Safe (Check.ensureMonoAt (n+1) a) := by
  rw [Check.ensureMonoAt.eq_def]
  dsimp only
  intro b r
  apply read
  intro s pre
  split
  · exact ret
  apply seq
  · check_log
  intro _
  apply read
  intro _ _
  split
  · apply read
    intro t before
    split
    · rename_i impls find
      apply seq
      · apply members
        rintro ⟨u,imp⟩ mem acc
        have valid : Registered b r u imp :=
          fun h P src => (before.origins h P src).generic _ _ find _ _ mem
        check_log
      · check_log
    · check_log
  · check_log

theorem advance_pureMethodAt {n} (ih : Step n) a b : Safe (Check.pureMethodAt (n+1) a b) := by
  rw [Check.pureMethodAt.eq_def]
  dsimp only
  intro locked r
  apply seq (Safe.showTy _ _ _)
  intro _
  apply read
  intro _ _
  split
  · exact ret
  apply read
  intro t before
  apply seq
  · apply members
    rintro ⟨u,imp⟩ mem acc
    have valid : Registered locked r u imp :=
      fun h P src => (before.origins h P src).builtin _ _ mem
    dsimp only
    check_log
  · check_log

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Log
