import Pipeline.Surface.Tr.Whole.Records.BodyExprAddress
import Pipeline.Surface.Tr.Whole.Records.BodyExprLexical

/-! #440. Track the impl that supplies a pending method, including the
classification that excludes it from the direct headers. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.Registry
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)
open Lexical (Keeps seq ret)

variable {st s t : St} {u : Nat} {imp : ImplItem} {f : FnItem} {n : Nat}

/-- The final header pass ignores this impl at its own unit. -/
def Stamped (st : St) (u : Nat) (imp : ImplItem) : Prop :=
  BodyHistory.Pass.HasImpl st.units u imp ∧
  (Check.monoImpl imp).run {st with cur := u} = .ok (true,{st with cur := u})

def Origin (st : St) (u : Nat) (f : FnItem) : Prop :=
  ∃ imp, Stamped st u imp ∧ f ∈ imp.items

theorem Origin.notDirect (src : Origin st u f) : ¬ DirectSource st u f := by
  obtain ⟨imp,⟨⟨_,mem⟩,yes⟩,method⟩ := src
  intro direct
  have no := direct imp mem method
  rw [yes] at no
  cases no

/-- Registry lookups supply impls. Pending entries remember which
registered impl supplied their source method. -/
def Indexed (st s : St) : Prop :=
  (∀ k is, s.genericImpls.get? k = some is → ∀ u j, (u,j) ∈ is → Stamped st u j) ∧
  (∀ u j, (u,j) ∈ s.builtinImpls → Stamped st u j) ∧
  (∀ job ∈ s.pending, Origin st job.unit job.item)

theorem Indexed.push {job : Check.Pending} (prior : Indexed st s)
    (src : Origin st job.unit job.item) :
    Indexed st {s with pending := s.pending ++ [job]} := by
  refine ⟨prior.1,prior.2.1,?_⟩
  intro x mem
  rcases List.mem_append.mp mem with old | last
  · exact prior.2.2 x old
  · cases List.mem_singleton.mp last; exact src

theorem Indexed.pop {job : Check.Pending} {rest} (prior : Indexed st s)
    (head : s.pending = job :: rest) :
    Origin st job.unit job.item ∧ Indexed st {s with pending := rest} :=
  ⟨prior.2.2 job (by rw [head]; exact .head _),prior.1,prior.2.1,
    fun x mem => prior.2.2 x (by rw [head]; exact .tail _ mem)⟩

private theorem members {α β : Type} {xs : List α} {init : β}
    {step : α → β → M (ForInStep β)} (each : ∀ a ∈ xs, ∀ b, Keeps (Indexed st) (step a b)) :
    Keeps (Indexed st) (forIn xs init step) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; exact ret
  | cons x xs ih =>
    rw [List.forIn_cons]
    obtain ⟨hx,tail⟩ := List.forall_mem_cons.mp each
    apply seq (hx _)
    intro r; cases r
    · exact ret
    · exact ih tail

open Lean Elab Tactic in
elab "registry_effect" : tactic => do
  let g ← getMainGoal
  Lexical.preserveProof ((``Indexed).getPrefix ++ `Safe) (fun goal => goal.assumption) g
  replaceMainGoal []

local notation "Tracks" => Keeps (Indexed st)

theorem Safe.defOf a : Tracks (Check.defOf a) := by unfold Check.defOf; registry_effect

theorem Safe.showTy (t : Check.Ty) : Tracks (Check.showTy t) := by
  induction t using Check.showTy.induct <;> rw [Check.showTy] <;> registry_effect

variable {α : Type} {work : M α}
theorem Safe.inUnit {x} (h : Tracks work) : Tracks (Check.inUnit x work) := by
  unfold Check.inUnit; registry_effect

theorem Safe.withBody {x} (h : Tracks work) : Tracks (Check.withBody x work) := by
  unfold Check.withBody; registry_effect

theorem Safe.withSubst {x} (h : Tracks work) : Tracks (Check.withSubst x work) := by
  unfold Check.withSubst; registry_effect

theorem Safe.withSelfTy {x} (h : Tracks work) : Tracks (Check.withSelfTy x work) := by
  unfold Check.withSelfTy; registry_effect

theorem Safe.inDeclaration {u sub} (h : Tracks work) : Tracks (Check.inDeclaration u sub work) := by
  unfold Check.inDeclaration; registry_effect

theorem stamp (valid : Stamped st u imp)
    (declare : ∀ k o f, Tracks (Check.declareMonoAt n k o f)) o sub :
    Tracks (Check.stampImplAt (n+1) u imp o sub) := by
  rw [Check.stampImplAt.eq_def]
  dsimp only
  apply seq (Safe.showTy _)
  intro name
  apply Safe.inDeclaration
  apply Safe.withSelfTy
  apply seq
  · apply members
    intro f mem acc a pre v b run
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    dsimp only at run
    split at run
    · obtain ⟨_,_,bad,_⟩ := bindRun run
      contradiction
    · obtain ⟨⟨⟩,z,one,rest⟩ := bindRun run
      cases rest
      exact (declare _ _ _ pre one).push ⟨imp,valid,mem⟩
  · registry_effect

/-- These are the only two recursive calls needed to dispatch an impl. -/
structure Dispatch (st : St) (n : Nat) : Prop where
  matchPatAt : ∀ a b c d e, Keeps (Indexed st) (Check.matchPatAt n a b c d e)
  stampImplAt : ∀ u imp o sub, Stamped st u imp →
    Keeps (Indexed st) (Check.stampImplAt n u imp o sub)

theorem ensure (prev : Dispatch st n) a : Tracks (Check.ensureMonoAt (n+1) a) := by
  rw [Check.ensureMonoAt.eq_def]
  dsimp only
  apply Lexical.read
  intro s pre
  split
  · exact ret
  apply seq
  · registry_effect
  intro _
  apply Lexical.read
  intro _ _
  split
  · apply Lexical.read
    intro t before
    split
    · rename_i impls find
      apply seq
      · apply members
        rintro ⟨u,imp⟩ mem acc
        have valid := before.1 _ _ find u imp mem
        have matchPat := prev.matchPatAt
        have stamped := fun o sub => prev.stampImplAt u imp o sub valid
        registry_effect
      · registry_effect
    · registry_effect
  · registry_effect

theorem builtin (prev : Dispatch st n) a b : Tracks (Check.pureMethodAt (n+1) a b) := by
  rw [Check.pureMethodAt.eq_def]
  dsimp only
  apply seq (Safe.showTy _)
  intro _
  apply Lexical.read
  intro _ _
  split
  · exact ret
  apply Lexical.read
  intro t before
  apply seq
  · apply members
    rintro ⟨u,imp⟩ mem acc
    have valid := before.2.1 u imp mem
    have matchPat := prev.matchPatAt
    have stamped := fun o sub => prev.stampImplAt u imp o sub valid
    dsimp only
    registry_effect
  · registry_effect


open BodyHistory BodyHistory.Slots

/-- A drain removes each job before checking it. Its source is still
available from the pre-pop index, even if the check queues more jobs. -/
def Log (st s : St) (xs : List Visit) : Prop :=
  Indexed st s ∧ ∀ v ∈ xs, Origin st (home v.job) v.job.item

theorem Log.drain {xs ys : List Visit} (prior : Log st s xs)
    (jobs : ∀ j : Job, Keeps (Indexed st) j.check)
    (run : (queue n).run s = .ok (ys,t)) (all : ∀ v ∈ ys, Completed v) :
    Log st t (xs ++ ys) := by
  refine (BodyHistory.drain (P := Log st) (Q := Completed) ?_ run prior all).2
  intro b prev mb ms z pop before done
  obtain ⟨src,rest⟩ := before.1.pop pop
  refine ⟨jobs (.instanceOf mb) rest done,
    List.forall_mem_append.mpr ⟨before.2,?_⟩⟩
  intro v mem
  cases List.mem_singleton.mp mem
  exact src

/-- Only formula-shaped source syntax can survive the direct header
test when the schedule preserves registered origins. -/
theorem formulaOnly {rs sp key} (selected : BodyLimits.roots st = .ok rs)
    (origins : ∀ {g m} (h : History g m st) (p : Phases h), Log st p.drained (p.early ++ p.late))
    (overlap : QueuedOverlap st key u sp) : DirectApart st u sp := by
  obtain ⟨_,_,h,v,q,mem,hit,gen,rfl,_,_,_,cases'⟩ := overlap
  rcases cases' with form | ⟨_,_,direct⟩
  · exact form.2
  obtain ⟨p⟩ := phases h
  have row := lines p (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
  rw [(row.block _ hit).2.1] at direct
  exact False.elim (((origins h p).2 _ (generatedMember p mem gen)).notDirect direct)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.Registry
