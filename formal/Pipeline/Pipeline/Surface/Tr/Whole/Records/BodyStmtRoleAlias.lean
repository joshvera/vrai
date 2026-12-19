import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleWalk
import Pipeline.Surface.Tr.Whole.Records.BodyStmtWindowEntry

/-! F0019, #440. Separate the declaration that checks an alias target
from the read-only probes and cache writes around it. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyHistory (bindRun bindResult)
open BodyHistory.Pass (inUnitEffect uncatch)
open BodyHistory.RecordingFrame BodyHistory.Slots

variable {c : Cx} {sp : Span} {k : Focus} {d home : Nat} {b z : St}
  {target : _root_.Surface.TypeExpr} {α : Type}

namespace Alias

def enter (home : Nat) (s : St) : St :=
  { s with
    within := none, inMono := false, synthetic := false, cur := home,
    tySubst := [], selfTy? := none, body := Check.freshBody .fn }

def restore (b s : St) : St :=
  { s with
    body := b.body, selfTy? := b.selfTy?, tySubst := b.tySubst,
    cur := b.cur, within := b.within, inMono := b.inMono, synthetic := b.synthetic }

/-- Project both ends of a successful declaration call. Restoration
keeps the inner tables, including observations made in a range bound. -/
theorem declared {f : M α} {x : α} {sub}
    (run : (Check.inDeclaration home sub f).run b = .ok (x,z)) :
    ∃ m, f.run { enter home b with tySubst := sub } = .ok (x,m) ∧ z = restore b m := by
  simp only [Check.inDeclaration,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at run
  obtain ⟨⟨_,_⟩,scope,last⟩ := bindResult run
  cases last
  obtain ⟨_,sub,rfl⟩ := inUnitEffect (uncatch scope (fun _ => ⟨_,rfl⟩))
  simp only [Check.withSubst,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at sub
  obtain ⟨⟨_,_⟩,inside,last⟩ := bindResult sub
  cases last
  have self := uncatch inside (fun _ => ⟨_,rfl⟩)
  simp only [Check.withSelfTy,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at self
  obtain ⟨⟨_,_⟩,call,last⟩ := bindResult self
  cases last
  have body := uncatch call (fun _ => ⟨_,rfl⟩)
  simp only [Check.withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at body
  obtain ⟨⟨_,_⟩,work,last⟩ := bindResult body
  cases last
  exact ⟨_,uncatch work (fun _ => ⟨_,rfl⟩),rfl⟩

theorem probe {x} (run : (Check.inDeclaration home []
    (Check.bareAliasStepAt d target)).run b = .ok (x,z)) :
    (Check.bareAliasStepAt d target).run (enter home b) = .ok (x,enter home b) ∧ z = b := by
  obtain ⟨m,inner,rfl⟩ := declared run
  have query : BodyExpr.Lexical.Keeps (fun s => s = enter home b)
      (Check.bareAliasStepAt d target) := by
    cases d with
    | zero => intro _ _ _ _ r; rw [Check.bareAliasStepAt] at r; contradiction
    | succ d =>
      rw [Check.bareAliasStepAt.eq_def]
      dsimp only
      unfold Check.qualify Check.scopedPath Check.scalarType? Check.q Check.unit
      lexical_effect
  cases query rfl inner
  exact ⟨inner,rfl⟩

def push (key : String) (b : St) := { b with aliasStack := key :: b.aliasStack }

private theorem scopedCheck {f : M α} {y} (run : f.run b = .ok (y,z))
    (keep : Backed c b → Backed c z ∧ Interval c sp b z) :
    CommittedInterval (scopedRole c sp) b z := by
  refine .checked run ?_
  intro x a other src
  cases Except.ok.inj (other.symm.trans run)
  exact ⟨(keep src).1,fun _ => (keep src).2⟩

private theorem pushed {key} :
    CommittedInterval (scopedRole c sp) b (push key b) := by
  apply scopedCheck (f := modify (push key)) (y := ()) rfl
  intro src
  refine ⟨?_,unchanged (f := modify (push key)) (y := ()) rfl rfl⟩
  intro pos h
  have q := src pos h
  exact ⟨q.names,q.consts,q.structs,q.types,q.impls,q.builtin,q.model,q.specs,q.calls,q.files⟩

/-- Only the terminal link of an uncached chain checks a type. The
bare probe and the type check use the identical declaration input. -/
def Targets (c : Cx) (sp : Span) (k : Focus) (d : Nat) : Prop :=
  ∀ i, i+2 < d → ∀ {b key target home m t},
    Ready c k b → b.names.get? key = some (.alias target home) →
    b.aliasTys.get? key = none → b.aliasStack.contains key ≠ true →
    Good (quiet k.key home) target → Good ((site c sp).home home) target →
    let a := enter home (push key b)
    Ready c (quiet k.key home) a → Tables (site c sp) a →
    (Check.bareAliasStepAt i target).run a = .ok (none,a) →
    (Check.tyAt i target).run a = .ok (t,m) → Interval c sp a m

theorem Targets.visit {i key t} (targets : Targets c sp k d)
    (support : Tables (site c sp) c.st) (limit : d ≤ checkDepth+3)
    (lt : i+2 < d) (active : Active k b)
    (decl : b.names.get? key = some (.alias target home))
    (miss : b.aliasTys.get? key = none) (fresh : b.aliasStack.contains key ≠ true)
    (stop : (Check.bareAliasStepAt i target).run (enter home (push key b)) =
      .ok (none,enter home (push key b)))
    (run : (Check.inDeclaration home [] (Check.tyAt i target)).run (push key b) = .ok (t,z)) :
    Active k z ∧ CommittedInterval (scopedRole c sp) b z := by
  have src : Good (quiet k.key home) target := active.sources.names _ _ decl
  have ready : Active k (push key b) :=
    ⟨active.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,active.mode⟩
  have body := Walks.declarationType (BodyQuant.wantPassive _) (BodyQuant.wantValues _)
    (Want.localRules k).bound i (by omega) home target src
  refine ⟨(Walks.inDeclaration (BodyQuant.wantPassive _) body run ready).1,?_⟩
  obtain ⟨m,inside,rfl⟩ := declared run
  have opened : Active (quiet k.key home) (enter home (push key b)) :=
    ⟨ready.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,rfl⟩
  refine .seq pushed (scopedCheck run ?_)
  intro backed
  have sites : Backed c b := by
    intro pos h
    have q := backed pos h
    exact ⟨q.names,q.consts,q.structs,q.types,q.impls,q.builtin,q.model,q.specs,q.calls,q.files⟩
  have localSites : Backed c (enter home (push key b)) := by
    intro pos h
    have q := backed pos h
    exact ⟨q.names,q.consts,q.structs,q.types,q.impls,q.builtin,q.model,q.specs,q.calls,q.files⟩
  have checked := targets i lt ⟨active,sites⟩ decl miss fresh src
    ((sites sp support).names _ _ decl) ⟨opened,localSites⟩ (localSites sp support) stop inside
  refine ⟨?_,.seq (unchanged (f := modify (enter home)) (y := ()) rfl rfl)
    (.seq checked (unchanged (f := modify (restore (push key b))) (y := ()) rfl rfl))⟩
  intro pos h
  have focus : BodyHistory.Slots.State ((site c pos).home home) (enter home (push key b)) :=
    ⟨(localSites pos h).change,rfl,(fun _ h => by cases h),
      (fun _ h => by cases h),(fun _ h => by cases h)⟩
  have good : Good ((site c pos).home home) target := (sites pos h).names _ _ decl
  have q := ((BodyHistory.Slots.step i).tyAt target good focus inside).1.toTables
  exact ⟨q.names,q.consts,q.structs,q.types,q.impls,q.builtin,q.model,q.specs,q.calls,q.files⟩

/-- A bare alias can advance to a different key at the same depth.
Walk the actual list of steps, including a possible cache hit there. -/
theorem Targets.chain {i key name} (targets : Targets c sp k d)
    (support : Tables (site c sp) c.st) (limit : d ≤ checkDepth+3)
    (lt : i+2 < d) :
    Walks (scopedRole c sp) k (Check.typeNamedAt (i+1) key name) := by
  rw [Check.typeNamedAt.eq_def]
  dsimp only
  apply Walks.bind
  · rw [Std.Legacy.Range.forIn_eq_forIn_range']
    apply Walks.loop
    intro _ _ acc b y z run active
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run
    · cases run; exact ⟨active,.empty⟩
    · rename_i target home decl
      rw [StateT.run_bind,StateT.run_get,pure_bind] at run
      split at run
      · cases run; exact ⟨active,.empty⟩
      rename_i miss
      rw [StateT.run_bind,StateT.run_get,pure_bind] at run
      split at run
      · obtain ⟨_,_,bad,_⟩ := bindRun run; contradiction
      rename_i fresh
      rw [StateT.run_bind,StateT.run_modify,pure_bind] at run
      obtain ⟨next,m,look,rest⟩ := bindRun run
      obtain ⟨read,rfl⟩ := probe look
      cases next with
      | some pair =>
        cases rest
        exact ⟨⟨active.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,active.mode⟩,
          pushed⟩
      | none =>
        obtain ⟨_,_,body,done⟩ := bindRun rest
        cases done
        have empty : b.aliasTys.get? acc.1 = none := by
          cases h : b.aliasTys.get? acc.1 with
          | none => rfl
          | some t => exact (miss t h).elim
        exact targets.visit support limit lt active decl empty fresh read body
    · obtain ⟨_,_,q,rest⟩ := bindRun run
      cases q
      split at rest
      · obtain ⟨_,_,scalar,last⟩ := bindRun rest
        have same : ∀ {a z name v}, (Check.scalarType? name).run a = .ok (v,z) → z = a := by
          intro a z name v h
          simp only [Check.scalarType?,Check.q,Check.unit,StateT.run_bind,StateT.run_get,
            StateT.run_pure,pure_bind] at h
          split at h <;> cases h <;> rfl
        cases same scalar
        split at last <;> first | contradiction | (cases last; exact ⟨active,.empty⟩)
      · contradiction
  intro acc
  split
  case isFalse => exact Walks.failure _
  intro b y z run active
  refine ⟨?_,scopedCheck run ?_⟩
  · cases run
    exact ⟨active.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,active.mode⟩
  intro src
  refine ⟨?_,unchanged run (by cases run; rfl)⟩
  cases run
  intro pos h
  have q := src pos h
  exact ⟨q.names,q.consts,q.structs,q.types,q.impls,q.builtin,q.model,q.specs,q.calls,q.files⟩

end Alias

theorem Backed.named {i key name ty} (src : Backed c b)
    (run : (Check.typeNamedAt i key name).run b = .ok (ty,z)) : Backed c z := by
  intro pos supported
  let focus : FocusFor .pattern := ⟨(site c pos).key,Mode.ofState b⟩
  have state : BodyHistory.Slots.State focus b :=
    ⟨(src pos supported).change,rfl,(fun _ h => by cases h),
      (fun _ h => by cases h),(fun _ h => by cases h)⟩
  exact ((BodyHistory.Slots.step i).typeNamedAt key name state run).1.toTables.change

/-- Only uncached alias bodies can add a pattern observation during
constructor resolution. The entry has to be present in the active
source table and a successful lookup must fill the corresponding key. -/
def AliasIntervals (c : Cx) (sp : Span) (k : Focus) (d : Nat) : Prop :=
  ∀ i, i+1 < d → ∀ key name {b z t target home},
    Ready c k b → Tables (site c sp) b → b.names.get? key = some (.alias target home) →
    Good (quiet k.key home) target → Good ((site c sp).home home) target →
    b.aliasTys.get? key = none → z.aliasTys.get? key = some t →
    (Check.typeNamedAt i key name).run b = .ok (t,z) → Interval c sp b z

theorem Alias.Targets.intervals (targets : Alias.Targets c sp k d)
    (support : Tables (site c sp) c.st) (limit : d ≤ checkDepth) :
    AliasIntervals c sp k d := by
  intro i lt key name b z t target home active _ _ _ _ _ _ run
  cases i with
  | zero => rw [Check.typeNamedAt.eq_def] at run; contradiction
  | succ i => exact (atSite (targets.chain support (by omega) lt) run active).2

theorem AliasIntervals.resolve (aliases : AliasIntervals c sp k d)
    (supported : Tables (site c sp) c.st) (limit : d ≤ checkDepth) :
    ∀ i, i < d → ∀ path w, Walks (scopedRole c sp) k (Check.resolveCtorAt i path w) := by
  intro i lt path w
  cases i with
  | zero => rw [Check.resolveCtorAt.eq_def]; exact Walks.failure _
  | succ i =>
    apply Walks.resolveCtorAt
    intro key name
    cases i with
    | zero => rw [Check.typeNamedAt.eq_def]; exact Walks.failure _
    | succ i =>
      intro b t z run active
      have call : Walks (BodyQuant.wantPolicy k.key) k (Check.typeNamedAt (i+1) key name) :=
        BodyExpr.Ordinary.typeNamed (BodyQuant.wantPassive _)
          (Walks.declarationType (BodyQuant.wantPassive _) (BodyQuant.wantValues _)
            (Want.localRules k).bound i (by omega))
      refine ⟨(call run active).1,.checked run ?_⟩
      intro _ _ check src
      cases Except.ok.inj (check.symm.trans run)
      refine ⟨src.named run,fun _ => ?_⟩
      by_cases same : z.patternRoles = b.patternRoles
      · exact unchanged run same
      obtain ⟨target,home,decl,miss⟩ := Annotation.namedRoleMiss run same
      have source : Good (quiet k.key home) target := active.sources.names _ _ decl
      have step := BodyHistory.Pass.step i
      have cached := (BodyHistory.Pass.aliasRun step.bareAliasStepAt step.tyAt run).2.2.2
      exact aliases _ lt _ _ ⟨active,src⟩ (src sp supported) decl source
        ((src sp supported).names _ _ decl) miss (cached target home decl) run

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
