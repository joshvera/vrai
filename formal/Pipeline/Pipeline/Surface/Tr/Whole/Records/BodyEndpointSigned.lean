import Pipeline.Surface.Tr.Whole.Records.BodyExprRegistry

/-! F0019, #440. Function resolutions written by expression
checking name a function or action. Hold the signature across argument
evaluation, which can install further methods before noteRes runs. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName.Lookup
open _root_.Surface
open _root_.Surface.Check (St M Res)
open BodyHistory
open BodyExpr.Lexical (Keeps seq ret)

variable {r s t : St} {key : String} {α : Type}

def Signed (s : St) (key : String) : Prop :=
  signature (s.callables.get? key) ≠ none

def SignedGetters (s : St) : Prop :=
  ∀ o name key ty, (o,name,key,ty) ∈ s.derived → Signed s key

def Sound (s : St) : Prop :=
  (∀ p key, s.resAt.get? p = some (.fn key) → Signed s key) ∧ SignedGetters s

/-- A name without a signature must already have occupied this exact
slot on entry. This allows a drain to start after temporal formulas
have been resolved, without treating those formulas as functions. -/
def Frame (r s : St) : Prop :=
  ((∀ p key, s.resAt.get? p = some (.fn key) →
    Signed s key ∨ r.resAt.get? p = some (.fn key)) ∧ SignedGetters s) ∧
  (∀ key, Signed r key → Signed s key) ∧ s.specs = r.specs ∧
  ∀ p key, s.monoRes.get? p = some (.fn key) →
    Signed s key ∨ r.monoRes.get? p = some (.fn key)

theorem Frame.specs (a : Frame r s) : s.specs = r.specs := a.2.2.1

theorem Frame.start (h : SignedGetters s) : Frame s s :=
  ⟨⟨fun _ _ hit => .inr hit,h⟩,(fun _ => id),rfl,fun _ _ hit => .inr hit⟩

theorem Frame.refl (h : Sound s) : Frame s s := .start h.2

theorem Frame.sound (a : Frame r s) (initial : Sound r) : Sound s :=
  ⟨fun p k hit => (a.1.1 p k hit).elim id (fun old => a.2.1 k (initial.1 p k old)),a.1.2⟩

theorem Frame.trans (a : Frame r s) (b : Frame s t) : Frame r t := by
  refine ⟨⟨?_,b.1.2⟩,(fun k h => b.2.1 k (a.2.1 k h)),b.specs.trans a.specs,?_⟩
  · intro p k hit
    exact (b.1.1 p k hit).elim Or.inl fun old => (a.1.1 p k old).imp_left (b.2.1 k)
  intro p k hit
  exact (b.2.2.2 p k hit).elim Or.inl fun old => (a.2.2.2 p k old).imp_left (b.2.1 k)

/-- Ordinary formula installation requires freshness. A function
or action installation preserves the existence of a signature even
when an intermediate specialization has used the same key. -/
theorem Frame.put {k row} (h : Frame r s)
    (ok : signature (some row) ≠ none ∨ s.callables.get? k = none) :
    Frame r (Pass.putCall s k row) := by
  have keep : ∀ name, Signed s name → Signed (Pass.putCall s k row) name := by
    intro name old
    unfold Signed Pass.putCall
    rw [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert]
    split
    · rcases ok with done | absent
      · exact done
      rename_i eq
      cases eq_of_beq eq
      exact (old (by rw [absent]; rfl)).elim
    simpa only [Signed,Std.HashMap.get?_eq_getElem?] using old
  exact ⟨⟨fun p n hit => (h.1.1 p n hit).imp_left (keep n),
    fun o name n ty mem => keep n (h.1.2 o name n ty mem)⟩,(fun n old => keep n (h.2.1 n old)),h.specs,
    fun p n hit => (h.2.2.2 p n hit).imp_left (keep n)⟩

theorem Frame.install {k c f u} (h : Frame r s)
    (ok : signature (some c) ≠ none) :
    Frame r {s with
      callables := s.callables.insert k c,
      fnDefs := s.fnDefs.insert k (f,u), callableOrder := k :: s.callableOrder} := by
  exact h.put (k := k) (row := c) (.inl ok)

def Justified (r : St) : Res → Prop
  | .fn k => Signed r k
  | _ => True

theorem Safe.noteRes (sp : Span) (value : Res) (ok : Justified r value) :
    Keeps (Frame r) (Check.noteRes sp value) := by
  intro s h _ t run
  simp only [Check.noteRes,StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · cases run; exact h
  split at run
  · split at run
    · cases run
      refine ⟨h.1,h.2.1,h.specs,?_⟩
      intro site k hit
      change (s.monoRes.insertIfNew _ value).get? site = _ at hit
      rw [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew] at hit
      split at hit
      · cases Option.some.inj hit
        exact .inl (h.2.1 _ ok)
      exact h.2.2.2 site k (by rwa [Std.HashMap.get?_eq_getElem?])
    cases run
    exact h
  cases run
  refine ⟨⟨?_,h.1.2⟩,h.2.1,h.specs,h.2.2.2⟩
  intro site k hit
  change (s.resAt.insert _ value).get? site = _ at hit
  rw [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert] at hit
  split at hit
  · cases Option.some.inj hit
    exact .inl (h.2.1 _ ok)
  exact h.1.1 site k (by rwa [Std.HashMap.get?_eq_getElem?])

/-- Remember the lookup state until the following resolution write. -/
def snapshot (next : St → M α) : M α := get >>= next

theorem snapshot_eq (next : St → M α) : (get >>= next) = snapshot next := rfl

theorem Safe.snapshot {next : St → M α} (step : ∀ s, SignedGetters s → Keeps (Frame s) (next s)) :
    Keeps (Frame r) (snapshot next) := by
  intro s h v t run
  exact h.trans (step s h.1.2 (.start h.1.2) run)

def getter (o : Nat) (name : String) (next : Option (String × Check.Ty) → M α) : M α :=
  Check.derivedField o name >>= next

theorem getter_eq (o name) (next : Option (String × Check.Ty) → M α) :
    (Check.derivedField o name >>= next) = getter o name next := rfl

theorem Safe.getter {o name} {next : Option (String × Check.Ty) → M α}
    (step : ∀ s result, (∀ k ty, result = some (k,ty) → Signed s k) →
      Keeps (Frame s) (next result)) : Keeps (Frame r) (getter o name next) := by
  intro s h v t run
  obtain ⟨result,a,lookup,rest⟩ := bindRun run
  have eq : a = s := by unfold Check.derivedField at lookup; cases lookup; rfl
  subst a
  refine h.trans (step s result ?_ (.start h.1.2) rest)
  rintro k ty rfl
  exact h.1.2 _ _ _ _ (Pass.derivedFieldRow lookup)

theorem Signed.fn {ps t} (hit : s.callables.get? key = some (.fn ps t)) : Signed s key := by
  rw [Signed,hit]; simp [signature]

theorem Signed.action {ps t} (hit : s.callables.get? key = some (.action ps t)) : Signed s key := by
  rw [Signed,hit]; simp [signature]

open Lean Elab Tactic in
private def discharge (g : MVarId) : TacticM Unit := do
  if (← observing? g.assumption).isSome then return
  let goals ← getGoals
  setGoals [g]
  evalTactic (← `(tactic| first
    | (apply Frame.install (by assumption); split <;> simp [signature])
    | (simp only [Justified] <;> solve_by_elim [Signed.fn, Signed.action])
    | fail "unproved signature obligation"))
  unless (← getGoals).isEmpty do throwError "remaining signature obligation {g}"
  setGoals goals

open Lean Elab Tactic in
elab "signature_effect" : tactic => do
  let g ← getMainGoal
  BodyExpr.Lexical.preserveProof ((``Frame).getPrefix ++ `Safe) discharge g
  replaceMainGoal []

local notation "Tracks" => Keeps (Frame r)

theorem Safe.defOf a : Tracks (Check.defOf a) := by unfold Check.defOf; signature_effect

theorem Safe.showTy (t : Check.Ty) : Tracks (Check.showTy t) := by
  induction t using Check.showTy.induct <;> rw [Check.showTy] <;> signature_effect

variable {work : M α}
theorem Safe.inUnit {x} (h : Tracks work) : Tracks (Check.inUnit x work) := by
  unfold Check.inUnit; signature_effect

theorem Safe.withBody {x} (h : Tracks work) : Tracks (Check.withBody x work) := by
  unfold Check.withBody; signature_effect

theorem Safe.withSubst {x} (h : Tracks work) : Tracks (Check.withSubst x work) := by
  unfold Check.withSubst; signature_effect

theorem Safe.withSelfTy {x} (h : Tracks work) : Tracks (Check.withSelfTy x work) := by
  unfold Check.withSelfTy; signature_effect

theorem Safe.inDeclaration {u sub} (h : Tracks work) : Tracks (Check.inDeclaration u sub work) := by
  unfold Check.inDeclaration; signature_effect

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem Safe.bind {name ty plain} : Tracks (Check.bind name ty plain) := by
  unfold Check.bind; signature_effect

theorem Safe.enter : Tracks Check.enter := by
  unfold Check.enter; signature_effect

theorem Safe.leave : Tracks Check.leave := by
  unfold Check.leave; signature_effect

theorem Safe.scope (h : Tracks work) : Tracks (Check.scope work) := by
  unfold Check.scope; signature_effect

theorem Safe.discard {α : Type} {f : M α} (h : Tracks f) : Tracks (discard f) :=
  seq h fun _ => ret

theorem Safe.unit : Tracks (Check.unit) := by unfold Check.unit; signature_effect

theorem Safe.notePat a b : Tracks (Check.notePat a b) := by unfold Check.notePat; signature_effect

theorem Safe.q a : Tracks (Check.q a) := by unfold Check.q; signature_effect

theorem Safe.scopedPath a : Tracks (Check.scopedPath a) := by unfold Check.scopedPath; signature_effect

theorem Safe.qualify a : Tracks (Check.qualify a) := by unfold Check.qualify; signature_effect

theorem Safe.showQ a : Tracks (Check.showQ a) := by unfold Check.showQ; signature_effect

theorem Safe.scalarType? a : Tracks (Check.scalarType? a) := by unfold Check.scalarType?; signature_effect

theorem Safe.bvWant a b c : Tracks (Check.bvWant a b c) := by unfold Check.bvWant; signature_effect

theorem Safe.structFields a : Tracks (Check.structFields a) := by unfold Check.structFields; signature_effect

theorem Safe.variantCtors a : Tracks (Check.variantCtors a) := by unfold Check.variantCtors; signature_effect

theorem Safe.defName? a : Tracks (Check.defName? a) := by unfold Check.defName?; signature_effect

theorem Safe.expectTy a b c : Tracks (Check.expectTy a b c) := by unfold Check.expectTy; signature_effect

theorem Safe.lookup a : Tracks (Check.lookup a) := by unfold Check.lookup; signature_effect

theorem Safe.addRef a : Tracks (Check.addRef a) := by unfold Check.addRef; signature_effect

theorem Safe.addStep a : Tracks (Check.addStep a) := by unfold Check.addStep; signature_effect

theorem Safe.text (d : Nat) (e : Expr) : Tracks (Check.boundText.text d e) := by
  induction d, e using Check.boundText.text.induct <;>
    first | (rw [Check.boundText.text]; signature_effect; done)
          | (simp only [Check.boundText.text]; signature_effect)

theorem Safe.boundText a b : Tracks (Check.boundText a b) := by unfold Check.boundText; signature_effect

theorem Safe.go (t : Check.Ty) (xs : List Nat) (n : Nat) : Tracks (Check.finite.go t xs n) := by
  induction n generalizing t xs <;> rw [Check.finite.go.eq_def] <;> dsimp only <;> signature_effect

theorem Safe.finite a : Tracks (Check.finite a) := by unfold Check.finite; signature_effect

theorem Safe.methodKey a b c : Tracks (Check.methodKey a b c) := by unfold Check.methodKey; signature_effect

theorem Safe.heads a : Tracks (Check.heads a) := by unfold Check.heads; signature_effect

theorem Safe.uncoveredAt (n : Nat) ts rows : Tracks (Check.uncoveredAt n ts rows) := by
  induction n generalizing ts rows <;> rw [Check.uncoveredAt.eq_def] <;> dsimp only <;> signature_effect

theorem Safe.uncovered xs ys : Tracks (Check.uncovered xs ys) := by unfold Check.uncovered; signature_effect

theorem Safe.missing a b : Tracks (Check.missing a b) := by unfold Check.missing; signature_effect

theorem Safe.exhaustive a b c : Tracks (Check.exhaustive a b c) := by unfold Check.exhaustive; signature_effect

theorem Safe.usedCtor a : Tracks (Check.usedCtor a) := by unfold Check.usedCtor; signature_effect

theorem Safe.usedCtorPath a : Tracks (Check.usedCtorPath a) := by unfold Check.usedCtorPath; signature_effect

theorem Safe.needsContextAt (n : Nat) e : Tracks (Check.needsContextAt n e) := by
  induction n generalizing e <;> rw [Check.needsContextAt.eq_def] <;> dsimp only <;> signature_effect

theorem Safe.needsContext a : Tracks (Check.needsContext a) := by unfold Check.needsContext; signature_effect

theorem Safe.positional a : Tracks (Check.positional a) := by unfold Check.positional; signature_effect

theorem Safe.derivedField a b : Tracks (Check.derivedField a b) := by
  unfold Check.derivedField
  signature_effect

theorem Safe.structPattern a b c d e f : Tracks (Check.structPattern a b c d e f) := by unfold Check.structPattern; signature_effect

theorem Safe.resultTy a b : Tracks (Check.resultTy a b) := by unfold Check.resultTy; signature_effect

theorem Safe.expectedV a b c : Tracks (Check.expectedV a b c) := by
  unfold Check.expectedV; signature_effect

theorem Safe.pairCheckedV a b c : Tracks (Check.pairCheckedV a b c) := by unfold Check.pairCheckedV; signature_effect

/-- One preservation proof for each function in the mutual checker. -/
structure Step (n : Nat) : Prop where
  tyAt : ∀ {r : St} a, Keeps (Frame r) (Check.tyAt n a)
  namedTypeAt : ∀ {r : St} a, Keeps (Frame r) (Check.namedTypeAt n a)
  bareAliasStepAt : ∀ {r : St} a, Keeps (Frame r) (Check.bareAliasStepAt n a)
  typeNamedAt : ∀ {r : St} a b, Keeps (Frame r) (Check.typeNamedAt n a b)
  boundConstAt : ∀ {r : St} a b, Keeps (Frame r) (Check.boundConstAt n a b)
  constTyAt : ∀ {r : St} a b, Keeps (Frame r) (Check.constTyAt n a b)
  exprAt : ∀ {r : St} a b, Keeps (Frame r) (Check.exprAt n a b)
  exprInnerAt : ∀ {r : St} a b, Keeps (Frame r) (Check.exprInnerAt n a b)
  exprBodyAt : ∀ {r : St} a b, Keeps (Frame r) (Check.exprBodyAt n a b)
  sameTypeAt : ∀ {r : St} a b, Keeps (Frame r) (Check.sameTypeAt n a b)
  pathExprAt : ∀ {r : St} a b, Keeps (Frame r) (Check.pathExprAt n a b)
  resolveCtorAt : ∀ {r : St} a b, Keeps (Frame r) (Check.resolveCtorAt n a b)
  structExprAt : ∀ {r : St} a b c d e f, Keeps (Frame r) (Check.structExprAt n a b c d e f)
  callArgsAt : ∀ {r : St} a b c d, Keeps (Frame r) (Check.callArgsAt n a b c d)
  callExprAt : ∀ {r : St} a b c d, Keeps (Frame r) (Check.callExprAt n a b c d)
  defKey?At : ∀ {r : St} a, Keeps (Frame r) (Check.defKey?At n a)
  methodExprAt : ∀ {r : St} a b c d, Keeps (Frame r) (Check.methodExprAt n a b c d)
  binaryAt : ∀ {r : St} a b c d e, Keeps (Frame r) (Check.binaryAt n a b c d e)
  defaultBinaryAt : ∀ {r : St} a b c d e, Keeps (Frame r) (Check.defaultBinaryAt n a b c d e)
  typedChainAt : ∀ {r : St} a b c d e, Keeps (Frame r) (Check.typedChainAt n a b c d e)
  binaryValuesAt : ∀ {r : St} a b c d, Keeps (Frame r) (Check.binaryValuesAt n a b c d)
  pairAt : ∀ {r : St} a b, Keeps (Frame r) (Check.pairAt n a b)
  pairRhsAt : ∀ {r : St} a b, Keeps (Frame r) (Check.pairRhsAt n a b)
  ifExprAt : ∀ {r : St} a b, Keeps (Frame r) (Check.ifExprAt n a b)
  blockAt : ∀ {r : St} a b, Keeps (Frame r) (Check.blockAt n a b)
  letPatternAt : ∀ {r : St} a b c, Keeps (Frame r) (Check.letPatternAt n a b c)
  domainWantAt : ∀ {r : St} a b, Keeps (Frame r) (Check.domainWantAt n a b)
  valueDomainAt : ∀ {r : St} a b c, Keeps (Frame r) (Check.valueDomainAt n a b c)
  bindersAt : ∀ {r : St} a b, Keeps (Frame r) (Check.bindersAt n a b)
  namesAt : ∀ {r : St} a b, Keeps (Frame r) (Check.namesAt n a b)
  mapOfAt : ∀ {r : St} a b c d e, Keeps (Frame r) (Check.mapOfAt n a b c d e)
  patternAt : ∀ {r : St} a b c, Keeps (Frame r) (Check.patternAt n a b c)
  actionCallAt : ∀ {r : St} a, Keeps (Frame r) (Check.actionCallAt n a)
  stepBlockAt : ∀ {r : St} a b, Keeps (Frame r) (Check.stepBlockAt n a b)
  stepStmtAt : ∀ {r : St} a, Keeps (Frame r) (Check.stepStmtAt n a)
  stepBranchAt : ∀ {r : St} a b, Keeps (Frame r) (Check.stepBranchAt n a b)
  stepAt : ∀ {r : St} a b, Keeps (Frame r) (Check.stepAt n a b)
  instGenericAt : ∀ {r : St} a b c, Keeps (Frame r) (Check.instGenericAt n a b c)
  instTysAt : ∀ {r : St} a b c, Keeps (Frame r) (Check.instTysAt n a b c)
  matchPatAt : ∀ {r : St} a b c d e, Keeps (Frame r) (Check.matchPatAt n a b c d e)
  declareMonoAt : ∀ {r : St} a b c, Keeps (Frame r) (Check.declareMonoAt n a b c)
  stampImplAt : ∀ {r : St} u i o sub, Keeps (Frame r) (Check.stampImplAt n u i o sub)
  ensureMonoAt : ∀ {r : St} a, Keeps (Frame r) (Check.ensureMonoAt n a)
  pureMethodAt : ∀ {r : St} a b, Keeps (Frame r) (Check.pureMethodAt n a b)
  selfCallAt : ∀ {r : St} a b c d e, Keeps (Frame r) (Check.selfCallAt n a b c d e)

private theorem boundWrite {s y k z p name}
    (hit : (liftM (Check.recordBound s p name) : M _).run s = .ok ((k,z),y))
    (pre : Frame r s) : Frame r z := by
  cases h : Check.recordBound s p name with
  | error d => rw [h] at hit; contradiction
  | ok val =>
    obtain ⟨key,t⟩ := val
    rw [h] at hit
    cases hit
    unfold Check.recordBound at h
    dsimp only at h
    repeat' first | split at h | contradiction | (cases h; exact pre)

private theorem advance_boundConstAt {n} (ih : Step n) e dec :
    Tracks (Check.boundConstAt (n+1) e dec) := by
  rw [Check.boundConstAt.eq_def]
  dsimp only
  apply seq (Safe.withBody (ih.exprAt _ _))
  intro v
  split <;> apply seq
  all_goals try signature_effect
  all_goals
    intro name s pre key t ok
    rw [StateT.run_bind,StateT.run_get,pure_bind] at ok
    dsimp only at ok
    obtain ⟨⟨k,z⟩,y,hit,rest⟩ := bindRun ok
    cases rest
    exact boundWrite hit pre

open Lean Elab Tactic in
elab "signature_step" : tactic => do
  let op := (← getMainTarget).appArg!.getAppFn.constName!
  let eq := mkIdent (op ++ `eq_def)
  evalTactic (← `(tactic| (rw [$eq:ident]; try dsimp -zeta only)))
  evalTactic (← `(tactic| signature_effect))

/-- Expose the get and derived-field continuations at the five
function-writing entry points. Subsequent argument checks preserve
the lookup snapshot, even when their own lookups use another one. -/
theorem step (n : Nat) : Step n := by
  induction n with
  | zero => constructor <;> intros <;> signature_step
  | succ n prev =>
    constructor <;> intros
    case boundConstAt => apply advance_boundConstAt prev
    case exprBodyAt | callExprAt | methodExprAt | actionCallAt | selfCallAt =>
      first | rw [Check.exprBodyAt.eq_def] | rw [Check.callExprAt.eq_def] |
        rw [Check.methodExprAt.eq_def] | rw [Check.actionCallAt.eq_def] | rw [Check.selfCallAt.eq_def]
      simp only [snapshot_eq, getter_eq]
      signature_effect
    all_goals signature_step

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName.Lookup
