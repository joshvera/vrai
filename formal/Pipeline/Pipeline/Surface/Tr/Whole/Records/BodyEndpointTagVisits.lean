import Pipeline.Surface.Tr.Whole.Records.BodyEndpointTags

/-! F0019, #440. Follow constructor tags through recursive expression
checks. Only the five constructor writes need the lookup result. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.ConstructorHistory
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory
open BodyExpr.Lexical (Keeps seq ret)

variable {r : St} {α : Type}
local notation "Tracks" => Keeps (Frame r)

theorem Safe.defOf a : Tracks (Check.defOf a) := by unfold Check.defOf; tag_effect

theorem Safe.showTy (t : Check.Ty) : Tracks (Check.showTy t) := by
  induction t using Check.showTy.induct <;> rw [Check.showTy] <;> tag_effect

variable {work : M α}
theorem Safe.inUnit {x} (h : Tracks work) : Tracks (Check.inUnit x work) := by
  unfold Check.inUnit; tag_effect

theorem Safe.withBody {x} (h : Tracks work) : Tracks (Check.withBody x work) := by
  unfold Check.withBody; tag_effect

theorem Safe.withSubst {x} (h : Tracks work) : Tracks (Check.withSubst x work) := by
  unfold Check.withSubst; tag_effect

theorem Safe.withSelfTy {x} (h : Tracks work) : Tracks (Check.withSelfTy x work) := by
  unfold Check.withSelfTy; tag_effect

theorem Safe.inDeclaration {u sub} (h : Tracks work) : Tracks (Check.inDeclaration u sub work) := by
  unfold Check.inDeclaration; tag_effect

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem Safe.bind {name ty plain} : Tracks (Check.bind name ty plain) := by
  unfold Check.bind; tag_effect

theorem Safe.enter : Tracks Check.enter := by
  unfold Check.enter; tag_effect

theorem Safe.leave : Tracks Check.leave := by
  unfold Check.leave; tag_effect

theorem Safe.scope (h : Tracks work) : Tracks (Check.scope work) := by
  unfold Check.scope; tag_effect

theorem Safe.discard {α : Type} {f : M α} (h : Tracks f) : Tracks (discard f) :=
  seq h fun _ => ret

theorem Safe.unit : Tracks (Check.unit) := by unfold Check.unit; tag_effect

theorem Safe.notePat a b : Tracks (Check.notePat a b) := by unfold Check.notePat; tag_effect

theorem Safe.q a : Tracks (Check.q a) := by unfold Check.q; tag_effect

theorem Safe.scopedPath a : Tracks (Check.scopedPath a) := by unfold Check.scopedPath; tag_effect

theorem Safe.qualify a : Tracks (Check.qualify a) := by unfold Check.qualify; tag_effect

theorem Safe.showQ a : Tracks (Check.showQ a) := by unfold Check.showQ; tag_effect

theorem Safe.scalarType? a : Tracks (Check.scalarType? a) := by unfold Check.scalarType?; tag_effect

theorem Safe.bvWant a b c : Tracks (Check.bvWant a b c) := by unfold Check.bvWant; tag_effect

theorem Safe.structFields a : Tracks (Check.structFields a) := by unfold Check.structFields; tag_effect

theorem Safe.variantCtors a : Tracks (Check.variantCtors a) := by unfold Check.variantCtors; tag_effect

theorem Safe.defName? a : Tracks (Check.defName? a) := by unfold Check.defName?; tag_effect

theorem Safe.expectTy a b c : Tracks (Check.expectTy a b c) := by unfold Check.expectTy; tag_effect

theorem Safe.lookup a : Tracks (Check.lookup a) := by unfold Check.lookup; tag_effect

theorem Safe.addRef a : Tracks (Check.addRef a) := by unfold Check.addRef; tag_effect

theorem Safe.addStep a : Tracks (Check.addStep a) := by unfold Check.addStep; tag_effect

theorem Safe.text (d : Nat) (e : Expr) : Tracks (Check.boundText.text d e) := by
  induction d, e using Check.boundText.text.induct <;>
    first | (rw [Check.boundText.text]; tag_effect; done)
          | (simp only [Check.boundText.text]; tag_effect)

theorem Safe.boundText a b : Tracks (Check.boundText a b) := by unfold Check.boundText; tag_effect

theorem Safe.go (t : Check.Ty) (xs : List Nat) (n : Nat) : Tracks (Check.finite.go t xs n) := by
  induction n generalizing t xs <;> rw [Check.finite.go.eq_def] <;> dsimp only <;> tag_effect

theorem Safe.finite a : Tracks (Check.finite a) := by unfold Check.finite; tag_effect

theorem Safe.methodKey a b c : Tracks (Check.methodKey a b c) := by unfold Check.methodKey; tag_effect

theorem Safe.heads a : Tracks (Check.heads a) := by unfold Check.heads; tag_effect

theorem Safe.uncoveredAt (n : Nat) ts rows : Tracks (Check.uncoveredAt n ts rows) := by
  induction n generalizing ts rows <;> rw [Check.uncoveredAt.eq_def] <;> dsimp only <;> tag_effect

theorem Safe.uncovered xs ys : Tracks (Check.uncovered xs ys) := by unfold Check.uncovered; tag_effect

theorem Safe.missing a b : Tracks (Check.missing a b) := by unfold Check.missing; tag_effect

theorem Safe.exhaustive a b c : Tracks (Check.exhaustive a b c) := by unfold Check.exhaustive; tag_effect

theorem Safe.usedCtor a : Tracks (Check.usedCtor a) := by unfold Check.usedCtor; tag_effect

theorem Safe.usedCtorPath a : Tracks (Check.usedCtorPath a) := by unfold Check.usedCtorPath; tag_effect

theorem Safe.needsContextAt (n : Nat) e : Tracks (Check.needsContextAt n e) := by
  induction n generalizing e <;> rw [Check.needsContextAt.eq_def] <;> dsimp only <;> tag_effect

theorem Safe.needsContext a : Tracks (Check.needsContext a) := by unfold Check.needsContext; tag_effect

theorem Safe.positional a : Tracks (Check.positional a) := by unfold Check.positional; tag_effect

theorem Safe.derivedField a b : Tracks (Check.derivedField a b) := by
  unfold Check.derivedField
  tag_effect

theorem Safe.structPattern a b c d e f : Tracks (Check.structPattern a b c d e f) := by unfold Check.structPattern; tag_effect

theorem Safe.resultTy a b : Tracks (Check.resultTy a b) := by unfold Check.resultTy; tag_effect

theorem Safe.expectedV a b c : Tracks (Check.expectedV a b c) := by
  unfold Check.expectedV; tag_effect

theorem Safe.pairCheckedV a b c : Tracks (Check.pairCheckedV a b c) := by unfold Check.pairCheckedV; tag_effect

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
  all_goals try tag_effect
  all_goals
    intro name s pre key t ok
    rw [StateT.run_bind,StateT.run_get,pure_bind] at ok
    dsimp only at ok
    obtain ⟨⟨k,z⟩,y,hit,rest⟩ := bindRun ok
    cases rest
    exact boundWrite hit pre

/-- Check payloads after reserving the generic row. Only a reservation
can be filled, so no earlier local constructor can disappear. -/
private theorem allocate {key : String} {tys : List Check.Ty} {name unit initial}
    {f : M α} (kind : α → Check.DefKind) (empty : Pass.Unfilled initial = true)
    (effects : Pass.Safe f) (safe : Tracks f) :
    Tracks (do
      let reserve : M Nat := do
        let id := (← get).types.size
        modify fun s => {s with
          types := s.types.push ⟨name,initial⟩
          typeUnits := s.typeUnits.push unit
          monoTypes := ((key,tys),.def_ id) :: s.monoTypes
          monoOrigin := s.monoOrigin.insert id (key,tys) }
        pure id
      let id ← reserve
      let fields ← f
      modify fun s => {s with types := s.types.modify id fun d => {d with kind := kind fields}}
      return Check.Ty.def_ id) := by
  intro s h v t run
  obtain ⟨id,m,first,rest⟩ := bindRun run
  obtain ⟨fields,z,body,last⟩ := bindRun rest
  cases first
  cases last
  have blank : Pass.Reserved z.types s.types.size name :=
    ⟨initial,(effects.tables body).slot Array.getElem?_push_size,empty⟩
  have after := safe (by exact h.push (row := ⟨name,initial⟩)) body
  exact after.fill (kind := kind fields) blank

private theorem instTys {n} (ih : Step n) a b c :
    Tracks (Check.instTysAt (n+1) a b c) := by
  rw [Check.instTysAt.eq_def]
  dsimp only
  apply BodyExpr.Lexical.read
  intro s pre
  split
  · tag_effect
  apply seq
  · tag_effect
  intro shown
  apply BodyExpr.Lexical.read
  intro u hu
  split
  · apply allocate Check.DefKind.struct rfl (by have prev := Pass.step n; checker_effect)
    tag_effect
  apply BodyExpr.Lexical.read
  intro w hw
  split
  · split
    · tag_effect
    · apply allocate Check.DefKind.variant rfl (by have prev := Pass.step n; checker_effect)
      tag_effect
    · tag_effect
  · tag_effect

theorem step (n : Nat) : Step n := by
  induction n with
  | zero => constructor <;> intros <;> tag_step
  | succ n prev =>
    constructor <;> intros
    case boundConstAt => apply advance_boundConstAt prev
    case instTysAt => apply instTys prev
    case exprBodyAt | pathExprAt | structExprAt | callExprAt =>
      first | rw [Check.exprBodyAt.eq_def] | rw [Check.pathExprAt.eq_def] |
        rw [Check.structExprAt.eq_def] | rw [Check.callExprAt.eq_def]
      simp only [resolve_eq,inspectRows_eq]
      tag_effect
    all_goals tag_step

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.ConstructorHistory
