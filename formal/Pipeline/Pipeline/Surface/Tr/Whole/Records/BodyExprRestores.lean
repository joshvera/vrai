import Pipeline.Surface.Tr.Whole.Records.BodyExprLexical

/-! F0019, #440. Lexical restoration on the expression checker's call graph.
Only pattern and binder operations may extend the current scope. -/

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.Lexical
open _root_.Surface
open _root_.Surface.Check (St M Diag Ty)
open BodyHistory (bindRun)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem Safe.unit : Safe (Check.unit) := by
  unfold Check.unit; lexical_effect

theorem Safe.noteRes a b : Safe (Check.noteRes a b) := by
  unfold Check.noteRes; lexical_effect

theorem Safe.notePat a b : Safe (Check.notePat a b) := by
  unfold Check.notePat; lexical_effect

theorem Safe.q a : Safe (Check.q a) := by
  unfold Check.q; lexical_effect

theorem Safe.scopedPath a : Safe (Check.scopedPath a) := by
  unfold Check.scopedPath; lexical_effect

theorem Safe.qualify a : Safe (Check.qualify a) := by
  unfold Check.qualify; lexical_effect

theorem Safe.defOf a : Safe (Check.defOf a) := by
  unfold Check.defOf; lexical_effect

theorem Safe.showTy (t : Check.Ty) : Safe (Check.showTy t) := by
  induction t using Check.showTy.induct <;> rw [Check.showTy]
  all_goals lexical_effect

theorem Safe.showQ a : Safe (Check.showQ a) := by
  unfold Check.showQ; lexical_effect

theorem Safe.scalarType? a : Safe (Check.scalarType? a) := by
  unfold Check.scalarType?; lexical_effect

theorem Safe.bvWant a b c : Safe (Check.bvWant a b c) := by
  unfold Check.bvWant; lexical_effect

theorem Safe.structFields a : Safe (Check.structFields a) := by
  unfold Check.structFields; lexical_effect

theorem Safe.variantCtors a : Safe (Check.variantCtors a) := by
  unfold Check.variantCtors; lexical_effect

theorem Safe.defName? a : Safe (Check.defName? a) := by
  unfold Check.defName?; lexical_effect

theorem Safe.expectTy a b c : Safe (Check.expectTy a b c) := by
  unfold Check.expectTy; lexical_effect

theorem Safe.lookup a : Safe (Check.lookup a) := by
  unfold Check.lookup; lexical_effect

theorem Safe.addRef a : Safe (Check.addRef a) := by
  unfold Check.addRef; lexical_effect

theorem Safe.addStep a : Safe (Check.addStep a) := by
  unfold Check.addStep; lexical_effect

theorem Safe.text (d : Nat) (e : Expr) : Safe (Check.boundText.text d e) := by
  induction d, e using Check.boundText.text.induct <;>
    first | (rw [Check.boundText.text]; lexical_effect; done)
          | (simp only [Check.boundText.text]; lexical_effect)

theorem Safe.boundText a b : Safe (Check.boundText a b) := by
  unfold Check.boundText; lexical_effect

theorem Safe.withSelfTy {α : Type} {x} {f : M α} {b r} (h : From b r f) :
    From b r (Check.withSelfTy x f) := by
  unfold Check.withSelfTy; lexical_effect

theorem Safe.withSubst {α : Type} {x} {f : M α} {b r} (h : From b r f) :
    From b r (Check.withSubst x f) := by
  unfold Check.withSubst; lexical_effect

theorem Safe.go (t : Check.Ty) (xs : List Nat) (n : Nat) : Safe (Check.finite.go t xs n) := by
  induction n generalizing t xs <;> rw [Check.finite.go.eq_def] <;> dsimp only <;> lexical_effect

theorem Safe.finite a : Safe (Check.finite a) := by
  unfold Check.finite; lexical_effect

theorem Safe.methodKey a b c : Safe (Check.methodKey a b c) := by
  unfold Check.methodKey; lexical_effect

theorem Safe.heads a : Safe (Check.heads a) := by
  unfold Check.heads; lexical_effect

theorem Safe.uncoveredAt (n : Nat) ts rows : Safe (Check.uncoveredAt n ts rows) := by
  induction n generalizing ts rows <;> rw [Check.uncoveredAt.eq_def] <;> dsimp only <;> lexical_effect

theorem Safe.uncovered xs ys : Safe (Check.uncovered xs ys) := by
  unfold Check.uncovered; lexical_effect

theorem Safe.missing a b : Safe (Check.missing a b) := by
  unfold Check.missing; lexical_effect

theorem Safe.exhaustive a b c : Safe (Check.exhaustive a b c) := by
  unfold Check.exhaustive; lexical_effect

theorem Safe.usedCtor a : Safe (Check.usedCtor a) := by
  unfold Check.usedCtor; lexical_effect

theorem Safe.usedCtorPath a : Safe (Check.usedCtorPath a) := by
  unfold Check.usedCtorPath; lexical_effect

theorem Safe.needsContextAt (n : Nat) e : Safe (Check.needsContextAt n e) := by
  induction n generalizing e <;> rw [Check.needsContextAt.eq_def] <;> dsimp only <;> lexical_effect

theorem Safe.needsContext a : Safe (Check.needsContext a) := by
  unfold Check.needsContext; lexical_effect

theorem Safe.positional a : Safe (Check.positional a) := by
  unfold Check.positional; lexical_effect

theorem Safe.derivedField a b : Safe (Check.derivedField a b) := by
  unfold Check.derivedField; lexical_effect

theorem Safe.expectedV a b c : Safe (Check.expectedV a b c) := by
  unfold Check.expectedV; lexical_effect

theorem Safe.discard {α : Type} {f : M α} {b r} (h : From b r f) :
    From b r (discard f) := seq h (fun _ => ret)

theorem Safe.structPattern a b c d e f : Safe (Check.structPattern a b c d e f) := by
  unfold Check.structPattern; lexical_effect

theorem Safe.resultTy a b : Safe (Check.resultTy a b) := by
  unfold Check.resultTy; lexical_effect

theorem Safe.pairCheckedV a b c : Safe (Check.pairCheckedV a b c) := by
  unfold Check.pairCheckedV; lexical_effect

/-- A completed expression protects all scopes. Each operation that may
bind a name instead carries the weaker obligation under a fresh scope. -/
structure Step (n : Nat) : Prop where
  tyAt : ∀ a, Safe (Check.tyAt n a)
  namedTypeAt : ∀ a, Safe (Check.namedTypeAt n a)
  typeNamedAt : ∀ a b, Safe (Check.typeNamedAt n a b)
  boundConstAt : ∀ a b, Safe (Check.boundConstAt n a b)
  constTyAt : ∀ a b, Safe (Check.constTyAt n a b)
  exprAt : ∀ a b, Safe (Check.exprAt n a b)
  exprInnerAt : ∀ a b, Safe (Check.exprInnerAt n a b)
  exprBodyAt : ∀ a b, Safe (Check.exprBodyAt n a b)
  sameTypeAt : ∀ a b, Safe (Check.sameTypeAt n a b)
  pathExprAt : ∀ a b, Safe (Check.pathExprAt n a b)
  resolveCtorAt : ∀ a b, Safe (Check.resolveCtorAt n a b)
  structExprAt : ∀ a b c d e f, Safe (Check.structExprAt n a b c d e f)
  callArgsAt : ∀ a b c d, Safe (Check.callArgsAt n a b c d)
  callExprAt : ∀ a b c d, Safe (Check.callExprAt n a b c d)
  defKey?At : ∀ a, Safe (Check.defKey?At n a)
  methodExprAt : ∀ a b c d, Safe (Check.methodExprAt n a b c d)
  binaryAt : ∀ a b c d e, Safe (Check.binaryAt n a b c d e)
  defaultBinaryAt : ∀ a b c d e, Safe (Check.defaultBinaryAt n a b c d e)
  typedChainAt : ∀ a b c d e, Safe (Check.typedChainAt n a b c d e)
  binaryValuesAt : ∀ a b c d, Safe (Check.binaryValuesAt n a b c d)
  pairAt : ∀ a b, Safe (Check.pairAt n a b)
  pairRhsAt : ∀ a b, Safe (Check.pairRhsAt n a b)
  ifExprAt : ∀ a b, Safe (Check.ifExprAt n a b)
  blockAt : ∀ a b, Safe (Check.blockAt n a b)
  letPatternAt : ∀ a b c, ∀ r, From true r (Check.letPatternAt n a b c)
  domainWantAt : ∀ a b, Safe (Check.domainWantAt n a b)
  valueDomainAt : ∀ a b c, Safe (Check.valueDomainAt n a b c)
  bindersAt : ∀ a b, ∀ r, From true r (Check.bindersAt n a b)
  namesAt : ∀ a b, ∀ r, From true r (Check.namesAt n a b)
  mapOfAt : ∀ a b c d e, Safe (Check.mapOfAt n a b c d e)
  patternAt : ∀ a b c, ∀ r, From true r (Check.patternAt n a b c)
  actionCallAt : ∀ a, Safe (Check.actionCallAt n a)
  instGenericAt : ∀ a b c, Safe (Check.instGenericAt n a b c)
  instTysAt : ∀ a b c, Safe (Check.instTysAt n a b c)
  matchPatAt : ∀ a b c d e, Safe (Check.matchPatAt n a b c d e)
  stampImplAt : ∀ u i o sub, Safe (Check.stampImplAt n u i o sub)
  ensureMonoAt : ∀ a, Safe (Check.ensureMonoAt n a)
  pureMethodAt : ∀ a b, Safe (Check.pureMethodAt n a b)
  selfCallAt : ∀ a b c d e, Safe (Check.selfCallAt n a b c d e)

private theorem boundWrite {b s y k z p name}
    (hit : (liftM (Check.recordBound s p name) : M _).run s = .ok ((k,z),y)) :
    Same b s z := by
  cases h : Check.recordBound s p name with
  | error d => rw [h] at hit; contradiction
  | ok val =>
    obtain ⟨key,t⟩ := val
    rw [h] at hit
    cases hit
    unfold Check.recordBound at h
    dsimp only at h
    repeat' first | split at h | contradiction | (cases h; exact ⟨rfl,rfl⟩)

private theorem advance_boundConstAt {n} (ih : Step n) e dec :
    Safe (Check.boundConstAt (n+1) e dec) := by
  rw [Check.boundConstAt.eq_def]
  dsimp only
  intro b r
  apply seq (Safe.withBody (ih.exprAt _ _ true))
  intro v
  split <;> apply seq
  all_goals try lexical_effect
  all_goals
    intro name s pre key t ok
    rw [StateT.run_bind,StateT.run_get,pure_bind] at ok
    dsimp only at ok
    obtain ⟨⟨k,z⟩,y,hit,rest⟩ := bindRun ok
    cases rest
    exact pre.trans (boundWrite hit)

private theorem advance_typeNamedAt {n} (_ih : Step n) a b :
    Safe (Check.typeNamedAt (n+1) a b) := by
  intro b r s pre v t ok
  have pass := BodyHistory.Pass.step n
  obtain ⟨_,owner,body,_⟩ := BodyHistory.Pass.aliasRun pass.bareAliasStepAt pass.tyAt ok
  exact pre.trans ⟨congrArg (view b) body,owner⟩

private theorem zero : Step 0 := by
  constructor
  · intros; rw [Check.tyAt.eq_1]; lexical_effect
  · intros; rw [Check.namedTypeAt.eq_1]; lexical_effect
  · intros; rw [Check.typeNamedAt.eq_1]; lexical_effect
  · intros; rw [Check.boundConstAt.eq_1]; lexical_effect
  · intros; rw [Check.constTyAt.eq_1]; lexical_effect
  · intros; rw [Check.exprAt.eq_1]; lexical_effect
  · intros; rw [Check.exprInnerAt.eq_1]; lexical_effect
  · intros; rw [Check.exprBodyAt.eq_1]; lexical_effect
  · intros; rw [Check.sameTypeAt.eq_1]; lexical_effect
  · intros; rw [Check.pathExprAt.eq_1]; lexical_effect
  · intros; rw [Check.resolveCtorAt.eq_1]; lexical_effect
  · intros; rw [Check.structExprAt.eq_1]; lexical_effect
  · intros; rw [Check.callArgsAt.eq_1]; lexical_effect
  · intros; rw [Check.callExprAt.eq_1]; lexical_effect
  · intros; rw [Check.defKey?At.eq_1]; lexical_effect
  · intros; rw [Check.methodExprAt.eq_1]; lexical_effect
  · intros; rw [Check.binaryAt.eq_1]; lexical_effect
  · intros; rw [Check.defaultBinaryAt.eq_1]; lexical_effect
  · intros; rw [Check.typedChainAt.eq_1]; lexical_effect
  · intros; rw [Check.binaryValuesAt.eq_1]; lexical_effect
  · intros; rw [Check.pairAt.eq_1]; lexical_effect
  · intros; rw [Check.pairRhsAt.eq_1]; lexical_effect
  · intros; rw [Check.ifExprAt.eq_1]; lexical_effect
  · intros; rw [Check.blockAt.eq_1]; lexical_effect
  · intros; rw [Check.letPatternAt.eq_1]; lexical_effect
  · intros; rw [Check.domainWantAt.eq_1]; lexical_effect
  · intros; rw [Check.valueDomainAt.eq_1]; lexical_effect
  · intros; rw [Check.bindersAt.eq_1]; lexical_effect
  · intros; rw [Check.namesAt.eq_1]; lexical_effect
  · intros; rw [Check.mapOfAt.eq_1]; lexical_effect
  · intros; rw [Check.patternAt.eq_1]; lexical_effect
  · intros; rw [Check.actionCallAt.eq_1]; lexical_effect
  · intros; rw [Check.instGenericAt.eq_1]; lexical_effect
  · intros; rw [Check.instTysAt.eq_1]; lexical_effect
  · intros; rw [Check.matchPatAt.eq_1]; lexical_effect
  · intros; rw [Check.stampImplAt.eq_1]; lexical_effect
  · intros; rw [Check.ensureMonoAt.eq_1]; lexical_effect
  · intros; rw [Check.pureMethodAt.eq_1]; lexical_effect
  · intros; rw [Check.selfCallAt.eq_1]; lexical_effect

theorem step (n : Nat) : Step n := by
  induction n with
  | zero => exact zero
  | succ n ih =>
    constructor
    · intros; rw [Check.tyAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.namedTypeAt.eq_def]; dsimp -zeta only; lexical_effect
    · exact advance_typeNamedAt ih
    · exact advance_boundConstAt ih
    · intros; rw [Check.constTyAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.exprAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.exprInnerAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.exprBodyAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.sameTypeAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.pathExprAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.resolveCtorAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.structExprAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.callArgsAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.callExprAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.defKey?At.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.methodExprAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.binaryAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.defaultBinaryAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.typedChainAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.binaryValuesAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.pairAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.pairRhsAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.ifExprAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.blockAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.letPatternAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.domainWantAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.valueDomainAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.bindersAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.namesAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.mapOfAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.patternAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.actionCallAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.instGenericAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.instTysAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.matchPatAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.stampImplAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.ensureMonoAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.pureMethodAt.eq_def]; dsimp -zeta only; lexical_effect
    · intros; rw [Check.selfCallAt.eq_def]; dsimp -zeta only; lexical_effect

/-- Step statements, including action lets and pattern guards, may
bind names but cannot turn a callable into a model constant. -/
private theorem stepStmt (n : Nat) (stmt : _root_.Surface.Stmt) (r : St) :
    From true r (Check.stepStmtAt n stmt) := by
  cases n with
  | zero => rw [Check.stepStmtAt.eq_1]; lexical_effect
  | succ n =>
    have ih := step n
    rw [Check.stepStmtAt.eq_def]
    dsimp -zeta only
    lexical_effect

private theorem valueLet (n : Nat) (p : Pattern) (ann : Option TypeExpr) (v : Expr) (r : St) :
    From true r (do
      let w ← ann.mapM (Check.tyAt n)
      let vv ← Check.exprAt n v w
      Check.letPatternAt n p vv.ty vv.plain) := by
  have ih := step n
  lexical_effect

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.Lexical

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St)

/-- The five fields used by Frame.transport. Other checker fields,
including resolution caches and recording tables, may change. -/
def Preserves (a z : St) : Prop :=
  z.body = a.body ∧ z.cur = a.cur ∧ z.within = a.within ∧
    z.record = a.record ∧ z.staticOnly = a.staticOnly

private theorem fields {s t : St} (lex : t.body = s.body ∧ t.within = s.within)
    (eff : BodyHistory.Pass.Effect true s t) : Preserves s t :=
  ⟨lex.1,eff.cur,lex.2,eff.record,eff.staticOnly⟩

/-- Even when a child is translated directly by trAt, the following
operand is checked with the lexical environment of the caller. -/
theorem exprPreserves {n x w s v t} (run : (Check.exprAt n x w).run s = .ok (v,t)) :
    Preserves s t :=
  fields (((Lexical.step n).exprAt x w).run run) (((BodyHistory.Pass.step n).exprAt x w).run run)

/-- A block chosen to type its siblings leaves its scope before the
checker visits the first condition. Keep its recording effects. -/
theorem blockPreserves {n x w s v t} (run : (Check.blockAt n x w).run s = .ok (v,t)) :
    Preserves s t :=
  fields (((Lexical.step n).blockAt x w).run run) (((BodyHistory.Pass.step n).blockAt x w).run run)

/-- Joined siblings and fixed-width membership probes may stop before
expectedV. Use the real inner state in this case. -/
theorem innerPreserves {n x w s v t} (run : (Check.exprInnerAt n x w).run s = .ok (v,t)) :
    Preserves s t :=
  fields (((Lexical.step n).exprInnerAt x w).run run) (((BodyHistory.Pass.step n).exprInnerAt x w).run run)

/-- In particular a negative probe on the return path preserves the
frame for the ordinary expression that follows it. -/
theorem probePreserves {n x s v t} (run : (Check.actionCallAt n x).run s = .ok (v,t)) :
    Preserves s t :=
  fields (((Lexical.step n).actionCallAt x).run run) (((BodyHistory.Pass.step n).actionCallAt x).run run)

/-- The pattern and branch may both write recordings. Only the scope
opened for this arm disappears at leave. -/
theorem armPreserves {d p ty e w s a pat u v m t}
    (enter : Check.enter.run s = .ok ((),a))
    (pattern : (Check.patternAt d p ty none).run a = .ok (pat,u))
    (body : (Check.exprAt d e w).run u = .ok (v,m))
    (leave : Check.leave.run m = .ok ((),t)) : Preserves s t := by
  cases enter
  cases leave
  obtain ⟨outer,owner⟩ := (Lexical.step d).patternAt p ty none _ ⟨rfl,rfl⟩ pattern
  have eff := ((BodyHistory.Pass.step d).patternAt p ty none).run (b := true) pattern
  obtain ⟨lex,cur,own,recFlag,mode⟩ := exprPreserves body
  refine ⟨?_,cur.trans eff.cur,own.trans owner,recFlag.trans eff.record,mode.trans eff.staticOnly⟩
  change { m.body with scopes := m.body.scopes.tail } = s.body
  rw [lex]
  exact outer

/-- Project the context even when the innermost scope changes. -/
private theorem sameContext {s t} (same : Lexical.Same true s t) : t.body.ctx = s.body.ctx :=
  show (Lexical.view true t.body).ctx = (Lexical.view true s.body).ctx from
    congrArg Check.Body.ctx same.1

theorem stepContext {n stmt s t} (run : (Check.stepStmtAt n stmt).run s = .ok ((),t)) :
    t.body.ctx = s.body.ctx :=
  sameContext (Lexical.stepStmt n stmt s ⟨rfl,rfl⟩ run)

theorem letContext {n p v s t} {ann : Option TypeExpr}
    (run : (do
      let w ← ann.mapM (Check.tyAt n)
      let vv ← Check.exprAt n v w
      Check.letPatternAt n p vv.ty vv.plain : Check.M Unit).run s = .ok ((),t)) :
    t.body.ctx = s.body.ctx :=
  sameContext (Lexical.valueLet n p ann v s ⟨rfl,rfl⟩ run)

theorem patternContext {n p ty s v t} (run : (Check.patternAt n p ty none).run s = .ok (v,t)) :
    t.body.ctx = s.body.ctx :=
  sameContext ((Lexical.step n).patternAt p ty none s ⟨rfl,rfl⟩ run)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
