import Pipeline.Surface.Tr.Whole.Records.BodyStmtBoundary
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRhsSlots
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingSetup
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingComprehensions
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingIf
import Pipeline.Surface.Tr.Whole.Records.BodyStmtOrder

/-! F0019, #440. Apply shared recording rules to the checked heads on
either side of an initializer, keeping the expression call out of both. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Want
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.RecordingFrame BodyHistory.Slots
open BodyLimits.Occurrence
open BodyQuant (wantPolicy)

variable {k : Focus} {act : Bool} {d n : Nat} {b u z a finish : St}
  {tail e : SExpr} {ret : Check.Ty} {out : Option V} {xs : List SStmt}
  {p : _root_.Surface.Pattern} {ann : Ann} {w : Option Check.Ty} {v : V} {s : Span}

abbrev Across (k : Focus) := Carries (wantPolicy k.key) (Active k)

/-- Reuse the shared block calls at the checker's actual depth. Range
endpoints can run in the declaration unit even inside a method. -/
structure LocalRules (k : Focus) : Prop where
  bound : ∀ i, i+3 < checkDepth → ∀ j x, Good (quiet k.key j) x →
    Walks (wantPolicy k.key) (quiet k.key j) (Check.exprBodyAt i x (some .int))
  body : ∀ i, i+2 ≤ checkDepth → ∀ x w, Good k x →
    Walks (wantPolicy k.key) k (Check.exprBodyAt i x w)

/-- A literal-set membership probe may stop between the intrinsic
stamp and the expected-value check. -/
theorem LocalRules.inner (rules : LocalRules k) (le : d+1 ≤ checkDepth) (src : Good k e) :
    Walks (wantPolicy k.key) k (Check.exprInnerAt d e w) := by
  cases d with
  | zero => rw [Check.exprInnerAt]; exact Walks.failure _
  | succ d => exact Walks.exprInnerAt (BodyQuant.wantValues _) src (rules.body d le _ _ src)

theorem LocalRules.expr (rules : LocalRules k) (d : Nat) (le : d ≤ checkDepth) (e w)
    (src : Good k e) : Walks (wantPolicy k.key) k (Check.exprAt d e w) := by
  intro start value finish run
  obtain ⟨i,_,_,rfl,_⟩ := BodyExpr.traceExpr run
  exact Walks.exprAt (BodyQuant.wantValues _) src (rules.body i le e w src) run

theorem LocalRules.calls (rules : LocalRules k) :
    BlockCalls (wantPolicy k.key) k checkDepth :=
  .ofExpressions (BodyQuant.wantPassive _) (BodyQuant.wantValues _) rules.bound rules.expr

/-- At the selected RHS the outer span is live. Only the receiver,
type arguments and value arguments are disjoint. The shared probe
rule takes exactly that evidence, including on a negative result. -/
theorem LocalRules.probe (rules : LocalRules k) (lt : d+1 < checkDepth) (good : Good k e.k) :
    Walks (wantPolicy k.key) k (Check.actionCallAt d e) := by
  have ok := BodyQuant.wantPassive k.key
  have home := Walks.declarationType ok (BodyQuant.wantValues _) rules.bound
  cases d with
  | zero => rw [Check.actionCallAt.eq_def]; exact Walks.failure _
  | succ d =>
    refine Walks.actionCallAt ok good (fun x => rules.expr d (by omega) x none) ?_ ?_
      (Walks.ensureMonoAt ok (fun i _ => home i (by omega)))
    · intro args src ps name sp
      cases d with
      | zero => rw [Check.callArgsAt.eq_def]; exact Walks.failure _
      | succ d => exact Walks.callArgsAt src (rules.expr d (by omega)) ps name sp
    · intro base ts loc src
      cases d with
      | zero => rw [Check.instGenericAt.eq_def]; exact Walks.failure _
      | succ d =>
        apply BodyExpr.Ordinary.generic (rules.calls.ty d (by omega)) _ src
        intro tys
        cases d with
        | zero => rw [Check.instTysAt.eq_def]; exact Walks.failure _
        | succ d => exact BodyExpr.Ordinary.instanceTypes ok (home d (by omega))

/-- Binding writes change only the lexical scopes, including the
checker-generated slots in destructuring patterns. -/
theorem installed (k : Focus) (b : St) (ws : List BodyBindings.Write) :
    Across k b (ws.foldl BodyBindings.push b) := by
  induction ws generalizing b with
  | nil => exact Carries.refl _
  | cons x xs ih =>
    have one : Across k b (BodyBindings.push b x) := by
      intro active
      refine ⟨⟨active.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,active.mode⟩,?_⟩
      refine .checked (f := modify (fun s => BodyBindings.push s x)) (y := ()) rfl ?_
      intro _ _ _ run
      cases run
      exact ⟨rfl,rfl⟩
    exact one.trans (ih _)

private theorem annotation (rules : LocalRules k) (le : d ≤ checkDepth) (good : Good k ann)
    (run : (ann.mapM (Check.tyAt d)).run b = .ok (w,z)) : Across k b z := by
  cases ann with
  | none => cases run; exact Carries.refl _
  | some t =>
    rw [Option.mapM_some,← bind_pure_comp] at run
    obtain ⟨_,_,ty,ret⟩ := bindRun run
    cases ret
    exact rules.calls.ty d le _ (good t rfl) ty

private theorem LocalRules.pattern (rules : LocalRules k) (i : Nat) (lt : i+1 < checkDepth)
    (p t) : Walks (wantPolicy k.key) k (Check.patternAt i p t none) :=
  Walks.guardPattern (BodyQuant.wantPassive _) (BodyQuant.wantValues _) rules.bound i (by omega) p t none

/-- Away from the selected RHS the whole statement is disjoint.
Use the committed run directly for both kinds of block. -/
theorem LocalRules.head {stmt} (rules : LocalRules k) (lt : d < checkDepth)
    (good : Good k stmt)
    (run : (if act then Check.stepStmtAt d stmt else binding d stmt).run b = .ok ((),a)) :
    Across k b a := by
  have ok := BodyQuant.wantPassive k.key
  cases act
  · exact rules.calls.binding ok (Nat.le_of_lt lt) stmt good run
  exact rules.calls.statement ok rules.pattern lt stmt good run

theorem remaining (rules : LocalRules k) (depth : d = checkDepth-1)
    (trace : Suffixes d ret tail finish act out b xs)
    (apart : Slots.Apart k.key.span (suffixSites n xs tail)) : Across k b finish := by
  subst d
  induction trace with
  | value run =>
    rw [suffixNil] at apart
    exact rules.expr _ (by decide) _ _ (child.expr fun _ => apart) run
  | action run =>
    rw [suffixNil] at apart
    exact rules.calls.actionTail (BodyQuant.wantPassive _) rules.pattern (by decide)
      _ _ (child.expr fun _ => apart) run
  | cons run _ _ ih =>
    rw [suffixCons] at apart
    obtain ⟨first,rest⟩ := apart.seq growsStmt growsSuffix
    exact (rules.head (by decide) (child.stmt fun _ => first) run).trans (ih rest)

private theorem beginRhs (rules : LocalRules k)
    (depth : (if act then d+1 else d) = checkDepth-1) (good : Good k ann) (sep : Good k e.k)
    (start : BeforeRhs (p := p) act d b ann e w z) : Across k b z := by
  cases act <;> simp only [Bool.false_eq_true,↓reduceIte] at depth
  · exact annotation rules (by omega) good start
  obtain ⟨_,_,read,test⟩ := start
  exact (annotation rules (by omega) good read).trans (rules.probe (by omega) sep test)

/-- These initializers introduce scopes inside the value check.
The occurrence of the parent itself need not be disjoint. -/
inductive ScopedBody : SExpr → Prop where
  | block {b sp} : ScopedBody (.mk (.block b) sp)
  | quant {q bs b sp} : ScopedBody (.mk (.quant q bs b) sp)
  | setOf {x bs guard sp} : ScopedBody (.mk (.setOf x bs guard) sp)
  | seqOf {x bs guard sp} : ScopedBody (.mk (.seqOf x bs guard) sp)
  | mapOf {x y bs sp} : ScopedBody (.mk (.mapOf x y bs) sp)

theorem ScopedBody.walk (shape : ScopedBody e) (rules : LocalRules k)
    (src : Good k e.k) (le : d ≤ checkDepth) :
    Walks (wantPolicy k.key) k (Check.exprBodyAt d e w) := by
  have ok := BodyQuant.wantPassive k.key
  have calls := rules.calls
  cases d with
  | zero => rw [Check.exprBodyAt]; exact Walks.failure _
  | succ d =>
    have smaller : d ≤ checkDepth := Nat.le_of_succ_le le
    cases shape with
    | block =>
      rw [Check.exprBodyAt.eq_def]
      exact calls.value ok smaller _ _ src.takeExprKind_block
    | quant =>
      obtain ⟨binders,body⟩ := src.takeExprKind_quant
      exact Walks.quantBody ok (calls.binders ok smaller _ _ binders)
        (calls.value ok smaller _ _ body)
    | @setOf x bs guard sp =>
      obtain ⟨item,binders,filter⟩ := src.takeExprKind_setOf
      exact Walks.comprehension false (filter := guard) (value := x) ok
        (calls.binders ok smaller bs false binders)
        (fun f eq => rules.expr d smaller f _ (filter _ eq))
        (rules.expr d smaller _ _ item)
    | @seqOf x bs guard sp =>
      obtain ⟨item,binders,filter⟩ := src.takeExprKind_seqOf
      exact Walks.comprehension true (filter := guard) (value := x) ok
        (calls.binders ok smaller bs true binders)
        (fun f eq => rules.expr d smaller f _ (filter _ eq))
        (rules.expr d smaller _ _ item)
    | @mapOf x y bs sp =>
      rw [Check.exprBodyAt.eq_def]
      change Walks _ k (Check.mapOfAt d x y bs w sp)
      cases d with
      | zero => rw [Check.mapOfAt.eq_def]; exact Walks.failure _
      | succ d =>
        refine Walks.mapOfAt ok src ?_ (fun xs => calls.binders ok (by omega) xs false)
          (rules.expr d (by omega))
        intro dom expected good
        cases d with
        | zero => rw [Check.domainWantAt.eq_def]; exact Walks.failure _
        | succ d =>
          apply Walks.domainWantAt
          cases dom with
          | in_ e => exact calls.domain (by omega) e _ false good
          | type t => exact calls.ty _ (by omega) t good

private theorem tupleSteps {es ws vs} (rules : LocalRules k) (le : d ≤ checkDepth)
    (checked : BodyExpr.Items d b es ws z vs) (src : Good k es) : Across k b z := by
  induction checked with
  | nil => exact Carries.refl _
  | cons run _ ih =>
    exact (rules.expr d le _ _ (src _ (.head _)) run).trans
      (ih (fun x mem => src x (List.mem_cons_of_mem _ mem)))

/-- A successful element visit carries the selected observation and
the source invariant needed for the next element. -/
def ElementWalk (pol : Policy) (ready : St → Prop) (d : Nat) (e : SExpr) : Prop :=
  ∀ ⦃hint b v z⦄, (Check.exprAt d e hint).run b = .ok (v,z) → Carries pol ready b z

variable {pol : Policy} {ready : St → Prop}

theorem mapSteps {es kt vt kw vw}
    (rows : BodyExpr.Rows d kt vt b es kw vw z)
    (src : ∀ pair ∈ es, ElementWalk pol ready d pair.1 ∧ ElementWalk pol ready d pair.2) :
    Carries pol ready b z := by
  induction rows with
  | nil => exact Carries.refl _
  | cons key value _ _ _ ih =>
    have pair := src _ (.head _)
    exact (pair.1 key).trans
      ((pair.2 value).trans
        (ih (fun x mem => src x (List.mem_cons_of_mem _ mem))))

/-- The seed, when present, is checked before the loop and is only
reused at its source position. All other indices pay one child check. -/
theorem siblingSteps {es t}
    (order : BodyExpr.Schedule d es b t z w) (src : ∀ e ∈ es, ElementWalk pol ready d e) :
    Carries pol ready b z := by
  have item (i) (mem : i ∈ List.range es.length) : ElementWalk pol ready d es[i]! := by
    rw [getElem!_pos es i (List.mem_range.mp mem)]
    exact src _ (List.getElem_mem _)
  have rest {pre a indices expected z} (steps : BodyExpr.Steps d es pre t a indices expected z)
      (subset : indices ⊆ List.range es.length) : Carries pol ready a z := by
    induction steps with
    | nil => exact Carries.refl _
    | check _ run _ _ ih =>
      exact (item _ (subset (.head _)) run).trans
        (ih (fun _ mem => subset (List.mem_cons_of_mem _ mem)))
    | reuse _ _ ih => exact ih (fun _ mem => subset (List.mem_cons_of_mem _ mem))
  cases order with
  | direct _ steps => exact rest steps (fun _ h => h)
  | seed pick checked _ steps =>
    have mem := (BodyExpr.seedIndexRun pick).2 _ rfl
    exact (item _ mem checked).trans (rest steps (fun _ h => h))

theorem collectionWalk (lit : BodyLayout.CollectionLiteral) (rules : LocalRules k)
    (src : Good k lit.kind) (le : d ≤ checkDepth) :
    Walks (wantPolicy k.key) k (Check.exprBodyAt d (.mk lit.kind s) w) := by
  intro start val finish run
  cases d with
  | zero => rw [Check.exprBodyAt] at run; contradiction
  | succ d =>
    cases lit with
    | pairs =>
      obtain ⟨_,_,_,rows⟩ := BodyExpr.mapRun run
      apply mapSteps rows
      intro pair mem
      have pairGood := src _ mem
      exact ⟨fun {_ _ _ _} run => rules.expr d (by omega) _ _ pairGood.1 run,
        fun {_ _ _ _} run => rules.expr d (by omega) _ _ pairGood.2 run⟩
    | values shape es =>
      cases shape with
      | tuple =>
        obtain ⟨_,items,_⟩ := BodyExpr.tupleRun run
        exact tupleSteps rules (Nat.le_of_succ_le le) items src
      | set =>
        cases es with
        | nil =>
          rw [Check.exprBodyAt.eq_def] at run
          simp only [BodyLayout.CollectionLiteral.kind,_root_.Surface.Expr.k,List.isEmpty_nil,↓reduceIte] at run
          split at run <;> cases run <;> exact Carries.refl _
        | cons =>
          obtain ⟨i,_,rfl,_,order⟩ := BodyExpr.setRun run
          exact siblingSteps order fun e mem {_ _ _ _} run => rules.expr i (by omega) e _ (src e mem) run
      | seq =>
        cases es with
        | nil =>
          rw [Check.exprBodyAt.eq_def] at run
          simp only [BodyLayout.CollectionLiteral.kind,_root_.Surface.Expr.k,List.isEmpty_nil,↓reduceIte] at run
          split at run <;> cases run <;> exact Carries.refl _
        | cons =>
          obtain ⟨i,_,rfl,_,order⟩ := BodyExpr.seqRun run
          exact siblingSteps order fun e mem {_ _ _ _} run => rules.expr i (by omega) e _ (src e mem) run

/-- At the outer if, the chain stamps only the nested branch sites.
The shared conditional rule includes a possible early inference call. -/
theorem conditionalWalk {test yes other} (rules : LocalRules k)
    (src : Good k (ExprKind.if_ test yes (some other))) (le : d ≤ checkDepth) :
    Walks (wantPolicy k.key) k
      (Check.exprBodyAt d (.mk (.if_ test yes (some other)) s) w) := by
  cases d with
  | zero => rw [Check.exprBodyAt]; exact Walks.failure _
  | succ d =>
    rw [Check.exprBodyAt.eq_def]
    change Walks _ k (Check.ifExprAt d (.mk (.if_ test yes (some other)) s) w)
    cases d with
    | zero => rw [Check.ifExprAt]; exact Walks.failure _
    | succ d =>
      exact Walks.ifExprAt (rules.expr d (by omega))
        (rules.calls.value (BodyQuant.wantPassive _) (by omega)) (BodyQuant.wantValues _) src

def InnerWalk (pol : Policy) (ready : St → Prop) (d : Nat) (e : SExpr) : Prop :=
  ∀ ⦃hint b v z⦄, (Check.exprInnerAt d e hint).run b = .ok (v,z) → Carries pol ready b z

theorem membershipSteps {l r : SExpr}
    (run : (Check.binaryAt (d+1) .in_ l r w s).run b = .ok (v,z))
    (left : ElementWalk pol ready d l) (right : ElementWalk pol ready d r)
    (probe : ∀ ⦃a x m⦄, (Check.exprInnerAt d l (some (Check.probeTy .int))).run a = .ok (x,m) →
      Carries pol ready a m)
    (expected : ∀ ⦃a x y m⦄, (Check.expectedV l x (some (Check.probeTy .int))).run a = .ok (y,m) →
      Carries pol ready a m) : Carries pol ready b z := by
  obtain ⟨_,_,_,_,_,_,_,_,order⟩ := BodyQuant.probeRun run
  cases order with
  | literal _ lhs width rhs =>
    refine (probe lhs).trans (Carries.trans ?_ (right rhs))
    rcases BodyQuant.literalProbe width with ⟨_,_,rfl⟩ | ⟨_,_,_,meet⟩
    · exact Carries.refl _
    · exact expected meet
  | infer _ test lhs rhs =>
    cases BodyExpr.contextProbe test
    exact (left lhs).trans (right rhs)
  | known _ test rhs _ lhs =>
    cases BodyExpr.contextProbe test
    exact (right rhs).trans (left lhs)

theorem membershipWalk {l r : SExpr} (rules : LocalRules k)
    (src : Good k (ExprKind.binary .in_ l r)) (le : d ≤ checkDepth) :
    Walks (wantPolicy k.key) k (Check.exprBodyAt d (.mk (.binary .in_ l r) s) w) := by
  obtain ⟨left,right⟩ := src.takeExprKind_binary
  match d with
  | 0 => rw [Check.exprBodyAt]; exact Walks.failure _
  | 1 =>
    rw [Check.exprBodyAt.eq_def]
    change Walks _ k (Check.binaryAt 0 .in_ l r w s)
    rw [Check.binaryAt]; exact Walks.failure _
  | i+2 =>
    intro b value z run
    rw [Check.exprBodyAt.eq_def] at run
    change (Check.binaryAt (i+1) .in_ l r w s).run b = .ok (value,z) at run
    exact membershipSteps run
      (fun {_ _ _ _} h => rules.expr i (by omega) l _ left h)
      (fun {_ _ _ _} h => rules.expr i (by omega) r _ right h)
      (fun {_ _ _} h => rules.inner (by omega) left h)
      (fun {_ _ _ _} h => Walks.expectedInt h)

/-- The sibling checker may infer the right side first. In the other
order its last call stops before the expected-value check. -/
theorem pairSteps {l r : SExpr} {p q : V}
    (run : (Check.pairAt (d+1) l r).run b = .ok ((p,q),z))
    (left : ElementWalk pol ready d l) (right : ElementWalk pol ready d r)
    (probe : InnerWalk pol ready (d-1) r) : Carries pol ready b z := by
  cases Binary.siblings run with
  | left _ lhs rhs _ _ => exact (left lhs).trans (probe rhs)
  | right _ rhs lhs _ _ => exact (right rhs).trans (left lhs)

theorem pairWalk {l r : SExpr} (rules : LocalRules k) (le : d ≤ checkDepth)
    (left : Good k l) (right : Good k r) :
    Walks (wantPolicy k.key) k (Check.pairAt d l r) := by
  cases d with
  | zero => rw [Check.pairAt]; exact Walks.failure _
  | succ d =>
    rintro b ⟨p,h⟩ z run
    exact pairSteps run
      (fun {_ _ _ _} h => rules.expr d (by omega) l _ left h)
      (fun {_ _ _ _} h => rules.expr d (by omega) r _ right h)
      (fun {_ _ _ _} h => rules.inner (by omega) right h)

theorem comparisonWalk {op l r} (kind : Binary.Equality op ∨ op = .le)
    (rules : LocalRules k) (src : Good k (ExprKind.binary op l r)) (le : d ≤ checkDepth) :
    Walks (wantPolicy k.key) k (Check.exprBodyAt d (.mk (.binary op l r) s) w) := by
  obtain ⟨left,right⟩ := src.takeExprKind_binary
  cases d with
  | zero => rw [Check.exprBodyAt]; exact Walks.failure _
  | succ d =>
    intro b value z run
    rcases kind with eq | rfl
    · obtain ⟨i,_,_,rfl,_,pair⟩ := Binary.equalityRun eq run
      exact pairWalk rules (by omega) left right pair
    · obtain ⟨i,_,_,rfl,_,pair,_⟩ := Binary.orderRun run
      exact pairWalk rules (by omega) left right pair

/-- Only the left spine of a repeated operator is flattened.
Implication checks its left input as a complete expression. -/
inductive ChainLeaf (op : _root_.Surface.BinaryOp) : SExpr → SExpr → Prop where
  | first {x} (stop : op = .implies ∨ BodyExpr.sameLeft op x ≠ true) : ChainLeaf op x x
  | left {l r s x} (flat : op ≠ .implies) (prev : ChainLeaf op l x) :
      ChainLeaf op (.mk (.binary op l r) s) x
  | right {l r s} (flat : op ≠ .implies) : ChainLeaf op (.mk (.binary op l r) s) r

theorem ChainLeaf.good {ρ} {f : FocusFor ρ} {op x} (leaf : ChainLeaf op e x)
    (src : Good f e) : Good f x := by
  induction leaf with
  | first => exact src
  | left _ _ ih => exact ih src.ofExpr.takeExprKind_binary.1
  | right => exact src.ofExpr.takeExprKind_binary.2

private theorem operandCarries {first t} (check : ElementWalk pol ready d e)
    (item : Binary.Operand first d t b e z) : Carries pol ready b z := by
  cases item with
  | logic _ run | numeric _ run _ => exact check run

private theorem chainCarries {op t j} (tree : Binary.Chain op d t b j e z)
    (ordinary : op = .implies → j = d)
    (check : ∀ x, ChainLeaf op e x → ElementWalk pol ready d x) : Carries pol ready b z := by
  induction tree with
  | first stop item => exact operandCarries (check _ (.first stop)) item
  | step rest _ item ih =>
    have flat : op ≠ .implies := by intro eq; specialize ordinary eq; omega
    exact (ih rest (fun x leaf => check x (.left flat leaf))).trans
      (operandCarries (check _ (.right flat)) item)

/-- Recover the successful chain at the operand depth, then follow
only its checked leaves, in order, through the recording interval. -/
theorem chainSteps {op l r} (kind : BodyExpr.Logical op ∨ BodyExpr.Arithmetic op)
    (other : ¬ BodyExpr.Paired op l)
    (run : (Check.exprBodyAt (d+1) (.mk (.binary op l r) s) w).run b = .ok (v,z))
    (left : ∀ x, ChainLeaf op l x → ElementWalk pol ready (d-1) x)
    (right : ElementWalk pol ready (d-1) r) : Carries pol ready b z := by
  have data : ∃ i t, d = i+1 ∧ Binary.Chain op i t b (i+4) (.mk (.binary op l r) s) z := by
    rcases kind with logic | arith
    · obtain ⟨i,depth,_,tree⟩ := BodyExpr.logicRun logic run
      exact ⟨i,_,depth,Binary.logicalChain tree⟩
    · obtain ⟨t,_,⟨single,_⟩ | ⟨_,i,depth,tree⟩⟩ := BodyExpr.arithmeticRun arith run
      · exact (other (.inr ⟨arith,single⟩)).elim
      exact ⟨i,t,depth,Binary.arithmeticChain arith tree⟩
  obtain ⟨i,t,rfl,tree⟩ := data
  cases tree with
  | step ordinary rest item =>
    exact (chainCarries rest ordinary left).trans (operandCarries right item)

theorem chainWalk {op l r} (kind : BodyExpr.Logical op ∨ BodyExpr.Arithmetic op)
    (other : ¬ BodyExpr.Paired op l)
    (rules : LocalRules k) (src : Good k (ExprKind.binary op l r)) (le : d ≤ checkDepth) :
    Walks (wantPolicy k.key) k (Check.exprBodyAt d (.mk (.binary op l r) s) w) := by
  cases d with
  | zero => rw [Check.exprBodyAt]; exact Walks.failure _
  | succ d =>
    intro b value z run
    obtain ⟨left,right⟩ := src.takeExprKind_binary
    exact chainSteps kind other run
      (fun x leaf {_ _ _ _} h => rules.expr _ (by omega) x _ (leaf.good left) h)
      (fun {_ _ _ _} h => rules.expr _ (by omega) r _ right h)

/-- The initial pair spends an extra step on inference unless the
caller supplied a set or sequence hint. Later operands share the
accumulator depth, even when the initial pair was inferred. -/
def firstCost (w : Option Check.Ty) : Nat :=
  if (w.map Check.isSetOrSeq).getD false then 2 else 3

inductive TypedLeaf (op : _root_.Surface.BinaryOp) (w : Option Check.Ty) :
    SExpr → SExpr → Nat → Prop where
  | start {l r s x} (atomic : BodyExpr.sameLeft op l ≠ true) (side : x = l ∨ x = r) :
      TypedLeaf op w (.mk (.binary op l r) s) x (firstCost w)
  | left {l r s x cost} (prev : TypedLeaf op w l x cost) :
      TypedLeaf op w (.mk (.binary op l r) s) x cost
  | later {l r s} (more : BodyExpr.sameLeft op l = true) :
      TypedLeaf op w (.mk (.binary op l r) s) r 2

theorem TypedLeaf.good {ρ} {f : FocusFor ρ} {op x cost} (leaf : TypedLeaf op w e x cost)
    (src : Good f e.k) : Good f x := by
  induction leaf with
  | start _ side =>
    obtain ⟨a,b⟩ := src.takeExprKind_binary
    rcases side with rfl | rfl <;> assumption
  | left _ ih => exact ih src.takeExprKind_binary.1.ofExpr
  | later => exact src.takeExprKind_binary.2

theorem typedSteps {op} (kind : BodyExpr.TypedOp op)
    (tree : BodyExpr.TypedOp.Spine op d w b e v z)
    (check : ∀ x cost, TypedLeaf op w e x cost →
      ElementWalk pol ready (d+2-cost) x ∧ InnerWalk pol ready (d+2-cost-1) x) :
    Carries pol ready b z := by
  induction tree with
  | start atomic pair combine =>
    cases (BodyExpr.TypedOp.values kind combine).1
    have left := check _ _ (.start atomic (.inl rfl))
    have right := check _ _ (.start atomic (.inr rfl))
    unfold BodyExpr.TypedOp.first at pair
    unfold firstCost at left right
    split at pair
    · rename_i hint
      rw [if_pos hint] at left right
      obtain ⟨_,_,lhs,more⟩ := bindRun pair
      obtain ⟨_,_,rhs,done⟩ := bindRun more
      cases done
      exact (left.1 lhs).trans (right.1 rhs)
    · rename_i infer
      rw [if_neg infer] at left right
      cases d with
      | zero => rw [Check.pairAt] at pair; contradiction
      | succ d => exact pairSteps pair left.1 right.1 right.2
  | extend rest pair combine ih =>
    cases (BodyExpr.TypedOp.values kind combine).1
    refine (ih (fun x cost leaf => check x cost (.left leaf))).trans ?_
    have right := check _ _ (.later (by cases rest <;> cases kind <;> rfl))
    unfold BodyExpr.TypedOp.next at pair
    split at pair
    · obtain ⟨_,_,rhs,done⟩ := bindRun pair
      cases done
      exact right.1 rhs
    · cases d with
      | zero => rw [Check.pairRhsAt] at pair; contradiction
      | succ d =>
        rw [Check.pairRhsAt.eq_def] at pair
        obtain ⟨_,_,rhs,done⟩ := bindRun pair
        obtain ⟨_,rfl,_⟩ := Binary.pairCompatible done
        exact right.2 rhs

theorem typedWalk {op l r} (kind : BodyExpr.TypedOp op)
    (rules : LocalRules k) (src : Good k (ExprKind.binary op l r)) (le : d ≤ checkDepth) :
    Walks (wantPolicy k.key) k (Check.exprBodyAt d (.mk (.binary op l r) s) w) := by
  cases d with
  | zero => rw [Check.exprBodyAt]; exact Walks.failure _
  | succ d =>
    intro b value z run
    obtain ⟨i,rfl,tree⟩ := BodyExpr.TypedOp.recover kind run
    apply typedSteps kind tree
    intro x cost leaf
    have good := leaf.good src
    constructor
    · exact fun {_ _ _ _} h => rules.expr _ (by omega) x _ good h
    · exact fun {_ _ _ _} h => rules.inner (by omega) good h

private theorem pairedValues {p q op l} (kind : BodyExpr.Paired op l)
    (run : (Check.binaryValuesAt d op p q s).run b = .ok (v,z)) : z = b := by
  rcases kind with ⟨_,scalar⟩ | ⟨arith,_⟩
  · cases d with
    | zero => rw [Check.binaryValuesAt] at run; contradiction
    | succ d =>
      rw [Check.binaryValuesAt.eq_def] at run
      cases scalar <;> dsimp only at run
      all_goals
        repeat' first
          | solve | cases run; rfl
          | solve
            | obtain ⟨_,_,fail,_⟩ := bindRun run
              obtain ⟨_,_,_,bad⟩ := bindRun fail
              contradiction
          | split at run
  · exact (BodyExpr.arithmeticValues arith run).1

/-- Recover the pair with its output state. The later scalar or
arithmetic result check does not write any checker tables. -/
theorem pairedRun {op l r} (kind : BodyExpr.Paired op l)
    (run : (Check.exprBodyAt (d+1) (.mk (.binary op l r) s) w).run b = .ok (v,z)) :
    ∃ i p q, d = i+3 ∧ (Check.pairAt (i+1) l r).run b = .ok ((p,q),z) := by
  rw [Check.exprBodyAt.eq_def] at run
  change (Check.binaryAt d op l r w s).run b = .ok (v,z) at run
  cases d with
  | zero => rw [Check.binaryAt] at run; contradiction
  | succ d =>
    have single : (Check.defaultBinaryAt d op l r w s).run b = .ok (v,z) := by
      rw [Check.binaryAt.eq_def] at run
      rcases kind with ⟨_,scalar⟩ | ⟨arith,one⟩
      · cases scalar <;> exact run
      · unfold BodyExpr.sameLeft at one
        dsimp only at run
        generalize l.k = lk at one run
        cases arith <;> cases lk <;> first | exact run | rw [ite_eq_right one] at run; exact run
    cases d with
    | zero => rw [Check.defaultBinaryAt] at single; contradiction
    | succ d =>
      have both : (Check.pairAt d l r >>= fun pq =>
          Check.binaryValuesAt d op pq.1 pq.2 s).run b = .ok (v,z) := by
        rw [Check.defaultBinaryAt.eq_def] at single
        rcases kind with ⟨_,scalar⟩ | ⟨arith,_⟩
        · cases scalar <;> exact single
        · cases arith <;> exact single
      obtain ⟨⟨p,q⟩,a,pair,combine⟩ := bindRun both
      cases pairedValues kind combine
      cases d with
      | zero => rw [Check.pairAt] at pair; contradiction
      | succ d => exact ⟨d,p,q,rfl,pair⟩

theorem pairedWalk {op l r} (kind : BodyExpr.Paired op l)
    (rules : LocalRules k) (src : Good k (ExprKind.binary op l r)) (le : d ≤ checkDepth) :
    Walks (wantPolicy k.key) k (Check.exprBodyAt d (.mk (.binary op l r) s) w) := by
  obtain ⟨left,right⟩ := src.takeExprKind_binary
  cases d with
  | zero => rw [Check.exprBodyAt]; exact Walks.failure _
  | succ d =>
    intro _ _ _ run
    obtain ⟨i,_,_,rfl,pair⟩ := pairedRun kind run
    exact pairWalk rules (by omega) left right pair

/-- The checker uses a pair for a single arithmetic operation and a
chain for a repeated left operator. Logical chains include implication,
whose left operand is always checked directly. -/
inductive BinaryOrder (op : _root_.Surface.BinaryOp) (l : SExpr) where
  | pair (kind : BodyExpr.Paired op l)
  | comparison (kind : Binary.Equality op ∨ op = .le)
  | chain (kind : BodyExpr.Logical op ∨ BodyExpr.Arithmetic op) (flat : ¬BodyExpr.Paired op l)
  | typed (kind : BodyExpr.TypedOp op)
  | member (kind : op = .in_)

private def arithmeticOrder {op} (arith : BodyExpr.Arithmetic op) (l : SExpr) : BinaryOrder op l :=
  if same : BodyExpr.sameLeft op l = true then
    .chain (.inr arith) (by
      rintro (⟨_,h⟩ | ⟨_,bad⟩)
      · cases arith <;> cases h
      · contradiction)
  else .pair (.inr ⟨arith,same⟩)

def binaryOrder (op : _root_.Surface.BinaryOp) (l : SExpr) : BinaryOrder op l := by
  cases op with
  | in_ => exact .member rfl
  | eq => exact .comparison (.inl (.inl rfl))
  | ne => exact .comparison (.inl (.inr rfl))
  | le => exact .comparison (.inr rfl)
  | and | or | implies =>
    apply BinaryOrder.chain (.inl (by simp [BodyExpr.Logical]))
    rintro (⟨_,h⟩ | ⟨h,_⟩) <;> cases h
  | add | div | rem | mul => exact arithmeticOrder (by constructor) l
  | sub | union | intersect | concat => exact .typed (by constructor)
  | lt | gt | ge | xor | shl | shr => exact .pair (.inl ⟨_,by constructor⟩)

theorem binaryWalk {op l r} (rules : LocalRules k)
    (src : Good k (ExprKind.binary op l r)) (le : d ≤ checkDepth) :
    Walks (wantPolicy k.key) k (Check.exprBodyAt d (.mk (.binary op l r) s) w) := by
  cases binaryOrder op l with
  | pair kind => exact pairedWalk kind rules src le
  | comparison kind => exact comparisonWalk kind rules src le
  | chain kind flat => exact chainWalk kind flat rules src le
  | typed kind => exact typedWalk kind rules src le
  | member eq => subst op; exact membershipWalk rules src le

/-- The checker can change mode below a path or a pattern. Use the
completed induction only for smaller bodies, with their actual mode. -/
theorem below (r : Address) (le : n+3 ≤ checkDepth) :
    BodyExpr.Ordinary.Below (wantPolicy r) r n :=
  fun mode i small => BodyExpr.Ordinary.intrinsic
    (BodyQuant.wantPassive r) (BodyQuant.wantValues r) mode i (by omega)

inductive FramedBody : SExpr → Prop where
  | generic {p ts name sp} : FramedBody (.mk (.genericPath p ts (some name)) sp)
  | struct {p ts fs base sp} : FramedBody (.mk (.struct p ts fs base) sp)
  | call {fn args sp} : FramedBody (.mk (.call fn args) sp)
  | method {recv name args sp} : FramedBody (.mk (.method recv name args) sp)
  | path {p sp} : FramedBody (.mk (.path p) sp)
  | match_ {x arms sp} : FramedBody (.mk (.match_ x arms) sp)
  | binary {op l r sp} : FramedBody (.mk (.binary op l r) sp)
  | conditional {test yes other sp} : FramedBody (.mk (.if_ test yes (some other)) sp)
  | scope {e : SExpr} : ScopedBody e → FramedBody e
  | operands {e : SExpr} : OperandBody (fun _ => True) e → FramedBody e
  | collection {s : Span} (lit : BodyLayout.CollectionLiteral) : FramedBody (.mk lit.kind s)

theorem FramedBody.walk (shape : FramedBody e) (rules : LocalRules k)
    (src : Good k e.k) (depth : d+2 ≤ checkDepth) :
    Walks (wantPolicy k.key) k (Check.exprBodyAt d e w) := by
  have le : d ≤ checkDepth := by omega
  cases shape with
  | path =>
    cases d with
    | zero => rw [Check.exprBodyAt]; exact Walks.failure _
    | succ d =>
      exact BodyExpr.Ordinary.pathReference (below _ depth)
        (BodyQuant.wantPassive _) (BodyQuant.wantValues _)
  | generic =>
    cases d with
    | zero => rw [Check.exprBodyAt]; exact Walks.failure _
    | succ d =>
      exact BodyExpr.Ordinary.genericReference (below _ depth)
        (BodyQuant.wantPassive _) (BodyQuant.wantValues _) src
  | struct =>
    cases d with
    | zero => rw [Check.exprBodyAt]; exact Walks.failure _
    | succ d =>
      exact BodyExpr.Ordinary.structOperands (below _ depth)
        (BodyQuant.wantPassive _) (BodyQuant.wantValues _) src
  | call =>
    cases d with
    | zero => rw [Check.exprBodyAt]; exact Walks.failure _
    | succ d =>
      exact BodyExpr.Ordinary.callOperands (below _ depth)
        (BodyQuant.wantPassive _) (BodyQuant.wantValues _) src
  | method =>
    cases d with
    | zero => rw [Check.exprBodyAt]; exact Walks.failure _
    | succ d =>
      exact BodyExpr.Ordinary.methodOperands (below _ depth)
        (BodyQuant.wantPassive _) (BodyQuant.wantValues _) src
  | @match_ x arms sp =>
    cases d with
    | zero => rw [Check.exprBodyAt]; exact Walks.failure _
    | succ d =>
      obtain ⟨subject,rows⟩ := Good.takeExprKind_match_ src
      refine BodyExpr.Ordinary.matchOperands (arms := arms.map (·,none)) (below _ depth)
        (BodyQuant.wantPassive _) (BodyQuant.wantValues _) subject ?_ (.inr ⟨arms,rfl,rfl⟩)
      intro row mem
      obtain ⟨arm,member,rfl⟩ := List.mem_map.mp mem
      exact ⟨rows _ member,fun _ h => by contradiction⟩
  | binary => exact binaryWalk rules src le
  | conditional => exact conditionalWalk rules src le
  | scope h => exact h.walk rules src le
  | operands h =>
    intro start value finish run
    refine h.carries src ?_ ?_ run
    · intro x i hint a y z smaller _ good hit
      exact rules.expr i (Nat.le_trans (Nat.le_of_lt smaller) le) x hint good hit
    · intro pos key a z write
      exact BodyExpr.Ordinary.nameRecord (BodyQuant.wantPassive _) _ _ write
  | collection lit => exact collectionWalk lit rules src le

/-- The cut follows the same heads as the checked suffix. The two
pieces are independent of what the expression writes in between. -/
structure Window (act : Bool) (d : Nat) (b : St) (xs : List SStmt) (tail e : SExpr)
    (z u : St) : Prop where
  slot : ∀ ret, SlotInSuffix e u ret tail act d b xs
  sides : ∀ {k : Focus} {n ret finish out}, LocalRules k → d = checkDepth-1 → k.key.span = e.sp →
    Room e.sp (suffixSites n xs tail) 1 →
    Suffixes d ret tail finish act out b xs → Across k b z ∧ Across k u finish ∧ Good k e.k

theorem Window.before {stmt}
    (head : (if act then Check.stepStmtAt d stmt else binding d stmt).run b = .ok ((),a))
    (site : Window act d a xs tail e z u) :
    Window act d b (stmt :: xs) tail e z u where
  slot ret := .next head (site.slot ret)
  sides := by
    intro k n ret finish out rules depth same room trace
    rw [suffixCons] at room
    obtain ⟨front,rest⟩ := room.split growsStmt (costSlot (site.slot ret))
    have free := front.none growsStmt
    rw [← same] at free
    cases trace with
    | cons run _ more =>
      rw [head] at run
      cases run
      obtain ⟨pre,post⟩ := site.sides rules depth same rest more
      exact ⟨(rules.head (d := d) (by rw [depth]; decide) (child.stmt fun _ => free) head).trans pre,post⟩

theorem Window.binding
    (ordinary : ∀ path fn name arg, e.k = .call (.mk (.path path) fn) [.mk name arg] →
      Check.pathText path ≠ "one_of" ∨ act = false)
    (start : BeforeRhs (p := p) act d b ann e w z)
    (run : (Check.exprAt d e w).run z = .ok (v,u)) :
    Window act (if act then d+1 else d) b (.let_ p ann e s :: xs) tail e z u where
  slot := by
    intro ret
    cases act
    · exact .value start run
    obtain ⟨_,_,read,test⟩ := start
    exact .step (fun _ _ _ _ eq => (ordinary _ _ _ _ eq).resolve_right (by decide)) read test run
  sides := by
    intro k n ret finish out rules depth same room trace
    rw [suffixCons,statements] at room
    have opt := growsOpt (sp := e.sp) (o := ann)
      (f := fun t => BodyLimits.Occurrence.visit n (.ty t)) fun _ => growsVisit
    have pair := Cost.seq opt (costRoot n e)
    obtain ⟨head,rest⟩ := room.split (Cost.seq growsVisit pair) growsSuffix
    obtain ⟨annRoom,inner⟩ := (head.split growsVisit pair).2.split opt (costRoot n e)
    have first := annRoom.none opt
    have last := rest.none growsSuffix
    rw [← same] at first last
    have good : Good k ann := fun _ i => child.ty fun _ => first.opt _ i
    refine ⟨beginRhs rules depth good (Slots.children inner same) start,?_,Slots.children inner same⟩
    cases act <;> simp only [Bool.false_eq_true,↓reduceIte] at trace depth
    · cases trace with
      | cons _ hd more =>
        cases hd with
        | value read rhs _ post _ =>
          change (ann.mapM (Check.tyAt d)).run b = .ok (w,z) at start
          rw [start] at read
          cases read
          rw [run] at rhs
          cases rhs
          apply Carries.trans _ (remaining rules depth more last)
          rw [post]
          exact installed _ _ _
    · obtain ⟨_,_,read,probe⟩ := start
      cases trace with
      | cons _ hd more =>
        cases hd with
        | step check intro post =>
          rw [read] at check
          cases check
          cases intro with
          | action test | destruct test => rw [probe] at test; cases test
          | choice draw one =>
            obtain ⟨_,eq⟩ := draw
            exact False.elim (((ordinary _ _ _ _ eq).resolve_right (by decide)) one)
          | value test rhs _ =>
            rw [probe] at test
            cases test
            rw [run] at rhs
            cases rhs
            apply Carries.trans _ (remaining rules depth more last)
            rw [post]
            exact installed _ _ _

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Want
