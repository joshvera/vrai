import Pipeline.Surface.Tr.Whole.Records.BodyRecordingIf
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingSetup

/-! F0019, #440. Join the expression and formula traversals to the
shared recording rules for the two ordinary observations. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.Ordinary
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots BodyHistory.RecordingFrame

variable {pol : Policy} {a : Address}

/-- An intrinsic body entered through exprAt has already spent two
units of checker fuel. Keep its actual mode, including generated jobs. -/
def Intrinsic (pol : Policy) (a : Address) : Prop :=
  ∀ (mode : Mode) d, d+2 ≤ checkDepth → ∀ e w,
    let k : Focus := ⟨a,mode⟩
    Good k e → Walks pol k (Check.exprBodyAt d e w)

/-- Lifted actions enter at full branch depth, even inside a formula
that has consumed most of its own fuel. -/
def FairBranches (pol : Policy) (a : Address) : Prop :=
  ∀ j e state, Good (quiet a j) e → Walks pol (quiet a j) (Check.stepBranch e state)

theorem Intrinsic.checked (bodies : Intrinsic pol a) (values : ValueRules pol a)
    (mode : Mode) (d : Nat) (le : d ≤ checkDepth) (e w)
    (src : Good (⟨a,mode⟩ : Focus) e) :
    Walks pol ⟨a,mode⟩ (Check.exprAt d e w) := by
  intro s v z run
  obtain ⟨i,_,_,rfl,_⟩ := traceExpr run
  exact Walks.exprAt values src (bodies mode i le e w src) run

/-- Integer endpoints, initializers, block expressions and formula
operands all use the same intrinsic traversal. -/
theorem Intrinsic.rules (bodies : Intrinsic pol a) (ok : Passive pol)
    (values : ValueRules pol a) (branches : FairBranches pol a) :
    RecordingFrame.Rules pol a := by
  have bounds : ∀ d, d+3 < checkDepth → ∀ j e, Good (quiet a j) e →
      Walks pol (quiet a j) (Check.exprBodyAt d e (some .int)) :=
    fun d lt j e => bodies (quiet a j).mode d (by omega) e (some .int)
  have calls : FormulaCalls pol a :=
    ⟨fun j => bodies.checked values (quiet a j).mode,
     fun j d le => Walks.declarationType ok values bounds d le j,branches⟩
  apply RecordingFrame.Rules.ofChecks ok values bounds
  · intro j e ty
    exact bodies (quiet a j).mode _ (by decide) e (some ty)
  · intro j key
    exact bodies.checked values (localMode j key)
  · intro j e state
    exact temporalFormula ok calls checkDepth state j e 0 false none
  · intro d _ j e state
    exact fairnessEntries ok calls d state j e 0

/-- The same ordinary frame rules out both kinds of fallback write. -/
theorem fallbackWrites {st : St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    (selected : BodyLimits.roots st = .ok rs) (state : c.st = st)
    (bodies : ∀ u sp, Intrinsic (policy u sp) ⟨u,none,sp,none,none⟩)
    (branches : ∀ u sp, FairBranches (policy u sp) ⟨u,none,sp,none,none⟩) :
    SkippedWrites rs c ∧ BooleanFallback rs c := by
  have frames := ordinaryFrames st fun u sp =>
    (bodies u sp).rules passive (pairValues (a := ⟨u,none,sp,none,none⟩) rfl)
      (branches u sp)
  exact ⟨skippedWritesOfFrame selected state frames.1,
    booleanFallbackOfTypeFrame selected state frames.1⟩

variable {k : Focus} {n : Nat}

/-- In the body at depth n+1, nested checks may switch units or
clear the caller mode. Each uses at most n units of fuel. -/
def Below (pol : Policy) (a : Address) (n : Nat) : Prop :=
  ∀ (mode : Mode) d, d ≤ n → ∀ e w,
    let k : Focus := ⟨a,mode⟩
    Good k e → Walks pol k (Check.exprBodyAt d e w)

theorem intrinsicOfStep
    (step : ∀ n, n+3 ≤ checkDepth → Below pol a n → ∀ (mode : Mode) e w,
      Good (⟨a,mode⟩ : Focus) e → Walks pol ⟨a,mode⟩ (Check.exprBodyAt (n+1) e w)) :
    Intrinsic pol a := by
  intro mode d
  induction d using Nat.strongRecOn generalizing mode with
  | ind d smaller =>
    intro le e w
    dsimp only
    intro src
    cases d with
    | zero => rw [Check.exprBodyAt.eq_def]; exact Walks.failure _
    | succ n =>
      exact step n le (fun m i lt => smaller i (by omega) m (by omega)) mode e w src

theorem Below.expression (ih : Below pol a n) (values : ValueRules pol a)
    (mode : Mode) (d : Nat) (le : d ≤ n) (e w)
    (src : Good (⟨a,mode⟩ : Focus) e) :
    Walks pol ⟨a,mode⟩ (Check.exprAt d e w) := by
  intro s v z run
  obtain ⟨i,_,_,rfl,_⟩ := traceExpr run
  exact Walks.exprAt values src (ih mode i (by omega) e w src) run

theorem Below.type (ih : Below pol a n) (ok : Passive pol) (values : ValueRules pol a)
    (d : Nat) (le : d ≤ n) (mode : Mode) :
    ∀ t, Good (⟨a,mode⟩ : Focus) t → Walks pol ⟨a,mode⟩ (Check.tyAt d t) := by
  induction d using Nat.strongRecOn generalizing mode with
  | ind d smaller =>
    apply Walks.focusType ok
    · intro i lt e
      exact ih.expression values mode i (by omega) e (some .int)
    · intro i lt u
      exact smaller i (by omega) (by omega) (quiet a u).mode

theorem Below.genericAt (ih : Below pol k.key n) (ok : Passive pol)
    (values : ValueRules pol k.key) (d : Nat) (le : d ≤ n)
    (key ts pos) (src : Good k ts) : Walks pol k (Check.instGenericAt d key ts pos) := by
  cases d with
  | zero => rw [Check.instGenericAt.eq_def]; exact Walks.failure _
  | succ d =>
    apply generic (ih.type ok values d (by omega) k.mode) _ src
    intro tys
    cases d with
    | zero => rw [Check.instTysAt.eq_def]; exact Walks.failure _
    | succ i =>
      exact instanceTypes ok fun u => ih.type ok values i (by omega) (quiet k.key u).mode

/-- A generic constructor reference evaluates type arguments and
records resolution, without checking a callable body. -/
theorem genericReference {p ts member pos w}
    (ih : Below pol k.key n) (ok : Passive pol) (values : ValueRules pol k.key)
    (src : Good k (_root_.Surface.Expr.mk (.genericPath p ts member) pos)) :
    Walks pol k (Check.exprBodyAt (n+1) (.mk (.genericPath p ts member) pos) w) := by
  apply Walks.fromEmpty
  intro start
  have inst : ∀ key, Lexical.Keeps (RecordingFrame.Prefix pol k start) (Check.instGenericAt n key ts pos) :=
    fun key => (Below.genericAt (k := k) ih ok values n (Nat.le_refl _) key ts pos
      src.ofExpr.takeExprKind_genericPath.2).extend
  have note : ∀ span res, Lexical.Keeps (RecordingFrame.Prefix pol k start) (Check.noteRes span res) :=
    fun _ _ => (nameRecord ok _ _).extend
  rw [Check.exprBodyAt.eq_def]
  dsimp only [_root_.Surface.Expr.k,_root_.Surface.Expr.sp]
  recording_pattern

/-- Derived fields record a resolved function name after the base
expression. A stored field only reads the plain-field table. -/
theorem fieldReference {base f pos w}
    (ih : Below pol k.key n) (ok : Passive pol) (values : ValueRules pol k.key)
    (src : Good k (_root_.Surface.Expr.mk (.field base f) pos)) :
    Walks pol k (Check.exprBodyAt (n+1) (.mk (.field base f) pos) w) := by
  apply Walks.fromEmpty
  intro start
  have child : Lexical.Keeps (RecordingFrame.Prefix pol k start) (Check.exprAt n base none) :=
    (ih.expression values k.mode n (Nat.le_refl _) base none src.ofExpr.takeExprKind_field.1).extend
  have note : ∀ span res, Lexical.Keeps (RecordingFrame.Prefix pol k start) (Check.noteRes span res) :=
    fun _ _ => (nameRecord ok _ _).extend
  rw [Check.exprBodyAt.eq_def]
  dsimp only [_root_.Surface.Expr.k]
  unfold Check.derivedField
  recording_pattern

theorem componentReference {base i isp pos w}
    (ih : Below pol k.key n) (values : ValueRules pol k.key)
    (src : Good k (_root_.Surface.Expr.mk (.component base i isp) pos)) :
    Walks pol k (Check.exprBodyAt (n+1) (.mk (.component base i isp) pos) w) := by
  apply Walks.fromEmpty
  intro start
  have child : Lexical.Keeps (RecordingFrame.Prefix pol k start) (Check.exprAt n base none) :=
    (ih.expression values k.mode n (Nat.le_refl _) base none src.ofExpr.takeExprKind_component).extend
  rw [Check.exprBodyAt.eq_def]
  dsimp only [_root_.Surface.Expr.k]
  recording_pattern

/-- The type returned by the base determines the index expectation. -/
theorem indexReference {base i pos w}
    (ih : Below pol k.key n) (values : ValueRules pol k.key)
    (src : Good k (_root_.Surface.Expr.mk (.index base i) pos)) :
    Walks pol k (Check.exprBodyAt (n+1) (.mk (.index base i) pos) w) := by
  obtain ⟨receiver,index⟩ := src.ofExpr.takeExprKind_index
  apply Walks.fromEmpty
  intro start
  have first : Lexical.Keeps (RecordingFrame.Prefix pol k start) (Check.exprAt n base none) :=
    (ih.expression values k.mode n (Nat.le_refl _) base none receiver).extend
  have next : ∀ t, Lexical.Keeps (RecordingFrame.Prefix pol k start) (Check.exprAt n i (some t)) :=
    fun t => (ih.expression values k.mode n (Nat.le_refl _) i (some t) index).extend
  rw [Check.exprBodyAt.eq_def]
  dsimp only [_root_.Surface.Expr.k]
  recording_pattern

/-- A negated fixed-width literal can return before the operand visit. -/
theorem unaryOperand {op e pos w}
    (ih : Below pol k.key n) (values : ValueRules pol k.key)
    (src : Good k (_root_.Surface.Expr.mk (.unary op e) pos)) :
    Walks pol k (Check.exprBodyAt (n+1) (.mk (.unary op e) pos) w) := by
  apply Walks.fromEmpty
  intro start
  have child : Lexical.Keeps (RecordingFrame.Prefix pol k start) (Check.exprAt n e none) :=
    (ih.expression values k.mode n (Nat.le_refl _) e none src.ofExpr.takeExprKind_unary).extend
  rw [Check.exprBodyAt.eq_def]
  dsimp only [_root_.Surface.Expr.k]
  recording_pattern

theorem rangeOperands {lo hi inc pos w}
    (ih : Below pol k.key n) (values : ValueRules pol k.key)
    (src : Good k (_root_.Surface.Expr.mk (.range lo hi inc) pos)) :
    Walks pol k (Check.exprBodyAt (n+1) (.mk (.range lo hi inc) pos) w) := by
  obtain ⟨low,high⟩ := src.ofExpr.takeExprKind_range
  rw [Check.exprBodyAt.eq_def]
  dsimp only [_root_.Surface.Expr.k]
  apply Walks.bind (ih.expression values k.mode n (Nat.le_refl _) lo (some .int) low)
  intro _
  apply Walks.bind (ih.expression values k.mode n (Nat.le_refl _) hi (some .int) high)
  intro _; exact Walks.pure _

/-- The checker zips the tuple with its effective expectations. The
left projection gives support even when no tuple hint is usable. -/
theorem tupleOperands {items pos w}
    (ih : Below pol k.key n) (values : ValueRules pol k.key)
    (src : Good k (_root_.Surface.Expr.mk (.tuple items) pos)) :
    Walks pol k (Check.exprBodyAt (n+1) (.mk (.tuple items) pos) w) := by
  rw [Check.exprBodyAt.eq_def]
  dsimp only [_root_.Surface.Expr.k]
  apply Walks.bind
  · apply Walks.fromEmpty
    intro start
    apply Lexical.listMap
    rintro ⟨e,t⟩ mem
    exact (ih.expression values k.mode n (Nat.le_refl _) e t
      (src.ofExpr.takeExprKind_tuple _ (List.of_mem_zip mem).1)).extend
  intro _; exact Walks.pure _

/-- Key and value expectations evolve separately. The checker visits
each key before its value and threads both hints through the loop. -/
theorem mapOperands {pairs pos w}
    (ih : Below pol k.key n) (values : ValueRules pol k.key)
    (src : Good k (_root_.Surface.Expr.mk (.map pairs) pos)) :
    Walks pol k (Check.exprBodyAt (n+1) (.mk (.map pairs) pos) w) := by
  have rows := src.ofExpr.takeExprKind_map
  rw [Check.exprBodyAt.eq_def]
  dsimp only [_root_.Surface.Expr.k]
  apply Walks.bind
  · apply Walks.loop
    rintro ⟨key,val⟩ mem hints
    have row := rows _ mem
    apply Walks.bind (ih.expression values k.mode n (Nat.le_refl _) key _ row.1)
    intro _
    apply Walks.bind (ih.expression values k.mode n (Nat.le_refl _) val _ row.2)
    intro _; exact Walks.pure _
  intro _
  repeat' first | exact Walks.pure _ | exact Walks.failure _ | split

/-- Without a hint, the checker probes for a context-free element,
checks it early and reuses the result at its original index. The
subsequent loop may use a different expected type at each visit. -/
theorem sameTypeOperands {items w}
    (ih : Below pol k.key n) (values : ValueRules pol k.key) (src : Good k items) :
    Walks pol k (Check.sameTypeAt n items w) := by
  cases n with
  | zero => rw [Check.sameTypeAt.eq_def]; exact Walks.failure _
  | succ n =>
    apply Walks.fromEmpty
    intro start
    have probe : ∀ e, Lexical.Keeps (RecordingFrame.Prefix pol k start) (Check.needsContext e) :=
      fun _ => Walks.extend Walks.needsContext
    have item : ∀ (i : Nat) t, Lexical.Keeps (RecordingFrame.Prefix pol k start)
        (Check.exprAt n items[i]! t) :=
      fun _ _ => (ih.expression values k.mode n (by omega) _ _ (Good.bang src Good.hole)).extend
    rw [Check.sameTypeAt.eq_def]
    dsimp only
    recording_pattern

theorem setOperands {items pos w}
    (ih : Below pol k.key n) (values : ValueRules pol k.key)
    (src : Good k (_root_.Surface.Expr.mk (.set items) pos)) :
    Walks pol k (Check.exprBodyAt (n+1) (.mk (.set items) pos) w) := by
  rw [Check.exprBodyAt.eq_def]
  dsimp only [_root_.Surface.Expr.k]
  split
  · split <;> first | exact Walks.pure _ | exact Walks.failure _
  · apply Walks.bind (sameTypeOperands (k := k) ih values src.ofExpr.takeExprKind_set)
    rintro ⟨_,_⟩; exact Walks.pure _

theorem sequenceOperands {items pos w}
    (ih : Below pol k.key n) (values : ValueRules pol k.key)
    (src : Good k (_root_.Surface.Expr.mk (.seq items) pos)) :
    Walks pol k (Check.exprBodyAt (n+1) (.mk (.seq items) pos) w) := by
  rw [Check.exprBodyAt.eq_def]
  dsimp only [_root_.Surface.Expr.k]
  split
  · split <;> first | exact Walks.pure _ | exact Walks.failure _
  · apply Walks.bind (sameTypeOperands (k := k) ih values src.ofExpr.takeExprKind_seq)
    rintro ⟨_,_⟩; exact Walks.pure _

/-- Qualified constructors can check a type alias in another unit.
The enclosing path or call pays for both lookup steps. -/
theorem Below.constructorAt (ih : Below pol k.key n) (ok : Passive pol)
    (values : ValueRules pol k.key) (d : Nat) (le : d ≤ n) (p w) :
    Walks pol k (Check.resolveCtorAt d p w) := by
  cases d with
  | zero => rw [Check.resolveCtorAt.eq_def]; exact Walks.failure _
  | succ d =>
    apply Walks.resolveCtorAt
    intro key name
    cases d with
    | zero => rw [Check.typeNamedAt.eq_def]; exact Walks.failure _
    | succ i =>
      exact typeNamed ok fun u => ih.type ok values i (by omega) (quiet k.key u).mode

/-- Only the constant and constructor paths can run type checks.
Local and atom hits record resolution in the original mode. -/
theorem pathReference {p pos w}
    (ih : Below pol k.key n) (ok : Passive pol) (values : ValueRules pol k.key) :
    Walks pol k (Check.exprBodyAt (n+1) (.mk (.path p) pos) w) := by
  rw [Check.exprBodyAt.eq_def]
  dsimp only [_root_.Surface.Expr.k]
  cases n with
  | zero => rw [Check.pathExprAt.eq_def]; exact Walks.failure _
  | succ n =>
    apply Walks.fromEmpty
    intro start
    have note : ∀ span res, Lexical.Keeps (RecordingFrame.Prefix pol k start)
        (Check.noteRes span res) := fun _ _ => (nameRecord ok _ _).extend
    have ctor : ∀ path t, Lexical.Keeps (RecordingFrame.Prefix pol k start)
        (Check.resolveCtorAt n path t) :=
      fun _ _ => (Below.constructorAt (k := k) ih ok values n (by omega) _ _).extend
    have constant : ∀ key sp, Lexical.Keeps (RecordingFrame.Prefix pol k start)
        (Check.constTyAt n key sp) := by
      intro key sp
      apply Walks.extend
      cases n with
      | zero => rw [Check.constTyAt.eq_def]; exact Walks.failure _
      | succ i =>
        exact constType ok fun u => ih.type ok values i (by omega) (quiet k.key u).mode
    rw [Check.pathExprAt.eq_def]
    dsimp only
    unfold Check.scopedPath Check.usedCtor Check.lookup
    recording_pattern

/-- Both named constructor and struct loops take shorthand through
pathExprAt. Only explicit fields and a struct update's base go through
exprAt. The shorthand check consumes no outer expression fuel. -/
theorem structOperands {p ts fields base pos w}
    (ih : Below pol k.key n) (ok : Passive pol) (values : ValueRules pol k.key)
    (src : Good k (_root_.Surface.Expr.mk (.struct p ts fields base) pos)) :
    Walks pol k (Check.exprBodyAt (n+1) (.mk (.struct p ts fields base) pos) w) := by
  obtain ⟨_,types,rows,spread⟩ := src.ofExpr.takeExprKind_struct
  rw [Check.exprBodyAt.eq_def]
  dsimp only [_root_.Surface.Expr.k,_root_.Surface.Expr.sp]
  cases n with
  | zero => rw [Check.structExprAt.eq_def]; exact Walks.failure _
  | succ d =>
    rw [Check.structExprAt.eq_def]
    dsimp -zeta only
    extract_lets expr path resolve field selfName given ctor literal lookup
    have row : ∀ x ∈ fields, ∀ ty, Walks pol k (field x.1 x.2 ty) := by
      rintro ⟨name,value⟩ mem ty
      cases value with
      | some e => exact ih.expression values k.mode d (by omega) _ _ (rows _ mem).fieldRow.unsome
      | none =>
        have short := pathReference (k := k) (p := ⟨[name],name.span⟩) (pos := name.span)
          (w := some ty) (n := d)
          (fun mode i le => ih mode i (by omega)) ok values
        rw [Check.exprBodyAt.eq_def] at short
        dsimp only [_root_.Surface.Expr.k] at short
        apply Walks.bind short
        intro _
        apply Walks.bind (Walks.expectTy _ _ _)
        intro _; exact Walks.pure _
    -- Constructor lookup rejects a spread before the field loop.
    have fallback : Walks pol k (ctor ()) := by
      unfold ctor
      apply Walks.bind (Below.constructorAt (k := k) ih ok values d (by omega) _ _)
      intro _
      split
      case h_2 => exact Walks.failure _
      dsimp only
      split
      · intro _ _ _ run; contradiction
      apply Walks.bind
      · apply Walks.fromEmpty
        intro start
        recording_pattern
      intro _
      apply Walks.bind
      · apply Walks.loop
        intro x mem acc
        split
        · split
          · intro _ _ _ run; contradiction
          apply Walks.bind (row _ mem _)
          intro _; exact Walks.pure _
        · intro _ _ _ run; contradiction
      intro _
      split
      · intro _ _ _ run; contradiction
      apply Walks.bind (nameRecord ok _ _)
      intro _; exact Walks.pure _
    have resolved : ∀ x, Walks pol k (literal x) := by
      intro x
      unfold literal
      split
      case h_2 => exact fallback
      apply Walks.bind
      · apply Walks.fromEmpty
        intro start
        recording_pattern
      intro _
      split
      case h_2 => exact fallback
      apply Walks.bind
      · apply Walks.loop
        intro x mem acc
        dsimp only
        split
        · split
          · intro _ _ _ run; contradiction
          apply Walks.bind (row _ mem _)
          intro _; exact Walks.pure _
        · unfold Check.derivedField
          apply Walks.fromEmpty
          intro start
          recording_pattern
      intro _
      split
      · apply Walks.bind (ih.expression values k.mode d (by omega) _ _ spread.unsome)
        intro _; exact Walks.pure _
      · dsimp only
        split
        · intro _ _ _ run; contradiction
        · exact Walks.pure _
    have named : ∀ x, Walks pol k (lookup x) := by
      intro x
      apply Walks.fromEmpty
      intro start
      have dst : ∀ i, Lexical.Keeps (RecordingFrame.Prefix pol k start) (literal i) :=
        fun i => (resolved i).extend
      have inst : ∀ key, Lexical.Keeps (RecordingFrame.Prefix pol k start)
          (Check.instGenericAt d key ts p.span) :=
        fun _ => (Below.genericAt (k := k) ih ok values d (by omega) _ _ _ types).extend
      unfold lookup Check.scopedPath
      recording_pattern
    clear_value selfName
    apply Walks.fromEmpty
    intro start
    have enter : ∀ i, Lexical.Keeps (RecordingFrame.Prefix pol k start) (lookup i) :=
      fun i => (named i).extend
    recording_pattern

theorem Below.arguments (ih : Below pol k.key n) (values : ValueRules pol k.key)
    (d : Nat) (le : d ≤ n) {args} (src : Good k args) (ps name pos) :
    Walks pol k (Check.callArgsAt d args ps name pos) := by
  cases d with
  | zero => rw [Check.callArgsAt.eq_def]; exact Walks.failure _
  | succ d => exact Walks.callArgsAt src (ih.expression values k.mode d (by omega)) _ _ _

theorem Below.ensure (ih : Below pol k.key n) (ok : Passive pol) (values : ValueRules pol k.key)
    (d : Nat) (le : d ≤ n) (id) : Walks pol k (Check.ensureMonoAt d id) :=
  Walks.ensureMonoAt ok (fun i lt u =>
    ih.type ok values i (by omega) (k.home u).mode) id

/-- The action arguments of enabled and steps_to are probes. A miss
can still have checked the receiver. -/
theorem Below.probe (ih : Below pol k.key n) (ok : Passive pol) (values : ValueRules pol k.key)
    (d : Nat) (le : d ≤ n) {e} (src : Good k e) :
    Walks pol k (Check.actionCallAt d e) := by
  cases d with
  | zero => rw [Check.actionCallAt.eq_def]; exact Walks.failure _
  | succ d =>
    exact Walks.actionCallAt ok src.ofExpr
      (fun x => ih.expression values k.mode d (by omega) x none)
      (fun _ => Below.arguments (k := k) ih values d (by omega))
      (Below.genericAt (k := k) ih ok values d (by omega))
      (Below.ensure (k := k) ih ok values d (by omega))

private theorem reference (ok : Passive pol) (key) : Walks pol k (Check.addRef key) := by
  unfold Check.addRef
  apply Walks.read
  intro _ _
  split
  · exact Walks.edit ok (fun _ => ⟨rfl,rfl,rfl⟩)
      (fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩)
  · exact Walks.pure _

theorem callOperands {callee args pos w}
    (ih : Below pol k.key n) (ok : Passive pol) (values : ValueRules pol k.key)
    (src : Good k (_root_.Surface.Expr.mk (.call callee args) pos)) :
    Walks pol k (Check.exprBodyAt (n+1) (.mk (.call callee args) pos) w) := by
  obtain ⟨fn,inputs⟩ := src.ofExpr.takeExprKind_call
  rw [Check.exprBodyAt.eq_def]
  dsimp only [_root_.Surface.Expr.k,_root_.Surface.Expr.sp]
  cases n with
  | zero => rw [Check.callExprAt.eq_def]; exact Walks.failure _
  | succ d =>
    rw [Check.callExprAt.eq_def]
    dsimp -zeta only
    extract_lets expr ctor checkArgs action wantOption named
    have params := Below.arguments (k := k) ih values d (by omega) inputs
    have positional : Walks pol k (Check.positional args) := by
      apply Walks.fromEmpty
      intro start
      unfold Check.positional
      recording_pattern
    have namedPath : Walks pol k (named ()) := by
      unfold named
      split
      case h_2 => exact Walks.failure _
      extract_lets text ts ordinary option
      have regular : Walks pol k (ordinary ()) := by
        apply Walks.fromEmpty
        intro start
        have note : ∀ sp res, Lexical.Keeps (RecordingFrame.Prefix pol k start)
            (Check.noteRes sp res) := fun _ _ => (nameRecord ok _ _).extend
        have ref : ∀ key, Lexical.Keeps (RecordingFrame.Prefix pol k start)
            (Check.addRef key) := fun _ => (reference ok _).extend
        have resolve : ∀ p, Lexical.Keeps (RecordingFrame.Prefix pol k start)
            (Check.resolveCtorAt d p w) :=
          fun _ => (Below.constructorAt (k := k) ih ok values d (by omega) _ _).extend
        have applyArgs : ∀ ps label, Lexical.Keeps (RecordingFrame.Prefix pol k start)
            (Check.callArgsAt d args ps label pos) := fun _ _ => (params _ _ _).extend
        unfold ordinary checkArgs ctor
        recording_pattern
      have opt : Walks pol k (option ()) := by
        unfold option
        split
        · apply Walks.bind positional
          intro _
          split
          · apply Walks.bind (ih.expression values k.mode d (by omega) _ _
              (inputs _ (.head _)).takeArg_mk)
            intro _; exact Walks.pure _
          · intro _ _ _ run; contradiction
        · exact regular
      apply Walks.bind
      · apply Walks.fromEmpty
        intro start
        unfold Check.unit
        recording_pattern
      intro _
      apply Walks.bind
      · apply Walks.fromEmpty
        intro start
        unfold Check.scalarType? Check.q Check.unit
        recording_pattern
      intro _
      split
      · apply Walks.bind (params _ _ _)
        intro _; exact Walks.pure _
      clear_value text
      split
      · apply Walks.bind positional
        intro _
        split
        · apply Walks.bind (ih.expression values k.mode d (by omega) _ _
            (inputs _ (.head _)).takeArg_mk)
          intro _
          apply Walks.bind (ih.expression values k.mode d (by omega) _ _
            (inputs _ (.tail _ (.head _))).takeArg_mk)
          intro _
          split
          · exact Walks.pure _
          · intro _ _ _ run; contradiction
        · intro _ _ _ run; contradiction
      · apply Walks.bind positional
        intro _
        split
        · apply Walks.bind (Below.probe (k := k) ih ok values d (by omega)
            (inputs _ (.head _)).takeArg_mk)
          intro _
          split
          · apply Walks.bind (reference ok _)
            intro _; exact Walks.pure _
          · intro _ _ _ run; contradiction
        · intro _ _ _ run; contradiction
      · apply Walks.bind positional
        intro _
        split
        · apply Walks.bind (Below.probe (k := k) ih ok values d (by omega)
            (inputs _ (.head _)).takeArg_mk)
          intro _
          split
          · apply Walks.bind (ih.expression values k.mode d (by omega) _ _
              (inputs _ (.tail _ (.head _))).takeArg_mk)
            intro _
            apply Walks.bind (Walks.expectTy _ _ _)
            intro _
            apply Walks.bind (reference ok _)
            intro _; exact Walks.pure _
          · intro _ _ _ run; contradiction
        · intro _ _ _ run; contradiction
      all_goals first | exact opt | (intro _ _ _ run; contradiction)
    split
    · rename_i p ts mem shape
      have good := fn.ofExpr
      rw [shape] at good
      apply Walks.fromEmpty
      intro start
      have note : ∀ sp res, Lexical.Keeps (RecordingFrame.Prefix pol k start)
          (Check.noteRes sp res) := fun _ _ => (nameRecord ok _ _).extend
      have ref : ∀ key, Lexical.Keeps (RecordingFrame.Prefix pol k start)
          (Check.addRef key) := fun _ => (reference ok _).extend
      have inst : ∀ key, Lexical.Keeps (RecordingFrame.Prefix pol k start)
          (Check.instGenericAt d key ts callee.sp) :=
        fun _ => (Below.genericAt (k := k) ih ok values d (by omega) _ _ _
          good.takeExprKind_genericPath.2).extend
      have mono : ∀ id, Lexical.Keeps (RecordingFrame.Prefix pol k start)
          (Check.ensureMonoAt d id) := fun _ =>
        (Below.ensure (k := k) ih ok values d (by omega) _).extend
      have applyArgs : ∀ ps label, Lexical.Keeps (RecordingFrame.Prefix pol k start)
          (Check.callArgsAt d args ps label pos) := fun _ _ => (params _ _ _).extend
      have fallback : ∀ u, Lexical.Keeps (RecordingFrame.Prefix pol k start)
          (named u) := fun _ => namedPath.extend
      unfold checkArgs
      recording_pattern
    · exact namedPath

/-- Both match forms run the same loop after checking the scrutinee.
The context probe can promote a later arm. Its successful index still
belongs to the source list, so the guard and body are supported inside
the scope opened for that arm's pattern. -/
theorem matchOperands {kind x arms pos w}
    (ih : Below pol k.key n) (ok : Passive pol) (values : ValueRules pol k.key)
    (src : Good k x) (rows : Good k (arms : List (Arm × Option _root_.Surface.Expr)))
    (form : kind = ExprKind.guardedMatch x arms ∨
      ∃ plain, kind = ExprKind.match_ x plain ∧ arms = plain.map (·,none)) :
    Walks pol k (Check.exprBodyAt (n+1) (.mk kind pos) w) := by
  rw [Check.exprBodyAt.eq_def]
  dsimp -zeta only [_root_.Surface.Expr.k,_root_.Surface.Expr.sp]
  extract_lets expr _ _ _ _ _ _ _ _ _ _ pattern _ _ _ _ checkMatch
  have checked : Walks pol k (checkMatch x arms) := by
    unfold checkMatch
    apply Walks.bind (ih.expression values k.mode n (Nat.le_refl _) x none src)
    intro sv
    extract_lets order visit
    have loop : ∀ indices : List Nat, (∀ i ∈ indices, i ∈ order) →
        Walks pol k (visit () indices) := by
      intro indices valid
      unfold visit
      apply Walks.bind
      · apply Walks.loop
        intro i mem acc
        have bound := List.mem_range.mp (valid i mem)
        have row : Good k arms[i]! := by
          rw [getElem!_pos arms i bound]
          exact rows _ (List.getElem_mem bound)
        dsimp only
        split
        rename_i pat body pos guard shape
        rw [shape] at row
        have parts : Good k body ∧ Good k guard := ⟨row.1.takeArm_mk,row.2⟩
        apply Walks.bind
        · apply Walks.scope ok
          apply Walks.bind (Walks.patternAt ok n
            (fun j lt => Below.constructorAt (k := k) ih ok values j (by omega)) _ _ _)
          intro pv
          apply Walks.fromEmpty
          intro start
          have tail : ∀ hint, Lexical.Keeps (RecordingFrame.Prefix pol k start)
              (expr body hint) :=
            fun _ => (ih.expression values k.mode n (Nat.le_refl _) body _ parts.1).extend
          split
          · rename_i g
            have test : Lexical.Keeps (RecordingFrame.Prefix pol k start)
                (discard (expr g (some .bool))) :=
              Lexical.seq (ih.expression values k.mode n (Nat.le_refl _) g
                (some .bool) parts.2.unsome).extend (fun _ => Lexical.ret)
            recording_pattern
          · recording_pattern
        · intro _
          split <;> exact Walks.pure _
      · intro _
        apply Walks.fromEmpty
        intro start
        have cover : ∀ pats p, Lexical.Keeps (RecordingFrame.Prefix pol k start)
            (Check.exhaustive sv.ty pats p) :=
          fun _ _ => (Walks.exhaustive _ _ _).extend
        recording_pattern
    split
    · intro b v t run
      obtain ⟨choice,z,pick,rest⟩ := bindRun run
      let probe := (List.range arms.length).findM? fun (i : Nat) => do
        return !(← Check.needsContext (armBody arms[i]!.1))
      have same : probe = ((List.range arms.length).findM? fun (i : Nat) => do
          let .mk _ body _ := arms[i]!.1
          return !(← Check.needsContext body)) := by
        unfold probe
        congr 1
        funext i
        cases arms[i]!.1
        rfl
      have picked : probe.run b = .ok (choice,z) := same.symm ▸ pick
      obtain ⟨rfl,member⟩ := contextIndexRun (fun i => armBody arms[i]!.1) picked
      cases choice with
      | none => exact loop order (fun _ h => h) rest
      | some i =>
        refine loop (i :: order.filter (· != i)) ?_ rest
        intro j mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact member _ rfl
        · exact (List.mem_filter.mp tail).1
    · exact loop order (fun _ h => h)
  rcases form with rfl | ⟨plain,rfl,rfl⟩
  · apply Walks.read
    intro _ _
    split
    · intro _ _ _ run; contradiction
    · exact checked
  · exact checked

theorem plainMatchOperands {x plain pos w}
    (ih : Below pol k.key n) (ok : Passive pol) (values : ValueRules pol k.key)
    (src : Good k (_root_.Surface.Expr.mk (.match_ x plain) pos)) :
    Walks pol k (Check.exprBodyAt (n+1) (.mk (.match_ x plain) pos) w) := by
  obtain ⟨input,rows⟩ := src.ofExpr.takeExprKind_match_
  refine matchOperands ih ok values input ?_ (.inr ⟨plain,rfl,rfl⟩)
  intro row mem
  obtain ⟨arm,member,rfl⟩ := List.mem_map.mp mem
  exact ⟨rows _ member,fun _ h => by contradiction⟩

theorem guardedMatchOperands {x arms pos w}
    (ih : Below pol k.key n) (ok : Passive pol) (values : ValueRules pol k.key)
    (src : Good k (_root_.Surface.Expr.mk (.guardedMatch x arms) pos)) :
    Walks pol k (Check.exprBodyAt (n+1) (.mk (.guardedMatch x arms) pos) w) := by
  obtain ⟨input,rows⟩ := src.ofExpr.takeExprKind_guardedMatch
  exact matchOperands ih ok values input rows (.inl rfl)

/-- A builtin impl with no items can stamp at depth one. A nonempty
stamp must have fuel for its first declaration. -/
theorem Below.stamp (ih : Below pol k.key n) (ok : Passive pol) (values : ValueRules pol k.key)
    (d : Nat) (le : d ≤ n) {u imp owner sub} (src : RecordingFrame.SignatureSupport (k.home u) imp) :
    Walks pol k (Check.stampImplAt d u imp owner sub) := by
  match d with
  | 0 => rw [Check.stampImplAt.eq_def]; exact Walks.failure _
  | 1 =>
    rw [Check.stampImplAt.eq_def]
    apply Walks.bind (Walks.fromEmpty fun _ => RecordingFrame.Prefix.showTy _)
    intro _
    apply Walks.inDeclaration ok
    apply Walks.withSelfTy ok
    apply Walks.bind
    · apply Walks.loop
      intro _ _ _
      apply Walks.read
      intro _ _
      split
      · intro _ _ _ run; contradiction
      intro _ _ _ run
      obtain ⟨_,_,bad,_⟩ := bindRun run
      rw [Check.declareMonoAt.eq_def] at bad
      contradiction
    intro _; exact Walks.pure _
  | i+2 => exact stampMethods ok src (ih.type ok values i (by omega) (k.home u).mode)

/-- The builtin lookup synthesizes a path, using exactly the type
arguments of the candidate impl. Match and stamp use its home unit
even when the receiver was checked under a different caller. -/
theorem Below.pureMethod (ih : Below pol k.key n) (ok : Passive pol) (values : ValueRules pol k.key)
    (d : Nat) (le : d ≤ n) (t name) : Walks pol k (Check.pureMethodAt d t name) := by
  cases d with
  | zero => rw [Check.pureMethodAt.eq_def]; exact Walks.failure _
  | succ d =>
    have matcher : ∀ i, i ≤ n → ∀ u names p ty sub, Good (k.home u) p →
        Walks pol k (Check.matchPatAt i u names p ty sub) := by
      intro i
      induction i with
      | zero => intros; rw [Check.matchPatAt.eq_def]; exact Walks.failure _
      | succ i prev =>
        intro lt u names p ty sub good
        exact matchMethodType ok good (ih.type ok values i (by omega) (k.home u).mode)
          (prev (by omega) u names)
    rw [Check.pureMethodAt.eq_def]
    dsimp only
    apply Walks.bind (Walks.fromEmpty fun _ => RecordingFrame.Prefix.showTy _)
    intro _
    apply Walks.read
    intro _ _
    split
    · exact Walks.pure _
    apply Walks.read
    intro s live
    apply Walks.bind
    · apply Walks.loop
      rintro ⟨u,imp⟩ mem acc
      have src : RecordingFrame.SignatureSupport (k.home u) imp := live.sources.builtin _ mem
      dsimp only
      split
      case isFalse => exact Walks.pure _
      apply Walks.bind (matcher d (by omega) u _ _ _ _ (AllowedAt.head src.1))
      intro _
      split
      · split
        · exact Walks.pure _
        apply Walks.bind (Below.stamp (k := k) ih ok values d (by omega) src)
        intro _; exact Walks.pure _
      · exact Walks.pure _
    intro _
    split <;> exact Walks.pure _

theorem Below.selfCall (ih : Below pol k.key n) (ok : Passive pol) (values : ValueRules pol k.key)
    (d : Nat) (le : d ≤ n) {args} (src : Good k args) (r m key pos) :
    Walks pol k (Check.selfCallAt d r m key args pos) := by
  cases d with
  | zero => rw [Check.selfCallAt.eq_def]; exact Walks.failure _
  | succ d =>
    rw [Check.selfCallAt.eq_def]
    apply Walks.read
    intro _ _
    split
    case h_2 => exact Walks.pure _
    split
    · exact Walks.pure _
    apply Walks.bind (Below.arguments (k := k) ih values d (by omega) src _ _ _)
    intro _
    apply Walks.bind (reference ok _)
    intro _
    apply Walks.bind (nameRecord ok _ _)
    intro _; exact Walks.pure _

/-- Check the receiver first, then follow named lookup, builtin
dispatch or an impl fallback. Only `reachable` checks its starting
node directly after decomposing the singleton argument list. -/
theorem methodOperands {recv m args pos w}
    (ih : Below pol k.key n) (ok : Passive pol) (values : ValueRules pol k.key)
    (src : Good k (_root_.Surface.Expr.mk (.method recv m args) pos)) :
    Walks pol k (Check.exprBodyAt (n+1) (.mk (.method recv m args) pos) w) := by
  obtain ⟨base,_,inputs⟩ := src.ofExpr.takeExprKind_method
  rw [Check.exprBodyAt.eq_def]
  dsimp only [_root_.Surface.Expr.k,_root_.Surface.Expr.sp]
  cases n with
  | zero => rw [Check.methodExprAt.eq_def]; exact Walks.failure _
  | succ d =>
    rw [Check.methodExprAt.eq_def]
    dsimp -zeta only
    apply Walks.bind (ih.expression values k.mode d (by omega) _ _ base)
    intro r
    apply Walks.fromEmpty
    intro s
    have ref := fun key => (reference (k := k) ok key).extend (s := s)
    have note := fun sp res => (nameRecord (k := k) ok sp res).extend (s := s)
    have mono := fun i => (Below.ensure (k := k) ih ok values d (by omega) i).extend (s := s)
    have lookup := fun ty name =>
      (Below.pureMethod (k := k) ih ok values d (by omega) ty name).extend (s := s)
    have call := fun key =>
      (Below.selfCall (k := k) ih ok values d (by omega) inputs r m key pos).extend (s := s)
    have check := fun ps label =>
      (Below.arguments (k := k) ih values d (by omega) inputs ps label pos).extend (s := s)
    have positional : Lexical.Keeps (RecordingFrame.Prefix pol k s) (Check.positional args) := by
      unfold Check.positional
      recording_pattern
    -- Keep the label projection so the singleton's support is definitionally the input premise.
    let label := args.head?.bind (fun | .mk a _ => a)
    have reachable : ∀ e hint, Good k [Arg.mk label e] →
        Lexical.Keeps (RecordingFrame.Prefix pol k s) (Check.exprAt d e hint) := by
      intro e hint one
      exact (ih.expression values k.mode d (by omega) e hint
        (one _ (.head _)).takeArg_mk).extend
    recording_pattern

theorem Below.inner (ih : Below pol k.key n) (values : ValueRules pol k.key)
    (d : Nat) (le : d ≤ n) {e} (src : Good k e) (w) :
    Walks pol k (Check.exprInnerAt d e w) := by
  cases d with
  | zero => rw [Check.exprInnerAt.eq_def]; exact Walks.failure _
  | succ d => exact Walks.exprInnerAt values src (ih k.mode d (by omega) e w src)

theorem Below.right (ih : Below pol k.key n) (values : ValueRules pol k.key)
    (d : Nat) (le : d ≤ n) {rhs} (src : Good k rhs) (l) :
    Walks pol k (Check.pairRhsAt d l rhs) := by
  cases d with
  | zero => rw [Check.pairRhsAt.eq_def]; exact Walks.failure _
  | succ d =>
    rw [Check.pairRhsAt.eq_def]
    apply Walks.bind (ih.inner values d (by omega) src _)
    intro _
    apply Walks.fromEmpty
    intro start
    unfold Check.pairCheckedV
    recording_pattern

/-- A literal on the left can be checked after its sibling. Only
the ordinary left-first path takes the separate inner right check. -/
theorem Below.pair (ih : Below pol k.key n) (values : ValueRules pol k.key)
    (d : Nat) (le : d ≤ n) {lhs rhs} (left : Good k lhs) (right : Good k rhs) :
    Walks pol k (Check.pairAt d lhs rhs) := by
  cases d with
  | zero => rw [Check.pairAt.eq_def]; exact Walks.failure _
  | succ d =>
    apply Walks.fromEmpty
    intro s
    have first := fun w => (ih.expression values k.mode d (by omega) lhs w left).extend (s := s)
    have second := fun w => (ih.expression values k.mode d (by omega) rhs w right).extend (s := s)
    have later := fun v => (ih.right values d (by omega) right v).extend (s := s)
    have probe : ∀ e, Lexical.Keeps (RecordingFrame.Prefix pol k s) (Check.needsContext e) :=
      fun _ => Walks.needsContext.extend
    rw [Check.pairAt.eq_def]
    dsimp -zeta only
    unfold Check.pairCheckedV
    recording_pattern

theorem binaryResult (d op l r sp) : Walks pol k (Check.binaryValuesAt d op l r sp) := by
  apply Walks.fromEmpty
  intro s
  cases d <;> rw [Check.binaryValuesAt.eq_def] <;> recording_pattern

theorem Below.defaultBinary (ih : Below pol k.key n) (values : ValueRules pol k.key)
    (d : Nat) (le : d ≤ n) {lhs rhs} (left : Good k lhs) (right : Good k rhs) (op w sp) :
    Walks pol k (Check.defaultBinaryAt d op lhs rhs w sp) := by
  cases d with
  | zero => rw [Check.defaultBinaryAt.eq_def]; exact Walks.failure _
  | succ d =>
    apply Walks.fromEmpty
    intro s
    have first := fun hint => (ih.expression values k.mode d (by omega) lhs hint left).extend (s := s)
    have second := fun hint => (ih.expression values k.mode d (by omega) rhs hint right).extend (s := s)
    have pair := (ih.pair values d (by omega) left right).extend (s := s)
    have result := fun l r => (binaryResult (pol := pol) (k := k) d op l r sp).extend (s := s)
    rw [Check.defaultBinaryAt.eq_def]
    dsimp -zeta only
    recording_pattern

/-- The typed fold can use a collection hint throughout, or start
with a pair and check later operands against the accumulator. -/
theorem Below.typedChain (ih : Below pol k.key n) (values : ValueRules pol k.key)
    (d : Nat) (le : d ≤ n) {lhs rhs} (left : Good k lhs) (right : Good k rhs) (op w sp) :
    Walks pol k (Check.typedChainAt d op lhs rhs w sp) := by
  cases d with
  | zero => rw [Check.typedChainAt.eq_def]; exact Walks.failure _
  | succ d =>
    have chain := Good.chain (op := op) (s := sp) left right
    rw [Check.typedChainAt.eq_def]
    dsimp -zeta only
    extract_lets expr result pair rhsPair keeps fold
    have rest : ∀ p, Walks pol k (fold p) := by
      intro p
      unfold fold
      apply Walks.bind (binaryResult _ _ _ _ _)
      intro _
      apply Walks.bind
      · apply Walks.loop
        intro x mem acc
        have input : Good k x.1 := (Good.tail chain.2 x mem).1
        apply Walks.fromEmpty
        intro s
        have combine := fun a b =>
          (binaryResult (pol := pol) (k := k) d op a b x.2).extend (s := s)
        have visit := fun hint =>
          (ih.expression values k.mode d (by omega) x.1 hint input).extend (s := s)
        have paired := (ih.right values d (by omega) input acc).extend (s := s)
        unfold result expr rhsPair
        recording_pattern
      intro _; exact Walks.pure _
    have head := Good.headBang chain.2 ⟨Good.hole,trivial⟩
    split
    · apply Walks.bind (ih.expression values k.mode d (by omega) _ _ chain.1)
      intro _
      apply Walks.bind (ih.expression values k.mode d (by omega) _ _ head.1)
      intro _
      apply Walks.bind (Walks.pure _)
      exact rest
    · exact (ih.pair values d (by omega) chain.1 head.1).bind rest

theorem binaryOperands {op l r pos w}
    (ih : Below pol k.key n) (values : ValueRules pol k.key)
    (src : Good k (_root_.Surface.Expr.mk (.binary op l r) pos)) :
    Walks pol k (Check.exprBodyAt (n+1) (.mk (.binary op l r) pos) w) := by
  obtain ⟨left,right⟩ := src.ofExpr.takeExprKind_binary
  rw [Check.exprBodyAt.eq_def]
  dsimp only [_root_.Surface.Expr.k,_root_.Surface.Expr.sp]
  cases n with
  | zero => rw [Check.binaryAt.eq_def]; exact Walks.failure _
  | succ d =>
    rw [Check.binaryAt.eq_def]
    dsimp -zeta only
    extract_lets expr innerExpr fallback chainOp result same done member
    have chain := Good.chain (op := op) (s := pos) left right
    have visit := ih.expression values k.mode d (by omega)
    have basic := ih.defaultBinary values d (by omega) left right op w pos
    have typed := ih.typedChain values d (by omega) left right op w pos
    split
    -- Conjunction and disjunction visit every flattened operand.
    case h_1 | h_2 =>
      apply Walks.bind (visit _ _ chain.1)
      intro _
      apply Walks.bind
      · apply Walks.loop
        intro x mem _
        apply Walks.bind (visit _ _ (chain.2 _ mem).1)
        intro _; exact Walks.pure _
      intro _; exact Walks.pure _
    -- Arithmetic chains choose their operand type after the first check.
    case h_3 | h_4 | h_5 | h_6 =>
      split
      case isFalse => exact basic
      apply Walks.bind (visit _ _ chain.1)
      intro _
      extract_lets fold
      have next : ∀ operand, Walks pol k (fold operand) := by
        intro operand
        unfold fold
        apply Walks.bind
        · apply Walks.loop
          intro x mem _
          apply Walks.bind (visit _ _ (chain.2 _ mem).1)
          intro _
          apply Walks.bind (binaryResult _ _ _ _ _)
          intro _; exact Walks.pure _
        intro _; exact Walks.pure _
      split
      · exact (Walks.pure _).bind next
      · apply Walks.bind (Walks.expectTy _ _ _)
        intro _; exact (Walks.pure _).bind next
    -- Subtraction, union, intersection and concatenation.
    case h_7 | h_8 | h_9 | h_10 => split <;> first | exact typed | exact basic
    case h_11 => -- implication
      apply Walks.bind (visit _ _ left)
      intro _
      apply Walks.bind (visit _ _ right)
      intro _; exact Walks.pure _
    case h_12 => -- membership, including the literal-set probe
      apply Walks.fromEmpty
      intro s
      have first := fun w => (visit l w left).extend (s := s)
      have second := fun w => (visit r w right).extend (s := s)
      have inner := fun w => (ih.inner values d (by omega) left w).extend (s := s)
      have probe := (Walks.needsContext (policy := pol) (k := k) (e := r)).extend (s := s)
      have meet : ∀ v, Lexical.Keeps (RecordingFrame.Prefix pol k s)
          (Check.expectedV l v (some (Check.probeTy .int))) :=
        fun _ => Walks.expectedInt.extend
      unfold member done expr innerExpr
      recording_pattern
    exact basic

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.Ordinary
