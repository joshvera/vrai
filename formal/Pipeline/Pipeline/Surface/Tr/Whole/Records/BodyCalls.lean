import Pipeline.Surface.Tr.Whole.Records.BodyInvoke

/-! F0019, #440. Field, call and method dispatch. Resolve at the name
span and distinguish implicit fields and intrinsics from callable uses. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (ScanCx Problem typed resolved)
open BodyLimits.Failure (visit charge valueSite inlineCall inherited resolutionClash)

namespace Requirements
variable {M : Type → Type} [Monad M] {c : ScanCx} {d n : Nat} {s : Span}
  {key : String} {recv : Option Expr} {args : List Arg}


private def resolve (op : Ops c M) (s : Span) : M (Option Check.Res) := do
  if resolutionClash c s then op.limit s .siteConflict "conflicting name resolutions"
  return resolved c s

private def lookup (op : Ops c M) (s : Span) (implicit : Bool) : M (Option Check.Res) := do
  let r ← resolve op s
  if r.isSome then
    if implicit then op.limit s .siteConflict "intrinsic or field inherited a resolution"
  return r

private def fieldAt (c : ScanCx) (x : Expr) (f : Ident) : Bool :=
  match typed c x.sp with
  | some (.def_ i) => match c.st.types[i]? with
    | some { kind := .struct fs, .. } => fs.any (·.name == f.text)
    | _ => false
  | _ => false

def field (op : Ops c M) (n : Nat) (x : Expr) (f : Ident) : M Unit := do
  if let some (.fn key) := ← lookup op f.span (fieldAt c x f) then
    op.ask (.job c n (.value x)) rfl
    invoke op n f.span key (some x) []
  else op.ask (.expected c n x) rfl

private def named (op : Ops c M) (n : Nat) (s : Span) (callee : Expr)
    (args : List Arg) (p : _root_.Surface.Path) : M Unit := do
  match ← lookup op p.span (inherited c (.mk (.call callee args) s)) with
  | some (.fn k) => invoke op (n-1) p.span k none args
  | some (.ctor t i) =>
    let some k := (BodyLimits.ctors c t)[i]? | op.absent s "constructor"
    for (.mk _ a,f) in args.zip k.fields do op.ask (.argument c (n-2) f.ty a) rfl
  | _ =>
    match Check.pathText p, args with
    | "Option::Some", _ => op.limit p.span .inferredQualifiedSome "Option::Some"
    | "Some", [.mk _ a] => op.ask (.expected c (n-1) a) rfl
    | "enabled", [.mk _ a] => op.ask (.job c (n-1) (.action a)) rfl
    | "steps_to", [.mk _ a,.mk _ target] =>
      op.ask (.job c n (.action a)) rfl
      op.ask (.job c (n-1) (.value target)) rfl
    | "maps", [.mk _ a,.mk _ r] =>
      op.ask (.job c (n-1) (.value a)) rfl
      op.ask (.job c (n-1) (.value r)) rfl
    | _, _ => op.limit p.span .unclassifiedIntrinsic (Check.pathText p)

def call (op : Ops c M) (n : Nat) (s : Span) (callee : Expr) (args : List Arg) : M Unit := do
  let p ← match callee.k with
    | .path p | .genericPath p _ (some _) => pure p
    | _ => op.absent s "callee path"
  named op n s callee args p

private def receiver (op : Ops c M) (n : Nat) (recv : Expr) (m : Ident)
    (args : List Arg) (builtin : Bool) (r : Option Check.Res) : M Unit := do
  op.ask (.job c (n-1) (.value recv)) rfl
  if let some (.fn key) := r then
    invoke op (n-1) m.span key (some recv) args
  else
    unless builtin do op.limit m.span .unclassifiedIntrinsic m.text
    for .mk _ x in args do op.ask (.expected c (n-1) x) rfl

def method (op : Ops c M) (n : Nat) (s : Span) (recv : Expr) (m : Ident)
    (args : List Arg) : M Unit := do
  let builtin := inherited c (.mk (.method recv m args) s)
  let r ← lookup op m.span builtin
  if let .range lo hi _ := recv.k then
    if m.text == "len" then
      op.ask (.expected c (n-1) lo) rfl
      op.ask (.expected c (n-1) hi) rfl
      return
  receiver op n recv m args builtin r

def calls (op : Ops c M) (n : Nat) (s : Span) : ExprKind → M Unit
  | .field x f => field op n x f
  | .call f args => call op n s f args
  | .method recv m args => method op n s recv m args
  | _ => pure ()

variable {x : Expr} {f : Ident} {p : _root_.Surface.Path}

private theorem lookupAccounts {b : Bool} :
    Accounts d c (lookup (source c) s b) (lookup (actual d c) s b) := by
  unfold lookup resolve
  apply Accounts.bind (branch stopped (Accounts.pure _))
  intro _
  exact branch (branch stopped (Accounts.pure _)) (Accounts.pure _)

private theorem fieldAccounts :
    Accounts d c (field (source c) n x f) (field (actual d c) n x f) := by
  unfold field
  apply Accounts.bind lookupAccounts
  intro _
  split
  · exact Accounts.bind Accounts.ask (fun _ => invokeAccounts)
  exact Accounts.ask

theorem fieldClash (clash : resolutionClash c f.span = true) :
    (field (source c) n x f).issue f.span (.limit .siteConflict) := by
  unfold field lookup resolve
  simp only [clash,↓reduceIte]
  exact .inl (.inl (.inl ⟨rfl,rfl⟩))

private theorem declaredFn {fn : FnItem} {u ps r}
    (decl : BodyHistory.Declaration c.st key fn u ⟨ps,false,r⟩) :
    c.st.callables.get? key = some (.fn ps r) := by
  have found := decl.callable
  cases h : c.st.callables.get? key with
  | none => rw [h] at found; contradiction
  | some a =>
    rw [h] at found
    cases a <;> simp [BodyHistory.signature] at found
    obtain ⟨rfl,rfl⟩ := found
    rfl

/-- The field-name occurrence owns the diagnostic. A resolved getter
with an extra formal cannot delegate the failure to its body. -/
theorem fieldArity {fn : FnItem} {ps r owner row fs}
    (decl : BodyHistory.Declaration c.st key fn c.unit ⟨ps,false,r⟩)
    (receiver : fn.selfParam.isSome = true) (extra : fn.params ≠ [])
    (inactive : ((c.recs.lookup key).isSome || c.active.contains key) = false)
    (hit : resolved c f.span = some (.fn key)) (clear : resolutionClash c f.span = false)
    (base : typed c x.sp = some (.def_ owner)) (record : c.st.types[owner]? = some row)
    (kind : row.kind = .struct fs) (absent : fs.any (·.name == f.text) = false) :
    (field (source c) (n+1) x f).issue f.span (.limit .callArity) := by
  have projected : fieldAt c x f = false := by
    obtain ⟨name,k⟩ := row
    change k = .struct fs at kind
    subst k
    simp only [fieldAt,base,record,absent]
  unfold field
  refine .inr ⟨some (.fn key),?_,.inr ⟨(),trivial,?_⟩⟩
  · simp [lookup,resolve,clear,hit,projected,Bind.bind,next,Pure.pure,done]
  apply localCallArity (args := []) (recv := some x) decl.item (declaredFn decl) receiver.symm inactive
  have arity : ps.length = fn.params.length + fn.selfParam.toList.length := decl.arity
  rw [List.length_drop,arity,Nat.add_sub_cancel]
  exact fun bad => extra (List.length_eq_zero_iff.mp bad.symm)

private theorem namedAccounts :
    Accounts d c (named (source c) n s x args p) (named (actual d c) n s x args p) := by
  unfold named
  apply Accounts.bind lookupAccounts
  intro _
  split
  · exact invokeAccounts
  · split
    · apply Accounts.bind
      case right => exact fun _ => Accounts.pure _
      apply Accounts.loop
      rintro ⟨⟨_,_⟩,_⟩ _
      exact Accounts.bind Accounts.ask (fun _ => Accounts.pure _)
    exact Accounts.absent
  split <;> first | exact Accounts.limit | exact Accounts.ask |
    exact Accounts.bind Accounts.ask (fun _ => Accounts.ask)

private theorem callAccounts :
    Accounts d c (call (source c) n s x args) (call (actual d c) n s x args) := by
  unfold call
  split
  case h_3 => exact noRecord
  all_goals exact Accounts.bind (Accounts.pure _) (fun _ => namedAccounts)

private theorem receiverAccounts {b : Bool} {r : Option Check.Res} :
    Accounts d c (receiver (source c) n x f args b r) (receiver (actual d c) n x f args b r) := by
  unfold receiver
  apply Accounts.bind Accounts.ask
  intro _
  split
  · exact invokeAccounts
  apply branch
  case' no => exact stopped
  apply Accounts.bind
  case right => exact fun _ => Accounts.pure _
  apply Accounts.loop
  rintro ⟨_,_⟩ _
  exact Accounts.bind Accounts.ask (fun _ => Accounts.pure _)

private theorem methodAccounts :
    Accounts d c (method (source c) n s x f args) (method (actual d c) n s x f args) := by
  unfold method
  apply Accounts.bind lookupAccounts
  intro _
  split
  case' h_1 =>
    apply branch
    · exact Accounts.bind Accounts.ask (fun _ => Accounts.bind Accounts.ask (fun _ => Accounts.pure _))
  all_goals exact receiverAccounts

theorem callsAccounts {k : ExprKind} :
    Accounts d c (calls (source c) n s k) (calls (actual d c) n s k) := by
  cases k <;> first | exact Accounts.pure _ | exact fieldAccounts | exact callAccounts | exact methodAccounts

inductive CallForm : ExprKind → Prop where
  | field : CallForm (.field a name)
  | call : CallForm (.call a xs)
  | method : CallForm (.method a name xs)

theorem callsRun {k : ExprKind} (form : CallForm k) :
    visit (d+1) c n (.value (.mk k s)) = (do
      BodyLimits.site c s
      BodyLimits.budget c s (n-charge c s) "expression"
      calls (actual d c) (valueBudget c n s) s k) := by
  cases form with
  | call =>
    rename_i a _
    cases a with | mk k _ => cases k <;> rfl
  | _ => rfl

/-- A derived read supplies a receiver and no explicit arguments. The
scanner checks the use, and the recording schedule relates that signature
to the source declaration. No arity condition is needed on Reached. -/
theorem getterParams {fn : FnItem} {u ps r}
    (decl : BodyHistory.Declaration c.st key fn u ⟨ps,false,r⟩)
    (hit : resolved c f.span = some (.fn key))
    (ok : visit (d+1) c n (.value (.mk (.field x f) s)) = .ok ()) :
    fn.selfParam.isSome = true ∧ fn.params = [] := by
  rw [callsRun .field] at ok
  obtain ⟨_,_,rest⟩ := BodyLimits.splitRun ok
  obtain ⟨_,_,scan⟩ := BodyLimits.splitRun rest
  cases conflict : resolutionClash c f.span <;> cases stored : fieldAt c x f <;>
    simp only [calls,field,lookup,resolve,conflict,hit,stored,Option.isSome_some,
      Bool.false_eq_true,↓reduceIte,pure_bind] at scan
  all_goals try contradiction
  obtain ⟨_,_,call⟩ := BodyLimits.splitRun scan
  rw [← invokeRun] at call
  obtain ⟨receiver,count⟩ := invokeArity decl.item (declaredFn decl) call
  have arity : ps.length = fn.params.length + fn.selfParam.toList.length := decl.arity
  refine ⟨receiver.symm,List.length_eq_zero_iff.mp ?_⟩
  rw [List.length_drop,arity,Nat.add_sub_cancel] at count
  exact count.symm

private theorem lookupTargets {b : Bool} :
    Targets c (lookup (source c) s b) := by
  unfold lookup resolve
  apply Targets.bind (Targets.branch Targets.stopped Targets.pure)
  intro _
  exact Targets.branch (Targets.branch Targets.stopped Targets.pure) Targets.pure

private theorem lookupSource {b : Bool} {child : Child} {r : Option Check.Res} :
    ¬ (lookup (source c) s b).needs child ∧
    ((lookup (source c) s b).yields r → resolved c s = r) := by
  unfold lookup resolve
  simp only [source,Bind.bind,next,Pure.pure,done,fault]
  split <;> simp
  cases b <;> split <;> simp [eq_comm]

/-- A field has no explicit arguments. Only an invocation of its
recorded derived function can leave the receiver's context. -/
inductive FieldChild (c : ScanCx) (x : Expr) (f : Ident) : Child → Prop where
  | direct : FieldChild c x f (.expected c fuel x)
  | receiver : FieldChild c x f (.job c fuel (.value x))
  | body {a : ScanCx} (read : resolved c f.span = some (.fn a.key))
      (target : CallTarget c.st (.job a fuel (.block mode block))) :
      FieldChild c x f (.job a fuel (.block mode block))

theorem fieldChildren : Routes (FieldChild c x f) (field (source c) n x f) := by
  intro child need
  unfold field at need
  rcases need with bad | ⟨r,hit,more⟩
  · exact False.elim ((lookupSource (r := none)).1 bad)
  have same := (lookupSource (child := child)).2 hit
  dsimp only at more
  split at more
  · rcases more with rfl | ⟨_,_,inv⟩
    · exact .receiver
    cases invokeChildren inv with
    | receiver hit => cases hit; exact .receiver
    | argument hit | retry hit => contradiction
    | body owner target => exact .body (by rw [owner]; exact same) target
  cases more
  exact .direct

private theorem fieldTargets : Targets c (field (source c) n x f) := by
  intro child need
  cases fieldChildren need with
  | direct | receiver => trivial
  | body _ target => exact target

private theorem namedTargets : Targets c (named (source c) n s x args p) := by
  unfold named
  apply Targets.bind lookupTargets
  intro _
  split
  · exact invokeTargets
  · split
    · apply Targets.bind
      case right => exact fun _ => Targets.pure
      apply Targets.loop
      rintro ⟨⟨_,_⟩,_⟩ _
      refine Targets.bind (Targets.ask ?_) (fun _ => Targets.pure)
      trivial
    exact Targets.fault
  split <;> first | exact Targets.fault | exact Targets.ask trivial |
    (refine Targets.bind (Targets.ask ?_) (fun _ => Targets.ask trivial); trivial)

private theorem callTargets : Targets c (call (source c) n s x args) := by
  unfold call
  split
  case h_3 => exact Targets.stopped
  all_goals exact Targets.bind Targets.pure (fun _ => namedTargets)

/-- Ordinary calls check the parameter destination. Intrinsics and
recursive retries can ask for the actual at its recorded expectation. -/
inductive Actual (c : ScanCx) (args : List Arg) : Child → Prop where
  | expected {x : Expr} (hit : Arg.mk name x ∈ args) : Actual c args (.expected c fuel x)
  | argument {x : Expr} (hit : Arg.mk name x ∈ args) : Actual c args (.argument c fuel ty x)

inductive NamedChild (c : ScanCx) (p : _root_.Surface.Path) (args : List Arg) : Child → Prop where
  | actual (hit : Actual c args child) : NamedChild c p args child
  | value {x : Expr} (hit : Arg.mk name x ∈ args) : NamedChild c p args (.job c fuel (.value x))
  | body {a : ScanCx} (read : resolved c p.span = some (.fn a.key))
      (target : CallTarget c.st (.job a fuel (.block mode block))) :
      NamedChild c p args (.job a fuel (.block mode block))

private theorem payloadChildren {fs : List Check.Field} :
    Routes (NamedChild c p args) (do
      for (.mk _ a,f) in args.zip fs do (source c).ask (.argument c (n-2) f.ty a) rfl) := by
  refine Routes.bind ?_ (fun _ => Routes.pure)
  apply Routes.loop
  rintro ⟨⟨_,_⟩,_⟩ hit _
  exact Routes.bind (Routes.ask (.actual (.argument (List.of_mem_zip hit).1))) (fun _ => Routes.pure)

/-- Without a checker premise the first argument of an action probe
may also be visited as an action. Retain the exact conditions so
ordinary and specialized calls can still exclude that branch. -/
private def ActionInput (c : ScanCx) (p : _root_.Surface.Path) (args : List Arg) (child : Child) :=
  resolutionClash c p.span = false ∧
  (∀ key, resolved c p.span ≠ some (.fn key)) ∧
  (∀ t i, resolved c p.span ≠ some (.ctor t i)) ∧
  (Check.pathText p = "enabled" ∨ Check.pathText p = "steps_to") ∧
  ∃ name e fuel, Arg.mk name e ∈ args ∧ child = .job c fuel (.action e)

private theorem namedRoutes :
    Routes (fun child => NamedChild c p args child ∨ ActionInput c p args child)
      (named (source c) n s x args p) := by
  intro child need
  unfold named at need
  rcases need with bad | ⟨r,hit,more⟩
  · exact False.elim ((lookupSource (r := none)).1 bad)
  have read := (lookupSource (child := child)).2 hit
  dsimp only at more
  split at more
  · left
    cases invokeChildren more with
    | receiver hit => contradiction
    | retry hit => exact .actual (.expected hit)
    | argument hit => exact .actual (.argument hit)
    | body owner target => exact .body (by rw [owner]; exact read) target
  · split at more
    · exact .inl (payloadChildren more)
    contradiction
  have clean : resolutionClash c p.span = false := by
    apply Bool.eq_false_iff.mpr
    intro clash
    unfold lookup resolve at hit
    simp only [clash,↓reduceIte,source,Bind.bind,next,Pure.pure,done,fault] at hit
    simp at hit
  rename_i notFn notCtor
  rw [← read] at notFn notCtor
  split at more <;> try contradiction
  · cases more
    exact .inl (.actual (.expected List.mem_cons_self))
  · cases more
    exact .inr ⟨clean,notFn,notCtor,.inl (by assumption),_,_,_,List.mem_cons_self,rfl⟩
  · rcases more with rfl | ⟨_,_,rfl⟩
    · exact .inr ⟨clean,notFn,notCtor,.inr (by assumption),_,_,_,List.mem_cons_self,rfl⟩
    exact .inl (.value (List.mem_cons_of_mem _ List.mem_cons_self))
  · rcases more with rfl | ⟨_,_,rfl⟩
    · exact .inl (.value List.mem_cons_self)
    exact .inl (.value (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem namedChildren
    (safe : resolutionClash c p.span = false →
      (Check.pathText p ≠ "enabled" ∧ Check.pathText p ≠ "steps_to") ∨
      (∃ key, resolved c p.span = some (.fn key)) ∨
      (∃ t i, resolved c p.span = some (.ctor t i))) :
    Routes (NamedChild c p args) (named (source c) n s x args p) := by
  intro child need
  rcases namedRoutes need with route | ⟨clean,notFn,notCtor,probe,_⟩
  · exact route
  rcases safe clean with ⟨enabled,steps⟩ | ⟨_,fn⟩ | ⟨_,_,ctor⟩
  · exact (probe.elim enabled steps).elim
  · exact (notFn _ fn).elim
  exact (notCtor _ _ ctor).elim

theorem callInputs :
    Routes (fun child => (∃ p, NamedChild c p args child) ∨
      ∃ name e fuel, Arg.mk name e ∈ args ∧ child = .job c fuel (.action e))
      (call (source c) n s x args) := by
  intro child need
  unfold call at need
  split at need
  case h_3 => exact False.elim (Routes.stopped (allowed := fun _ => False) need)
  all_goals
    rcases need with bad | ⟨_,same,need⟩
    · contradiction
    cases same
    rcases namedRoutes need with route | ⟨_,_,_,_,action⟩
    · exact .inl ⟨_,route⟩
    exact .inr action

theorem callChildren {sp} (enabled : Check.pathText p ≠ "enabled")
    (steps : Check.pathText p ≠ "steps_to") :
    Routes (NamedChild c p args) (call (source c) n s (.mk (.path p) sp) args) := by
  intro child need
  unfold call at need
  dsimp only [_root_.Surface.Expr.k] at need
  rcases need with bad | ⟨_,same,need⟩
  · contradiction
  cases same
  exact namedChildren (fun _ => .inl ⟨enabled,steps⟩) need

theorem genericChildren {sp ts mem}
    (safe : resolutionClash c p.span = false →
      (∃ key, resolved c p.span = some (.fn key)) ∨
      (∃ t i, resolved c p.span = some (.ctor t i))) :
    Routes (NamedChild c p args) (call (source c) n s (.mk (.genericPath p ts (some mem)) sp) args) := by
  intro child need
  unfold call at need
  dsimp only [_root_.Surface.Expr.k] at need
  rcases need with bad | ⟨_,same,need⟩
  · contradiction
  cases same
  exact namedChildren (fun clean => .inr (safe clean)) need

/-- Range length asks for the two endpoints instead of the receiver.
For other methods the receiver and all actuals remain in the caller. -/
inductive MethodChild (c : ScanCx) (x : Expr) (f : Ident) (args : List Arg) : Child → Prop where
  | lower (range : x.k = .range lo hi closed) (len : f.text = "len") :
      MethodChild c x f args (.expected c fuel lo)
  | upper (range : x.k = .range lo hi closed) (len : f.text = "len") :
      MethodChild c x f args (.expected c fuel hi)
  | receiver : MethodChild c x f args (.job c fuel (.value x))
  | actual (hit : Actual c args child) : MethodChild c x f args child
  | body {a : ScanCx} (read : resolved c f.span = some (.fn a.key))
      (target : CallTarget c.st (.job a fuel (.block mode block))) :
      MethodChild c x f args (.job a fuel (.block mode block))

private theorem receiverChildren {b : Bool} {r : Option Check.Res}
    (read : resolved c f.span = r) :
    Routes (MethodChild c x f args) (receiver (source c) n x f args b r) := by
  unfold receiver
  refine Routes.bind (Routes.ask .receiver) ?_
  intro _
  split
  · intro child need
    cases invokeChildren need with
    | receiver hit => cases hit; exact .receiver
    | retry hit => exact .actual (.expected hit)
    | argument hit => exact .actual (.argument hit)
    | body owner target => exact .body (by rw [owner]; exact read) target
  refine Routes.branch ?_ Routes.stopped
  refine Routes.bind ?_ (fun _ => Routes.pure)
  apply Routes.loop
  rintro ⟨_,_⟩ hit _
  exact Routes.bind (Routes.ask (.actual (.expected hit))) (fun _ => Routes.pure)

theorem methodChildren : Routes (MethodChild c x f args) (method (source c) n s x f args) := by
  intro child need
  unfold method at need
  rcases need with bad | ⟨r,hit,more⟩
  · exact False.elim ((lookupSource (r := none)).1 bad)
  have read := (lookupSource (child := child)).2 hit
  dsimp only at more
  split at more
  case' h_1 =>
    rename_i lo hi closed range
    split at more
    · rename_i len
      have name := eq_of_beq len
      rcases more with rfl | ⟨_,_,rfl | ⟨_,_,bad⟩⟩
      · exact .lower range name
      · exact .upper range name
      · contradiction
  all_goals exact receiverChildren read more

private theorem implicitLookup {b : Bool} (implicit : b = true) :
    (∀ pos, ¬ (lookup (source c) s b).issue pos .missingRecord) ∧
    (∀ r, (lookup (source c) s b).yields r → r = none) := by
  subst b
  unfold lookup resolve
  simp only [source,Bind.bind,next,Pure.pure,done,fault]
  split <;> simp
  cases resolved c s <;> simp

theorem enabled {sp id} (name : Check.pathText p = "enabled") :
    let op := call (source c) n s (.mk (.path p) sp) [.mk id x]
    (∀ pos, ¬ op.issue pos .missingRecord) ∧
    (∀ child, op.needs child → child = .job c (n-1) (.action x)) := by
  dsimp only [call,Expr.k,named]
  have known := implicitLookup (c := c) (s := p.span) (b := inherited c
    (.mk (.call (.mk (.path p) sp) [.mk id x]) s)) (by simp [inherited,Expr.k,name])
  constructor
  · rintro pos (bad | ⟨_,rfl,bad | ⟨r,hit,bad⟩⟩)
    · contradiction
    · exact known.1 _ bad
    cases known.2 r hit
    simp [name,source,require] at bad
  rintro child (bad | ⟨_,rfl,bad | ⟨r,hit,need⟩⟩)
  · contradiction
  · exact False.elim ((lookupSource (r := none)).1 bad)
  cases known.2 r hit
  simpa [name,source,require] using need

theorem stepsTo {sp id y other} (name : Check.pathText p = "steps_to") :
    let op := call (source c) n s (.mk (.path p) sp) [.mk id x,.mk other y]
    (∀ pos, ¬ op.issue pos .missingRecord) ∧
    (∀ child, op.needs child → child = .job c n (.action x) ∨ child = .job c (n-1) (.value y)) := by
  dsimp only [call,Expr.k,named]
  have known := implicitLookup (c := c) (s := p.span) (b := inherited c
    (.mk (.call (.mk (.path p) sp) [.mk id x,.mk other y]) s)) (by simp [inherited,Expr.k,name])
  constructor
  · rintro pos (bad | ⟨_,rfl,bad | ⟨r,hit,bad⟩⟩)
    · contradiction
    · exact known.1 _ bad
    cases known.2 r hit
    simp [name,source,require,Bind.bind,next] at bad
  rintro child (bad | ⟨_,rfl,bad | ⟨r,hit,need⟩⟩)
  · contradiction
  · exact False.elim ((lookupSource (r := none)).1 bad)
  cases known.2 r hit
  simpa [name,source,require,Bind.bind,next] using need

theorem rangeLength {lo hi closed} (len : f.text = "len")
    (range : x.k = .range lo hi closed) :
    (∀ pos, ¬ (method (source c) n s x f args).issue pos .missingRecord) ∧
    (∀ child, (method (source c) n s x f args).needs child →
      child = .expected c (n-1) lo ∨ child = .expected c (n-1) hi) := by
  unfold method
  simp only [range,len,beq_self_eq_true,↓reduceIte]
  constructor
  · rintro pos (bad | ⟨_,_,bad⟩)
    · unfold lookup resolve at bad
      simp only [source,Bind.bind,next,Pure.pure,done,fault] at bad
      repeat' first | contradiction | simp at bad | split at bad
    simp [source,Bind.bind,next,Pure.pure,done,require] at bad
  rintro child (bad | ⟨_,_,hit⟩)
  · exact False.elim ((lookupSource (r := none)).1 bad)
  rcases hit with same | ⟨_,_,same | ⟨_,_,bad⟩⟩
  · exact .inl same
  · exact .inr same
  · contradiction

private theorem methodTargets : Targets c (method (source c) n s x f args) := by
  intro child need
  cases methodChildren need with
  | lower | upper | receiver => trivial
  | actual hit => cases hit <;> trivial
  | body _ target => exact target

theorem callsTargets {k : ExprKind} : Targets c (calls (source c) n s k) := by
  cases k <;> first | exact Targets.pure | exact fieldTargets | exact callTargets | exact methodTargets

/-- Name lookup is total on a missing resolution. A local gap
requires a selected function or a selected constructor. -/
inductive CallGap (c : ScanCx) (site : Span) : Span → Prop where
  | invoke (read : resolved c site = some (.fn name)) (why : InvokeGap c name) :
      CallGap c site site
  | ctor (read : resolved c site = some (.ctor t i))
      (missing : (BodyLimits.ctors c t)[i]? = none) : CallGap c site loc

private theorem lookupGap {b} {allowed : Span → Prop} :
    Gaps allowed (lookup (source c) s b) := by
  unfold lookup resolve
  simp only [source,Bind.bind,next,Pure.pure,done,fault,Gaps]
  split <;> simp
  cases b <;> split <;> simp

/-- A field or method never consults a constructor row. Only a
function resolution at the receiver's member name can fail locally. -/
def ReceiverGap (c : ScanCx) (site loc : Span) : Prop :=
  loc = site ∧ ∃ key, resolved c site = some (.fn key) ∧ InvokeGap c key

theorem ReceiverGap.call {loc} (gap : ReceiverGap c s loc) : CallGap c s loc := by
  obtain ⟨rfl,_,read,why⟩ := gap
  exact .invoke read why

private theorem invokedAt {loc} (read : resolved c s = some (.fn key))
    (bad : (invoke (source c) n s key recv args).issue loc .missingRecord) :
    ReceiverGap c s loc := by
  obtain ⟨rfl,why⟩ := invokeGap bad
  exact ⟨rfl,_,read,why⟩

theorem fieldInvocation : Gaps (ReceiverGap c f.span) (field (source c) n x f) := by
  unfold field
  rintro loc (bad | ⟨r,hit,more⟩)
  · exact lookupGap bad
  have read := (lookupSource (child := .job c n (.value x))).2 hit
  dsimp only at more
  split at more
  · rcases more with bad | ⟨_,_,inv⟩
    · contradiction
    exact invokedAt read inv
  contradiction

private theorem receiverGap {b r} (read : resolved c f.span = r) :
    Gaps (ReceiverGap c f.span) (receiver (source c) n x f args b r) := by
  unfold receiver
  refine Gaps.bind Gaps.ask ?_
  intro _
  split
  · exact fun _ => invokedAt read
  refine Gaps.branch ?_ Gaps.stopped
  apply Gaps.bind
  · apply Gaps.loop
    rintro ⟨_,_⟩ _ _
    exact Gaps.bind Gaps.ask (fun _ => Gaps.pure)
  exact fun _ => Gaps.pure

theorem methodInvocation : Gaps (ReceiverGap c f.span) (method (source c) n s x f args) := by
  unfold method
  rintro loc (bad | ⟨r,hit,more⟩)
  · exact lookupGap bad
  have read := (lookupSource (child := .job c n (.value x))).2 hit
  dsimp only at more
  split at more
  case' h_1 =>
    split at more
    · rcases more with bad | ⟨_,_,bad | ⟨_,_,bad⟩⟩ <;> contradiction
  all_goals exact receiverGap read more

theorem fieldGap : Gaps (CallGap c f.span) (field (source c) n x f) :=
  fun _ bad => (fieldInvocation bad).call

theorem methodGap : Gaps (CallGap c f.span) (method (source c) n s x f args) :=
  fun _ bad => (methodInvocation bad).call

private theorem namedGap : Gaps (CallGap c p.span) (named (source c) n s x args p) := by
  unfold named
  rintro loc (bad | ⟨r,hit,more⟩)
  · exact lookupGap bad
  have read := (lookupSource (child := .job c n (.value x))).2 hit
  dsimp only at more
  split at more
  · exact (invokedAt read more).call
  · rename_i _ t i
    split at more
    · rename_i ctor found
      have clean : Gaps (CallGap c p.span) (do
          for (.mk _ a,f) in args.zip ctor.fields do (source c).ask (.argument c (n-2) f.ty a) rfl) := by
        apply Gaps.bind
        · apply Gaps.loop
          rintro ⟨⟨_,_⟩,_⟩ _ _
          exact Gaps.bind Gaps.ask (fun _ => Gaps.pure)
        exact fun _ => Gaps.pure
      exact clean more
    rename_i missing
    apply CallGap.ctor read
    cases eq : (BodyLimits.ctors c t)[i]? with
    | none => rfl
    | some => exact False.elim (missing _ eq)
  split at more <;> simp [source,Bind.bind,next,fault,require] at more

theorem callGap (head : (∃ sp, x = .mk (.path p) sp) ∨
    ∃ sp ts mem, x = .mk (.genericPath p ts (some mem)) sp) :
    Gaps (CallGap c p.span) (call (source c) n s x args) := by
  rcases head with ⟨_,rfl⟩ | ⟨_,_,_,rfl⟩
  all_goals
    unfold call
    dsimp only [Expr.k]
    rintro loc (bad | ⟨_,rfl,more⟩)
    · contradiction
    exact namedGap more

/-- On a local missing record the lookup itself already succeeded.
An implicit use cannot inherit a different occurrence's resolution. -/
private theorem lookupReady {b loc r} (gap : CallGap c s loc)
    (hit : (lookup (source c) s b).yields r) :
    resolutionClash c s = false ∧ b = false := by
  unfold lookup resolve at hit
  have present : (resolved c s).isSome = true := by
    cases gap with
    | invoke read | ctor read => simp [read]
  cases clash : resolutionClash c s <;> cases b <;>
    simp [clash,present,source,Bind.bind,next,Pure.pure,done,fault] at hit ⊢

theorem fieldReady {loc} (bad : (field (source c) n x f).issue loc .missingRecord) :
    resolutionClash c f.span = false ∧ fieldAt c x f = false := by
  have gap := fieldGap bad
  unfold field at bad
  rcases bad with miss | ⟨_,hit,_⟩
  · exact lookupGap (allowed := fun _ => False) miss |>.elim
  exact lookupReady gap hit

theorem methodReady {loc} (bad : (method (source c) n s x f args).issue loc .missingRecord) :
    resolutionClash c f.span = false ∧ inherited c (.mk (.method x f args) s) = false := by
  have gap := methodGap bad
  unfold method at bad
  rcases bad with miss | ⟨_,hit,_⟩
  · exact lookupGap (allowed := fun _ => False) miss |>.elim
  exact lookupReady gap hit

theorem callReady {loc} (head : (∃ sp, x = .mk (.path p) sp) ∨
    ∃ sp ts mem, x = .mk (.genericPath p ts (some mem)) sp)
    (bad : (call (source c) n s x args).issue loc .missingRecord) :
    resolutionClash c p.span = false ∧ inherited c (.mk (.call x args) s) = false ∧
    CallGap c p.span loc := by
  have gap := callGap head bad
  rcases head with ⟨_,rfl⟩ | ⟨_,_,_,rfl⟩
  all_goals
    unfold call at bad
    dsimp only [Expr.k] at bad
    rcases bad with bad | ⟨_,rfl,bad⟩
    · contradiction
    unfold named at bad
    rcases bad with miss | ⟨_,hit,_⟩
    · exact lookupGap (allowed := fun _ => False) miss |>.elim
    exact ⟨(lookupReady gap hit).1,(lookupReady gap hit).2,gap⟩

end Requirements

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
