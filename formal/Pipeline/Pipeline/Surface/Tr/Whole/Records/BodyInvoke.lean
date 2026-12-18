import Pipeline.Surface.Tr.Whole.Records.BodyRequirements

/-! F0019, #440. Inlining either checks an ordinary callee, enters the
first recursive body with its packed signature, or calls that signature.
Receiver retries and arguments stay in the caller's scope. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (ScanCx Problem typed resolved)
open BodyLimits.Failure (visit charge valueSite inlineCall inherited resolutionClash)

namespace Requirements
variable {M : Type → Type} [Monad M] {c : ScanCx} {d n : Nat} {s : Span}
  {key : String} {recv : Option Expr} {args : List Arg}

private def callable (c : Cx) : ScanCx :=
  { c with source := Thunk.mk fun _ => do
      let start ← (BodyEntry.entryAt c.st c.key).toOption
      guard (start.cur == c.unit && start.within == some c.key)
      return { c.st with tySubst := start.tySubst, selfTy? := start.selfTy?,
                         within := start.within, inMono := start.inMono, synthetic := start.synthetic } }

private def retry (op : Ops c M) (n : Nat) (s : Span) (key : String)
    (recv : Option Expr) (args : List Arg) (f : FnItem) (u : Nat)
    (step : Bool) (ps : List Check.Ty) (r : Check.Ty) (stack : List String)
    (recs : List (String × Ty × Ty)) : M Unit := do
  let params := ps.drop f.selfParam.toList.length
  let own := callable { Cx.forCall c.st u key f.name.text stack with recs, consts := c.consts }
  let installed := recs.lookup key
  if step then op.limit s .actionCycle key
  if r == .nat || ps.contains .nat then op.limit s .natRecursion key
  if args.length != params.length || ps.length != f.params.length + f.selfParam.toList.length then
    op.limit s .recursiveSignature key
  let some (ret :: ts) := (r :: ps).mapM (Front.lay c.st Front.layDepth)
    | op.limit s .recursiveSignature key
  let packed := Front.tupTy ts
  -- The retry checks the receiver again at the smaller allowance.
  -- Both paths pack arguments in caller scope, outside the new signature.
  if installed.isNone then
    if let some a := recv then op.ask (.job c (n-1) (.value a)) rfl
  for .mk _ a in args do op.ask (.expected c (n-1) a) rfl
  if let some sig := installed then
    if sig != (packed,ret) then op.limit s .recursiveSignature key
    return
  -- inlineFn, one unpack per formal (including self), unpack [] and trBlockAt.
  let body := { own with recs := (key,packed,ret) :: recs }
  return ← op.ask (.job body (n-3-ps.length) (.block false f.body)) rfl

private def enter (op : Ops c M) (n : Nat) (s : Span) (key : String)
    (recv : Option Expr) (args : List Arg) (f : FnItem) (u : Nat)
    (step : Bool) (ps : List Check.Ty) (r : Check.Ty) (foreign : Bool) : M Unit := do
  let params := ps.drop f.selfParam.toList.length
  let (stack,recs) := if foreign then ([],[]) else (c.active,c.recs)
  let own := callable { Cx.forCall c.st u key f.name.text stack with recs, consts := c.consts }
  let installed := recs.lookup key
  if installed.isSome || stack.contains key then
    retry op n s key recv args f u step ps r stack recs
  else
    for ((.mk _ a,t),i) in (args.zip params).zipIdx do op.ask (.argument c (n-2-i) t a) rfl
    op.ask (.job own (n-2-args.length) (.block step f.body)) rfl

private def signature (op : Ops c M) (n : Nat) (s : Span) (key : String)
    (recv : Option Expr) (args : List Arg) (f : FnItem) (u : Nat)
    (step : Bool) (ps : List Check.Ty) (r : Check.Ty) (foreign : Bool) : M Unit := do
  if step && r == .nat then op.limit s .natActionResult key
  for t in r :: ps do op.check s t
  -- Pure calls have already visited their receiver at the call site.
  if step then
    if let some a := recv then op.ask (.job c (n-1) (.value a)) rfl
  enter op n s key recv args f u step ps r foreign

private def checkCall (op : Ops c M) (n : Nat) (s : Span) (key : String)
    (recv : Option Expr) (args : List Arg) (f : FnItem) (u : Nat)
    (step : Bool) (ps : List Check.Ty) (r : Check.Ty) : M Unit := do
  if recv.isSome != f.selfParam.isSome then op.limit s .receiverForm key
  let foreign := !step && recv.isSome && u != c.unit
  if foreign then
    match Front.lay c.st Front.layDepth r with
    | some .int | some .bool => if !args.isEmpty then op.limit s .foreignMethod key
    | _ => op.limit s .foreignMethod key
  signature op n s key recv args f u step ps r foreign

def invoke (op : Ops c M) (n : Nat) (s : Span) (key : String)
    (recv : Option Expr) (args : List Arg) : M Unit := do
  op.pay s n "inline call"
  let some (f,u) := c.st.fnDefs.get? key | op.absent s key
  let (step,ps,r) ← match c.st.callables.get? key with
    | some (.fn ps r) => pure (false,ps,r)
    | some (.action ps r) => pure (true,ps,r)
    | _ => op.absent s key
  checkCall op n s key recv args f u step ps r

theorem invokeRun : inlineCall d c n s key recv args =
    invoke (actual d c) n s key recv args := by rfl

variable {f : FnItem} {u : Nat} {step foreign : Bool} {ps : List Check.Ty} {r : Check.Ty}
  {stack : List String} {recs : List (String × Ty × Ty)}

private theorem retryAccounts :
    Accounts d c (retry (source c) n s key recv args f u step ps r stack recs)
      (retry (actual d c) n s key recv args f u step ps r stack recs) := by
  unfold retry
  apply branch stopped
  apply branch stopped
  apply branch stopped
  split
  case h_2 => exact Accounts.limit
  apply branch
  case' yes =>
    cases recv
    case' some => apply Accounts.bind Accounts.ask; intro _
  all_goals
    apply Accounts.bind
    · apply Accounts.loop
      rintro ⟨_,_⟩ _
      exact Accounts.bind Accounts.ask (fun _ => Accounts.pure _)
    intro _
    cases h : recs.lookup key with
    | none => exact Accounts.ask
    | some sig => exact branch stopped (Accounts.pure _)

private theorem enterAccounts :
    Accounts d c (enter (source c) n s key recv args f u step ps r foreign)
      (enter (actual d c) n s key recv args f u step ps r foreign) := by
  unfold enter
  cases foreign <;> apply branch retryAccounts
  all_goals
    apply Accounts.bind
    · apply Accounts.loop
      rintro ⟨⟨⟨_,_⟩,_⟩,_⟩ _
      exact Accounts.bind Accounts.ask (fun _ => Accounts.pure _)
    exact fun _ => Accounts.ask

private theorem signatureAccounts :
    Accounts d c (signature (source c) n s key recv args f u step ps r foreign)
      (signature (actual d c) n s key recv args f u step ps r foreign) := by
  unfold signature
  apply branch stopped
  apply Accounts.bind
  · apply Accounts.loop
    exact fun _ _ => Accounts.bind Accounts.check (fun _ => Accounts.pure _)
  intro _
  apply branch
  · cases recv
    · exact enterAccounts
    exact Accounts.bind Accounts.ask (fun _ => enterAccounts)
  exact enterAccounts

private theorem checkAccounts :
    Accounts d c (checkCall (source c) n s key recv args f u step ps r)
      (checkCall (actual d c) n s key recv args f u step ps r) := by
  unfold checkCall
  apply branch stopped
  apply branch
  · split <;> first | exact stopped | exact branch stopped signatureAccounts
  exact signatureAccounts

theorem invokeAccounts :
    Accounts d c (invoke (source c) n s key recv args) (invoke (actual d c) n s key recv args) := by
  unfold invoke
  apply Accounts.bind Accounts.pay
  intro _
  split
  case h_2 => exact Accounts.absent
  split
  case h_3 => exact noRecord
  all_goals
    apply Accounts.bind (Accounts.pure _)
    rintro ⟨_,_,_⟩
    exact checkAccounts

/-- A call may also request its receiver or an argument. Only a block
child enters a callable. Recover its declaration at the child's own
key and unit, even when retry has installed a packed signature. -/
def CallTarget (st : Check.St) : Child → Prop
  | .job a _ (.block mode body) =>
    a.st = st ∧ ∃ fn ps r, st.fnDefs.get? a.key = some (fn,a.unit) ∧
      st.callables.get? a.key = some (if mode then .action ps r else .fn ps r) ∧
      fn.body = body
  | _ => True

def Targets {α} (c : ScanCx) (req : Requirements α) :=
  ∀ ⦃child⦄, req.needs child → CallTarget c.st child

namespace Targets
variable {α β : Type} {a : Requirements α}

theorem pure {x : α} : Targets c (Pure.pure x) := fun _ h => False.elim h

theorem bind {f : α → Requirements β} (left : Targets c a)
    (right : ∀ x, Targets c (f x)) : Targets c (a >>= f) := by
  rintro child (need | ⟨x,_,need⟩)
  · exact left need
  exact right x need

theorem loop {xs : List α} {acc : β} {f : α → β → Requirements (ForInStep β)}
    (each : ∀ x y, Targets c (f x y)) : Targets c (forIn xs acc f) := by
  induction xs generalizing acc with
  | nil => rw [List.forIn_nil]; exact pure
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply bind (each x acc)
    intro step
    cases step
    · exact pure
    exact ih

theorem ask {x eq} (hit : CallTarget c.st x) : Targets c ((source c).ask x eq) := by
  intro child need
  change child = x at need
  exact need.symm ▸ hit

theorem check {t} : Targets c ((source c).check s t) := fun _ h => False.elim h

theorem pay {msg} : Targets c ((source c).pay s n msg) := by
  cases n <;> exact fun _ h => False.elim h

theorem fault {tag} : Targets c (Requirements.fault (α := α) s tag) := fun _ h => False.elim h

theorem stopped {tag} {f : α → Requirements β} :
    Targets c (Requirements.fault s tag >>= f) := by
  rintro child (need | ⟨_,bad,_⟩) <;> contradiction

theorem branch {p : Prop} [Decidable p] {a' : Requirements α} (yes : Targets c a)
    (no : Targets c a') : Targets c (if p then a else a') := by split <;> assumption

end Targets

private theorem retryTargets
    (item : c.st.fnDefs.get? key = some (f,u))
    (sig : c.st.callables.get? key = some (if step then .action ps r else .fn ps r)) :
    Targets c (retry (source c) n s key recv args f u step ps r stack recs) := by
  unfold retry
  cases step
  case true => simp only [↓reduceIte]; exact Targets.stopped
  simp only [Bool.false_eq_true,↓reduceIte] at sig ⊢
  apply Targets.branch Targets.stopped
  apply Targets.branch Targets.stopped
  split
  case h_2 => exact Targets.fault
  apply Targets.branch
  case' yes =>
    cases recv
    case' some =>
      refine Targets.bind (Targets.ask ?_) (fun _ => ?_)
      · trivial
  all_goals
    apply Targets.bind
    · apply Targets.loop
      rintro ⟨_,_⟩ _
      refine Targets.bind (Targets.ask ?_) (fun _ => Targets.pure)
      trivial
    intro _
    cases h : recs.lookup key with
    | none => exact Targets.ask ⟨rfl,f,ps,r,item,sig,rfl⟩
    | some sig => exact Targets.branch Targets.stopped Targets.pure

private theorem enterTargets
    (item : c.st.fnDefs.get? key = some (f,u))
    (sig : c.st.callables.get? key = some (if step then .action ps r else .fn ps r)) :
    Targets c (enter (source c) n s key recv args f u step ps r foreign) := by
  unfold enter
  cases foreign <;> apply Targets.branch (retryTargets item sig)
  all_goals
    apply Targets.bind
    · apply Targets.loop
      rintro ⟨⟨⟨_,_⟩,_⟩,_⟩ _
      refine Targets.bind (Targets.ask ?_) (fun _ => Targets.pure)
      trivial
    intro _
    exact Targets.ask ⟨rfl,f,ps,r,item,sig,rfl⟩

private theorem signatureTargets
    (item : c.st.fnDefs.get? key = some (f,u))
    (sig : c.st.callables.get? key = some (if step then .action ps r else .fn ps r)) :
    Targets c (signature (source c) n s key recv args f u step ps r foreign) := by
  unfold signature
  apply Targets.branch Targets.stopped
  apply Targets.bind
  · apply Targets.loop
    exact fun _ _ => Targets.bind Targets.check (fun _ => Targets.pure)
  intro _
  apply Targets.branch
  · cases recv
    · exact enterTargets item sig
    refine Targets.bind (Targets.ask ?_) (fun _ => enterTargets item sig)
    trivial
  exact enterTargets item sig

private theorem checkTargets
    (item : c.st.fnDefs.get? key = some (f,u))
    (sig : c.st.callables.get? key = some (if step then .action ps r else .fn ps r)) :
    Targets c (checkCall (source c) n s key recv args f u step ps r) := by
  unfold checkCall
  apply Targets.branch Targets.stopped
  apply Targets.branch
  · split <;> first | exact Targets.stopped | exact Targets.branch Targets.stopped (signatureTargets item sig)
  exact signatureTargets item sig

theorem invokeTargets : Targets c (invoke (source c) n s key recv args) := by
  unfold invoke
  apply Targets.bind Targets.pay
  intro _
  split
  case h_2 => exact Targets.fault
  rename_i f u item
  split
  case h_3 => exact Targets.stopped
  all_goals
    rename_i ps r sig
    rintro child (bad | ⟨_,rfl,need⟩)
    · contradiction
  · exact checkTargets (step := false) (n := n) (s := s) (recv := recv) (args := args) item sig need
  · exact checkTargets (step := true) (n := n) (s := s) (recv := recv) (args := args) item sig need

end Requirements

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
