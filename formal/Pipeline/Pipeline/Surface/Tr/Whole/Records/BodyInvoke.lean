import Pipeline.Surface.Tr.Whole.Records.BodyLookupRules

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
    if !step && args.length != params.length then op.limit s .callArity key
    for ((.mk _ a,t),i) in (args.zip params).zipIdx do op.ask (.argument c (n-2-i) t a) rfl
    if step then return ← op.ask (.job own (n-2-args.length) (.block true f.body)) rfl
    op.returned own (n-2-args.length) f.body r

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

/-- Both pure-call paths check the number of actuals. The ordinary
path reports callArity, while a retry retains recursiveSignature. -/
private theorem enterArity
    (ok : enter (actual d c) n s key recv args f u false ps r foreign = .ok ()) :
    args.length = (ps.drop f.selfParam.toList.length).length := by
  apply Classical.byContradiction
  intro mismatch
  have bad : (args.length != (ps.drop f.selfParam.toList.length).length) = true :=
    bne_iff_ne.mpr mismatch
  unfold enter at ok
  cases foreign <;> simp only [Bool.false_eq_true,↓reduceIte] at ok <;> split at ok
  all_goals
    simp only [retry,bad,Bool.not_false,Bool.true_and,Bool.true_or,Bool.false_eq_true,
      ↓reduceIte] at ok
    try split at ok
    all_goals contradiction

theorem invokeArity
    (item : c.st.fnDefs.get? key = some (f,u))
    (sig : c.st.callables.get? key = some (.fn ps r))
    (ok : inlineCall d c n s key recv args = .ok ()) :
    recv.isSome = f.selfParam.isSome ∧ args.length = (ps.drop f.selfParam.toList.length).length := by
  rw [invokeRun] at ok
  simp only [invoke,item,sig,pure_bind] at ok
  obtain ⟨_,_,ok⟩ := BodyLimits.splitRun ok
  cases same : (recv.isSome != f.selfParam.isSome)
  case true => simp only [checkCall,same,↓reduceIte] at ok; contradiction
  refine ⟨by simpa using same,?_⟩
  simp only [checkCall,same,Bool.false_eq_true,↓reduceIte] at ok
  suffices ∃ foreign, signature (actual d c) n s key recv args f u false ps r foreign = .ok () by
    obtain ⟨_,scan⟩ := this
    simp only [signature,Bool.false_and,Bool.false_eq_true,↓reduceIte] at scan
    obtain ⟨_,_,enter⟩ := BodyLimits.splitRun scan
    exact enterArity enter
  split at ok
  · split at ok
    all_goals first | contradiction | split at ok <;> first | contradiction | exact ⟨_,ok⟩
  exact ⟨_,ok⟩

private theorem returnPassed {a b : Cx} {body : Block}
    (ok : BodyLimits.checkReturn a r body = .ok ())
    (same : a.st = b.st) (owner : a.key = b.key) :
    let .mk _ tail _ := body
    b.wantAtRec a.unit tail.sp = none → natNested r = true →
      ∃ src, b.tyAtRec a.unit tail.sp = some src ∧
        BodyLimits.conversion b tail.sp 64 src r = .ok () := by
  cases body with
  | mk ss tail sp =>
    intro raw nested
    have want : a.wantAtRec a.unit tail.sp = none := by
      simpa only [Cx.wantAtRec,same,owner] using raw
    simp only [BodyLimits.checkReturn,want,Option.isSome_none,Bool.false_eq_true,
      ↓reduceIte,nested] at ok
    split at ok
    · rename_i src read
      refine ⟨src,by simpa only [Cx.tyAtRec,same,owner] using read,?_⟩
      cases cmp : BodyLimits.conversion b tail.sp 64 src r with
      | ok => rfl
      | error => exact False.elim ((conversionFailure cmp).2.2.rejects ok)
    contradiction

/-- In the ordinary branch, both the block and inlineFn.result were
checked. The second conjunct unfolds to GetterInline.ReturnScan. -/
theorem invokeReturn
    (item : c.st.fnDefs.get? key = some (f,u))
    (sig : c.st.callables.get? key = some (.fn ps r))
    (ok : inlineCall d c n s key recv args = .ok ()) :
    let caller := if recv.isSome && u != c.unit then
      {c.toCx with stack := [], recs := []} else c.toCx
    ((caller.recs.lookup key).isSome || caller.active.contains key) = false →
    visit d (BodyLimits.Failure.callScope caller key f u)
      (n-2-args.length) (.block false f.body) = .ok () ∧
    (let .mk _ tail _ := f.body
     let a := {c.toCx with key}
     a.wantAtRec u tail.sp = none → natNested r = true →
       ∃ src, a.tyAtRec u tail.sp = some src ∧ BodyLimits.conversion a tail.sp 64 src r = .ok ()) := by
  rw [invokeRun] at ok
  simp only [invoke,item,sig,pure_bind] at ok
  obtain ⟨_,_,ok⟩ := BodyLimits.splitRun ok
  cases same : (recv.isSome != f.selfParam.isSome)
  case true => simp only [checkCall,same,↓reduceIte] at ok; contradiction
  simp only [checkCall,same,Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_and] at ok
  have scan : signature (actual d c) n s key recv args f u false ps r
      (recv.isSome && u != c.unit) = .ok () := by
    split at ok
    · split at ok <;> first | contradiction | split at ok <;> first | contradiction | exact ok
    exact ok
  simp only [signature,Bool.false_and,Bool.false_eq_true,↓reduceIte] at scan
  obtain ⟨_,_,body⟩ := BodyLimits.splitRun scan
  dsimp only
  intro inactive
  unfold enter at body
  cases foreign : (recv.isSome && u != c.unit) <;>
    simp only [foreign,Bool.false_eq_true,↓reduceIte] at body inactive ⊢
  all_goals
    first
    | rw [inactive,ite_eq_right (by decide : ¬ false = true)] at body
    | rw [ite_eq_right (by intro h; contradiction : ¬ ((([] : List (String × Ty × Ty)).lookup key).isSome ||
        ([] : List String).contains key) = true)] at body
    split at body
    · contradiction
    obtain ⟨_,_,post⟩ := BodyLimits.splitRun body
    obtain ⟨_,block,finish⟩ := BodyLimits.splitRun post
    refine ⟨block,?_⟩
    cases h : f.body
    rw [h] at finish
    exact returnPassed (b := {c.toCx with key}) finish rfl rfl

private theorem checkedShapes (c : ScanCx) (s : Span) (ts : List Check.Ty) :
    (forIn ts PUnit.unit fun t _ => do
      (source c).check s t
      pure (ForInStep.yield PUnit.unit)).yields () := by
  induction ts with
  | nil => rw [List.forIn_nil]; exact rfl
  | cons t ts ih =>
    rw [List.forIn_cons]
    exact ⟨.yield (),⟨(),trivial,rfl⟩,ih⟩

/-- At an ordinary local pure call, a count mismatch is a source
limit even when the callee never reads the unmatched parameter. -/
theorem localCallArity
    (item : c.st.fnDefs.get? key = some (f,c.unit))
    (sig : c.st.callables.get? key = some (.fn ps r))
    (receiver : recv.isSome = f.selfParam.isSome)
    (inactive : ((c.recs.lookup key).isSome || c.active.contains key) = false)
    (mismatch : args.length ≠ (ps.drop f.selfParam.toList.length).length) :
    (invoke (source c) (n+1) s key recv args).issue s (.limit .callArity) := by
  have bad := bne_iff_ne.mpr mismatch
  simp only [invoke,item,sig]
  refine .inr ⟨(),rfl,.inr ⟨(false,ps,r),rfl,?_⟩⟩
  simp only [checkCall,receiver,bne_self_eq_false,Bool.false_eq_true,Bool.and_false,
    signature,Bool.false_and,↓reduceIte]
  refine .inr ⟨(),checkedShapes c s (r :: ps),?_⟩
  simp only [enter,inactive,Bool.false_eq_true,↓reduceIte,Bool.not_false,bad,Bool.true_and]
  exact .inl ⟨rfl,rfl⟩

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

private theorem returnedAccounts {a : ScanCx}
    (same : a.st = c.st) (item : c.st.fnDefs.get? a.key = some (f,a.unit))
    (sig : c.st.callables.get? a.key = some (.fn ps r)) :
    Accounts d c ((source c).returned a n f.body r) ((actual d c).returned a n f.body r) := by
  generalize body : f.body = b
  cases b with
  | mk ss e sp =>
    constructor
    · rintro ⟨⟩ pass
      obtain ⟨_,block,ok⟩ := BodyLimits.splitRun pass
      refine ⟨trivial,?_,?_⟩
      · rintro _ _ ⟨_,_,raw,nested,src,read,path⟩
        unfold typed at read
        simp only [BodyLimits.checkReturn,raw,Option.isSome_none,Bool.false_eq_true,
          ↓reduceIte,nested,read] at ok
        exact path.rejects ok
      intro child edge
      change child = .job a n (.block false (.mk ss e sp)) at edge
      subst child
      exact block
    · exact fun _ _ => Subsingleton.elim _ _
    · intro p fail
      rcases failedBind fail with bad | ⟨_,_,bad⟩
      · exact .inr (.inl ⟨.job a n (.block false (.mk ss e sp)),rfl,same,bad⟩)
      cases raw : a.wantAtRec a.unit e.sp <;> cases nested : natNested r <;>
        simp only [BodyLimits.checkReturn,raw,Option.isSome_none,Option.isSome_some,
          Bool.false_eq_true,↓reduceIte,nested] at bad <;> try contradiction
      have edge : ((source c).returned a n (.mk ss e sp) r).needs
          (.job a n (.block false f.body)) := by rw [body]; exact rfl
      cases read : a.tyAtRec a.unit e.sp with
      | none =>
        rw [read] at bad
        cases bad
        exact .inr (.inr (.tail same item sig body edge raw nested
          ⟨rfl,rfl,rfl⟩ (.inl ⟨read,rfl⟩)))
      | some src =>
        rw [read] at bad
        obtain ⟨loc,eq,path⟩ := conversionFailure bad
        exact .inr (.inr (.tail same item sig body edge raw nested loc
          (.inr ⟨src,read,path,⟨rfl,rfl,raw,nested,src,read,path⟩,eq⟩)))

private theorem enterAccounts
    (item : c.st.fnDefs.get? key = some (f,u))
    (sig : c.st.callables.get? key = some (if step then .action ps r else .fn ps r)) :
    Accounts d c (enter (source c) n s key recv args f u step ps r foreign)
      (enter (actual d c) n s key recv args f u step ps r foreign) := by
  unfold enter
  cases foreign <;> apply branch retryAccounts
  all_goals
    refine branch stopped ?_
    apply Accounts.bind
    · apply Accounts.loop
      rintro ⟨⟨⟨_,_⟩,_⟩,_⟩ _
      exact Accounts.bind Accounts.ask (fun _ => Accounts.pure _)
    intro _
    cases step
    · exact returnedAccounts rfl item sig
    exact Accounts.ask

private theorem signatureAccounts
    (item : c.st.fnDefs.get? key = some (f,u))
    (sig : c.st.callables.get? key = some (if step then .action ps r else .fn ps r)) :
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
    · exact enterAccounts item sig
    exact Accounts.bind Accounts.ask (fun _ => enterAccounts item sig)
  exact enterAccounts item sig

private theorem checkAccounts
    (item : c.st.fnDefs.get? key = some (f,u))
    (sig : c.st.callables.get? key = some (if step then .action ps r else .fn ps r)) :
    Accounts d c (checkCall (source c) n s key recv args f u step ps r)
      (checkCall (actual d c) n s key recv args f u step ps r) := by
  unfold checkCall
  apply branch stopped
  apply branch
  · split <;> first | exact stopped | exact branch stopped (signatureAccounts item sig)
  exact signatureAccounts item sig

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
    apply Accounts.afterPure
    exact checkAccounts (by assumption) (by assumption)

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

/-- State which children can be requested, independently of the
checker or scanner result. The loop rule retains source membership. -/
def Routes {α} (allowed : Child → Prop) (req : Requirements α) :=
  ∀ ⦃child⦄, req.needs child → allowed child

namespace Routes
variable {allowed : Child → Prop}
variable {α β : Type} {a : Requirements α}

theorem pure {x : α} : Routes allowed (Pure.pure x) := fun _ h => False.elim h

theorem bind {f : α → Requirements β} (left : Routes allowed a)
    (right : ∀ x, Routes allowed (f x)) : Routes allowed (a >>= f) := by
  rintro child (need | ⟨x,_,need⟩)
  · exact left need
  exact right x need

theorem loop {xs : List α} {acc : β} {f : α → β → Requirements (ForInStep β)}
    (each : ∀ x ∈ xs, ∀ y, Routes allowed (f x y)) : Routes allowed (forIn xs acc f) := by
  induction xs generalizing acc with
  | nil => rw [List.forIn_nil]; exact pure
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply bind (each x List.mem_cons_self acc)
    intro step
    cases step
    · exact pure
    exact ih (fun x hit => each x (List.mem_cons_of_mem _ hit))

theorem ask {x eq} (hit : allowed x) : Routes allowed ((source c).ask x eq) := by
  intro child need
  change child = x at need
  exact need.symm ▸ hit

theorem check {t} : Routes allowed ((source c).check s t) := fun _ h => False.elim h

theorem pay {msg} : Routes allowed ((source c).pay s n msg) := by
  cases n <;> exact fun _ h => False.elim h

theorem fault {tag} : Routes allowed (Requirements.fault (α := α) s tag) := fun _ h => False.elim h

theorem stopped {tag} {f : α → Requirements β} :
    Routes allowed (Requirements.fault s tag >>= f) := by
  rintro child (need | ⟨_,bad,_⟩) <;> contradiction

theorem branch {p : Prop} [Decidable p] {a' : Requirements α} (yes : Routes allowed a)
    (no : Routes allowed a') : Routes allowed (if p then a else a') := by split <;> assumption

end Routes

namespace Targets
variable {α β : Type} {a : Requirements α}

theorem pure {x : α} : Targets c (Pure.pure x) :=
  Routes.pure (allowed := CallTarget c.st)

theorem bind {f : α → Requirements β} (left : Targets c a)
    (right : ∀ x, Targets c (f x)) : Targets c (a >>= f) :=
  Routes.bind (allowed := CallTarget c.st) left right

theorem loop {xs : List α} {acc : β} {f : α → β → Requirements (ForInStep β)}
    (each : ∀ x y, Targets c (f x y)) : Targets c (forIn xs acc f) :=
  Routes.loop (allowed := CallTarget c.st) (fun x _ => each x)

theorem ask {x eq} (hit : CallTarget c.st x) : Targets c ((source c).ask x eq) :=
  Routes.ask (allowed := CallTarget c.st) hit

theorem check {t} : Targets c ((source c).check s t) :=
  Routes.check (allowed := CallTarget c.st)

theorem pay {msg} : Targets c ((source c).pay s n msg) :=
  Routes.pay (allowed := CallTarget c.st)

theorem fault {tag} : Targets c (Requirements.fault (α := α) s tag) :=
  Routes.fault (allowed := CallTarget c.st)

theorem stopped {tag} {f : α → Requirements β} :
    Targets c (Requirements.fault s tag >>= f) :=
  Routes.stopped (allowed := CallTarget c.st)

theorem branch {p : Prop} [Decidable p] {a' : Requirements α} (yes : Targets c a)
    (no : Targets c a') : Targets c (if p then a else a') :=
  Routes.branch (allowed := CallTarget c.st) yes no

end Targets

/-- Only the body changes context. Even the recursive retry uses the
original receiver and actual arguments in the caller's scope. -/
inductive InvokeChild (c : ScanCx) (key : String) (recv : Option Expr) (args : List Arg) :
    Child → Prop where
  | receiver (hit : recv = some x) : InvokeChild c key recv args (.job c fuel (.value x))
  | retry (hit : Arg.mk name x ∈ args) : InvokeChild c key recv args (.expected c fuel x)
  | argument (hit : Arg.mk name x ∈ args) : InvokeChild c key recv args (.argument c fuel ty x)
  | body {a : ScanCx} (owner : a.key = key)
      (target : CallTarget c.st (.job a fuel (.block mode block))) :
      InvokeChild c key recv args (.job a fuel (.block mode block))

private theorem retryTargets
    (item : c.st.fnDefs.get? key = some (f,u))
    (sig : c.st.callables.get? key = some (if step then .action ps r else .fn ps r)) :
    Routes (InvokeChild c key recv args) (retry (source c) n s key recv args f u step ps r stack recs) := by
  unfold retry
  cases step
  case true => simp only [↓reduceIte]; exact Routes.stopped
  simp only [Bool.false_eq_true,↓reduceIte] at sig ⊢
  refine Routes.branch Routes.stopped ?_
  refine Routes.branch Routes.stopped ?_
  split
  case h_2 => exact Routes.fault
  apply Routes.branch
  case' yes =>
    cases recv
    case' some =>
      refine Routes.bind (Routes.ask ?_) (fun _ => ?_)
      · exact .receiver rfl
  all_goals
    apply Routes.bind
    · apply Routes.loop
      rintro ⟨_,_⟩ hit _
      refine Routes.bind (Routes.ask ?_) (fun _ => Routes.pure)
      exact .retry hit
    intro _
    cases h : recs.lookup key with
    | none => exact Routes.ask (.body rfl ⟨rfl,f,ps,r,item,sig,rfl⟩)
    | some sig => exact Routes.branch Routes.stopped Routes.pure

private theorem enterTargets
    (item : c.st.fnDefs.get? key = some (f,u))
    (sig : c.st.callables.get? key = some (if step then .action ps r else .fn ps r)) :
    Routes (InvokeChild c key recv args) (enter (source c) n s key recv args f u step ps r foreign) := by
  unfold enter
  cases foreign <;> apply Routes.branch (retryTargets item sig)
  all_goals
    refine Routes.branch Routes.stopped ?_
    apply Routes.bind
    · apply Routes.loop
      rintro ⟨⟨⟨_,_⟩,_⟩,_⟩ hit _
      refine Routes.bind (Routes.ask ?_) (fun _ => Routes.pure)
      exact .argument (List.of_mem_zip (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hit))).1
    intro _
    cases step
    · generalize eq : f.body = b
      cases b
      intro child edge
      change child = .job _ _ (.block false _) at edge
      subst child
      exact .body rfl ⟨rfl,f,ps,r,item,sig,eq⟩
    exact Routes.ask (.body rfl ⟨rfl,f,ps,r,item,sig,rfl⟩)

private theorem signatureTargets
    (item : c.st.fnDefs.get? key = some (f,u))
    (sig : c.st.callables.get? key = some (if step then .action ps r else .fn ps r)) :
    Routes (InvokeChild c key recv args) (signature (source c) n s key recv args f u step ps r foreign) := by
  unfold signature
  refine Routes.branch Routes.stopped ?_
  apply Routes.bind
  · apply Routes.loop
    exact fun _ _ _ => Routes.bind Routes.check (fun _ => Routes.pure)
  intro _
  apply Routes.branch
  · cases recv
    · exact enterTargets item sig
    refine Routes.bind (Routes.ask ?_) (fun _ => enterTargets item sig)
    exact .receiver rfl
  exact enterTargets item sig

private theorem checkTargets
    (item : c.st.fnDefs.get? key = some (f,u))
    (sig : c.st.callables.get? key = some (if step then .action ps r else .fn ps r)) :
    Routes (InvokeChild c key recv args) (checkCall (source c) n s key recv args f u step ps r) := by
  unfold checkCall
  refine Routes.branch Routes.stopped ?_
  apply Routes.branch
  · split <;> first | exact Routes.stopped | exact Routes.branch Routes.stopped (signatureTargets item sig)
  exact signatureTargets item sig

theorem invokeChildren : Routes (InvokeChild c key recv args) (invoke (source c) n s key recv args) := by
  unfold invoke
  refine Routes.bind Routes.pay ?_
  intro _
  split
  case h_2 => exact Routes.fault
  rename_i f u item
  split
  case h_3 => exact Routes.stopped
  all_goals
    rename_i ps r sig
    rintro child (bad | ⟨_,rfl,need⟩)
    · contradiction
  · exact checkTargets (step := false) (n := n) (s := s) (recv := recv) (args := args) item sig need
  · exact checkTargets (step := true) (n := n) (s := s) (recv := recv) (args := args) item sig need

theorem invokeTargets : Targets c (invoke (source c) n s key recv args) := by
  intro child hit
  cases invokeChildren hit with
  | receiver | retry | argument => trivial
  | body _ target => exact target

/-- Receivers, arguments and recursive retries have their own
visits or named limits. Only these declaration reads can be absent
during the local inline check. -/
inductive InvokeGap (c : ScanCx) (key : String) : Prop where
  | item (absent : c.st.fnDefs.get? key = none)
  | signature (absent : ∀ ps r, c.st.callables.get? key ≠ some (.fn ps r) ∧
      c.st.callables.get? key ≠ some (.action ps r))
  | layout {action : Bool} (sig : c.st.callables.get? key = some (if action then .action params result else .fn params result))
      (member : t ∈ result :: params) (bad : Diagnosis c.st t .missingRecord)

private theorem retryGap {allowed : Span → Prop} :
    Gaps allowed (retry (source c) n s key recv args f u step ps r stack recs) := by
  unfold retry
  refine Gaps.branch Gaps.stopped ?_
  refine Gaps.branch Gaps.stopped ?_
  refine Gaps.branch Gaps.stopped ?_
  split
  case h_2 => exact Gaps.limit
  apply Gaps.branch
  case' yes =>
    cases recv
    case' some => refine Gaps.bind Gaps.ask (fun _ => ?_)
  all_goals
    apply Gaps.bind
    · apply Gaps.loop
      rintro ⟨_,_⟩ _ _
      exact Gaps.bind Gaps.ask (fun _ => Gaps.pure)
    intro _
    cases recs.lookup key with
    | none => exact Gaps.ask
    | some => exact Gaps.branch Gaps.stopped Gaps.pure

private theorem enterGap {allowed : Span → Prop} :
    Gaps allowed (enter (source c) n s key recv args f u step ps r foreign) := by
  unfold enter
  cases foreign <;> dsimp only [Bool.false_eq_true,↓reduceIte] <;> refine Gaps.branch retryGap ?_
  all_goals
    refine Gaps.branch Gaps.stopped ?_
    apply Gaps.bind
    · apply Gaps.loop
      rintro ⟨⟨⟨_,_⟩,_⟩,_⟩ _ _
      exact Gaps.bind Gaps.ask (fun _ => Gaps.pure)
    intro _
    cases step
    · cases f.body
      exact fun _ bad => nomatch bad.2.1
    exact Gaps.ask

private theorem signatureGap
    (sig : c.st.callables.get? key = some (if step then .action ps r else .fn ps r)) :
    Gaps (fun loc => loc = s ∧ InvokeGap c key)
      (signature (source c) n s key recv args f u step ps r foreign) := by
  unfold signature
  refine Gaps.branch Gaps.stopped ?_
  apply Gaps.bind
  · apply Gaps.loop
    intro t hit _
    exact Gaps.bind (fun _ bad => ⟨bad.1,.layout sig hit bad.2⟩) (fun _ => Gaps.pure)
  intro _
  apply Gaps.branch
  · cases recv
    · exact enterGap
    exact Gaps.bind Gaps.ask (fun _ => enterGap)
  exact enterGap

private theorem checkGap
    (sig : c.st.callables.get? key = some (if step then .action ps r else .fn ps r)) :
    Gaps (fun loc => loc = s ∧ InvokeGap c key)
      (checkCall (source c) n s key recv args f u step ps r) := by
  unfold checkCall
  refine Gaps.branch Gaps.stopped ?_
  apply Gaps.branch
  · split <;> first | exact Gaps.stopped | exact Gaps.branch Gaps.stopped (signatureGap sig)
  exact signatureGap sig

theorem invokeGap : Gaps (fun loc => loc = s ∧ InvokeGap c key)
    (invoke (source c) n s key recv args) := by
  unfold invoke
  refine Gaps.bind Gaps.pay ?_
  intro _
  split
  case h_2 =>
    rename_i absent
    intro loc why
    refine ⟨why.1,.item ?_⟩
    cases eq : c.st.fnDefs.get? key with
    | none => rfl
    | some p => cases p; exact False.elim (absent _ _ eq)
  split
  case h_3 =>
    rename_i notFn notAction
    rintro loc (why | ⟨_,bad,_⟩)
    · exact ⟨why.1,.signature fun a b => ⟨notFn a b,notAction a b⟩⟩
    exact False.elim bad
  all_goals
    rename_i ps r sig
    rintro loc (bad | ⟨_,rfl,why⟩)
    · contradiction
  · exact checkGap (step := false) (n := n) (s := s) (recv := recv) (args := args) sig why
  exact checkGap (step := true) (n := n) (s := s) (recv := recv) (args := args) sig why

end Requirements

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
