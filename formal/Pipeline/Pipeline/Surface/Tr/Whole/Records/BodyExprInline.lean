import Pipeline.Surface.Tr.Expr
import Pipeline.Surface.Tr.Whole.Records.BodyLimits
import Pipeline.Surface.Tr.Whole.Records.BodyStmtNat

/-! F0019, #440. Receiver-only inlining at an already translated
receiver. These lemmas are independent of the visit family and accept
the actual caller, including a conversion marker. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.GetterInline
open _root_.Surface TypedTLA

variable {c : Cx} {key : String} {fn : _root_.Surface.FnItem} {home n : Nat}
  {Φ : FnTyEnv} {Γ : TyEnv} {ρ σ τ : Ty} {x : SExpr} {t r : Check.Ty}

/-- The scanner charges the block itself after inlineFn and the
empty bindParams step. This remains true for an empty statement list. -/
theorem room {j} {q : BodyLimits.ScanCx} {block : SBlock}
    (seen : BodyLimits.Failure.visit j q (n-2) (.block false block) = .ok ()) :
    2 < n := by
  cases block with
  | mk ss tail s =>
    cases j with
    | zero => contradiction
    | succ j =>
      change (BodyLimits.budget q.toCx s (n-2) "block" >>= _) = .ok () at seen
      obtain ⟨_,paid,_⟩ := BodyLimits.splitRun seen
      apply Nat.lt_of_not_ge
      intro h
      rw [Nat.sub_eq_zero_of_le h] at paid
      contradiction

/-- The two fast exits in the scan are unavailable on the ordinary
route. Cross-unit calls clear both stacks before this test. -/
def Inactive (c : Cx) (key : String) (home : Nat) : Prop :=
  let caller := if home != c.unit then {c with stack := [], recs := []} else c
  ((caller.recs.lookup key).isSome || caller.active.contains key) = false

/-- There is no explicit argument after self. The block translation
still depends on the result-binding syntax of the statements. -/
def block (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (a : Cx) (body : SBlock) : E (STm Φ Γ) :=
  let .mk ss tail _ := body
  if Check.hasTryLet ss then trResultBlock n Φ Γ a ss tail
  else trBlock n Φ Γ a ss tail

theorem bindEmpty (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c a : Cx) (body : SBlock) :
    bindParams (n+1) Φ Γ c a [] [] [] [] body = block n Φ Γ a body := by
  rw [bindParams.eq_def]
  rfl

/-- The block receives exactly the variable chosen by inlineFn. A
computed receiver introduces a let at its actual translated type. -/
def BodyTerm (n : Nat) (a : Cx) (recv : Tm Φ Γ ρ) (body : SBlock) (τ : Ty) : Prop :=
  let run := fun Δ v => ∃ b, block n Φ Δ {a with self := some v} body = .ok ⟨τ,b⟩
  match recv.e with
  | .var v => run Γ v
  | _ =>
    let sv := a.temp "receiver"
    run (Γ.extend sv ρ) sv

def once (n : Nat) (c a : Cx) (recv : Tm Φ Γ ρ) (body : SBlock) : E (STm Φ Γ) := do
  match recv.e with
  | .var v => bindParams (n+1) Φ Γ c {a with self := some v} [] [] [] [] body
  | _ =>
    let sv := a.temp "receiver"
    let b ← bindParams (n+1) Φ (Γ.extend sv ρ) c {a with self := some sv} [] [] [] [] body
    return ⟨b.ty, Tm.letIn sv recv b.tm⟩

theorem runOnce {a : Cx} {recv : Tm Φ Γ ρ} {body : SBlock}
    (c : Cx) (term : BodyTerm n a recv body τ) :
    ∃ b, once n c a recv body = .ok ⟨τ,b⟩ := by
  unfold BodyTerm at term
  dsimp only at term
  unfold once
  split at term
  · simpa only [bindEmpty] using term
  · obtain ⟨b,pass⟩ := term
    simp only [bindEmpty,pass,pure,Except.pure,Bind.bind,Except.bind]
    exact ⟨_,rfl⟩

/-- Only an unmarked nested Nat return needs a tail observation.
The lookup uses the callee key even though the result is wrapped in
the caller's context. -/
def ReturnScan (c : Cx) (key : String) (home : Nat) (r : Check.Ty) (body : SBlock) : Prop :=
  let .mk _ tail _ := body
  let a := {c with key}
  a.wantAtRec home tail.sp = none → natNested r = true →
    ∃ src, a.tyAtRec home tail.sp = some src ∧
      BodyLimits.conversion a tail.sp 64 src r = .ok ()

def finish (c : Cx) (key : String) (home : Nat) (r : Check.Ty) (body : SBlock)
    (v : STm Φ Γ) : E (STm Φ Γ) := do
  let .mk _ tail _ := body
  let a := {c with key}
  if (a.wantAtRec home tail.sp).isSome then return v
  if natNested r then
    let some src := a.tyAtRec home tail.sp | natNestedErr
    return ← natMeet c src r v
  if !(← natDest r) then return v
  return ⟨.int, ← toNat (c.temp "r") (← v.at .int "a Nat")⟩

theorem finishTerm {body : SBlock} (scan : ReturnScan c key home r body)
    (layout : Front.lay c.st Front.layDepth r = some τ) (v : Tm Φ Γ τ) :
    ∃ b, finish c key home r body ⟨τ,v⟩ = .ok ⟨τ,b⟩ := by
  cases body with
  | mk ss tail pos =>
    unfold ReturnScan at scan
    dsimp only at scan
    unfold finish
    dsimp only
    cases want : ({c with key} : Cx).wantAtRec home tail.sp with
    | some => exact ⟨_,rfl⟩
    | none =>
      by_cases nested : natNested r = true
      · obtain ⟨src,read,conversion⟩ := scan want nested
        obtain ⟨b,term⟩ := BodyStmt.Destination.natMeetTerm conversion layout v
        simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,nested,read,term]
        exact ⟨_,rfl⟩
      by_cases scalar : r = .nat
      · subst r
        have eq : some Ty.int = some τ := layout
        cases eq
        obtain ⟨b,run⟩ := BodyStmt.Destination.toNatTerm (c.temp "r") v
        simp [natDest,nested,STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure,run]
      · simp [natDest,nested,scalar,Bind.bind,Except.bind,pure,Except.pure]

def stacks (c : Cx) (home : Nat) : List String × List (String × Ty × Ty) :=
  if home != c.unit then ([],[]) else (c.active,c.recs)

def scope (c : Cx) (key : String) (home : Nat) : Cx :=
  let (stack,recs) := stacks c home
  { Cx.forCall c.st home key (c.freshScope key) stack with
    recs, tempDepth := c.tempDepth, consts := c.consts }

theorem Inactive.clear (off : Inactive c key home) :
    (stacks c home).2.lookup key = none ∧ (stacks c home).1.contains key = false := by
  by_cases h : (home != c.unit) = true
  · simp [stacks,h]
  · simpa [Inactive,stacks,h] using off

set_option maxHeartbeats 1000000 in
/-- Successful first translation discharges the whole inline call,
including the foreign-method guard. The receiver's actual type can
differ from the declared layout in this nonrecursive branch. -/
theorem ordinary {recv : Tm Φ Γ ρ}
    (item : c.st.fnDefs.get? key = some (fn,home))
    (sig : c.st.callables.get? key = some (.fn [t] r))
    (kind : fn.kind = .fn) (receiver : fn.selfParam.isSome = true) (empty : fn.params = [])
    (param : Front.lay c.st Front.layDepth t = some σ)
    (layout : Front.lay c.st Front.layDepth r = some τ)
    (foreign : home ≠ c.unit → τ = .int ∨ τ = .bool)
    (off : Inactive c key home) (scan : ReturnScan c key home r fn.body)
    (body : BodyTerm n (scope c key home) recv fn.body τ) :
    ∃ b, inlineFn (n+2) Φ Γ c key (some ⟨ρ,recv⟩) (some x) [] = .ok ⟨τ,b⟩ := by
  obtain ⟨v,pass⟩ := runOnce c body
  obtain ⟨b,out⟩ := finishTerm scan layout v
  refine ⟨b,?_⟩
  have mapped : [t].mapM c.lay = .ok [σ] := by
    rw [List.mapM_cons,Cx.lay,param]; rfl
  have result : c.lay r = .ok τ := by rw [Cx.lay,layout]; rfl
  have dest : [t].mapM natDest = .ok [t == .nat] := by rw [List.mapM_cons]; rfl
  have allow : ((home != c.unit) && !(τ == .bool || τ == .int)) = false := by
    by_cases h : home = c.unit
    · simp [h]
    rcases foreign h with rfl | rfl <;> simp
  obtain ⟨installed,active⟩ := off.clear
  unfold stacks at installed active
  obtain ⟨self,has⟩ := Option.isSome_iff_exists.mp receiver
  have pureFn : (fn.kind == .action) = false := by rw [kind]; rfl
  rw [inlineFn.eq_def]
  simp only [item,sig,pureFn,mapped,result,dest,has,empty,Option.isSome_some,Bool.true_and,
    List.isEmpty_nil,Bool.not_true,Bool.false_or,allow,installed,active,Bool.false_eq_true,
    ↓reduceIte,natDest,pure,Except.pure,Bind.bind,Except.bind]
  change tryTranslation (once n c (scope c key home) recv fn.body)
    (finish c key home r fn.body) _ = _
  rw [pass]
  exact out

/-- An active key without an installed signature triggers the recursive
retry. Its receiver is scanned again in the caller. Only the body sees
the new signature, after charging for the singleton unpack. -/
theorem retryScan {j : Nat} {q : BodyLimits.ScanCx} {s : Span}
    (call : BodyLimits.Failure.inlineCall j q n s key (some x) [] = .ok ())
    (item : q.st.fnDefs.get? key = some (fn,home))
    (sig : q.st.callables.get? key = some (.fn [t] r))
    (receiver : fn.selfParam.isSome = true)
    (param : Front.lay q.st Front.layDepth t = some σ)
    (layout : Front.lay q.st Front.layDepth r = some τ)
    (localUnit : home = q.unit) (empty : q.recs = [])
    (active : q.active.contains key = true) :
    (r == .nat) = false ∧ (t == .nat) = false ∧
    BodyLimits.Failure.visit j q (n-1) (.value x) = .ok () ∧ 4 < n ∧
    BodyLimits.Failure.visit j
      {BodyLimits.Failure.callScope q key fn home with recs := [(key,σ,τ)]}
      (n-4) (.block false fn.body) = .ok () := by
  have mapped : [r,t].mapM (Front.lay q.st Front.layDepth) = some [τ,σ] := by
    rw [List.mapM_cons,List.mapM_cons,layout,param]; rfl
  obtain ⟨_,_,rest⟩ := BodyLimits.splitRun call
  simp only [item,sig,pure_bind,Option.isSome_some,receiver,bne_self_eq_false,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.false_eq_true,↓reduceIte,
    localUnit] at rest
  obtain ⟨_,_,retry⟩ := BodyLimits.splitRun rest
  simp only [empty,active,Bool.or_true,↓reduceIte] at retry
  split at retry
  · contradiction
  rename_i nonNat
  split at retry
  · contradiction
  rw [mapped] at retry
  obtain ⟨_,replay,body⟩ := BodyLimits.splitRun retry
  clear retry rest
  have types : (r == .nat) = false ∧ (t == .nat) = false := by
    simp at nonNat
    exact ⟨beq_eq_false_iff_ne.mpr nonNat.1,beq_eq_false_iff_ne.mpr (Ne.symm nonNat.2)⟩
  refine ⟨types.1,types.2,replay,?_⟩
  suffices seen : BodyLimits.Failure.visit j
      {BodyLimits.Failure.callScope q key fn home with recs := [(key,σ,τ)]}
      (n-4) (.block false fn.body) = .ok () by
    have fuel := room (n := n-2) seen
    exact ⟨by omega,seen⟩
  rw [localUnit]
  exact body

/-- A recursive retry unpacks just self. The ordinary block pays one
step for trBlockAt. A result block is entered directly. -/
def RetryBlock (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (a : Cx) (body : SBlock) (τ : Ty) : Prop :=
  let .mk ss tail _ := body
  ∃ b, (if Check.hasTryLet ss then trResultBlock (n+1) Φ Γ a ss tail
        else trBlock n Φ Γ a ss tail) = .ok ⟨τ,b⟩

theorem unpackReceiver {a : Cx} {arg self : Var} {body : SBlock}
    (term : RetryBlock n Φ ((Γ.extend arg σ).extend self σ) a body τ) :
    ∃ b, unpack (n+3) Φ (Γ.extend arg σ) a [σ] arg [(self,none)] 0 τ body = .ok b := by
  obtain ⟨v,read⟩ := BodyStmt.Guard.variableRead (Φ := Φ) (Γ := Γ.extend arg σ)
    (x := arg) (ξ := σ) (by simp [TyEnv.extend])
  have inner : ∃ b, unpack (n+2) Φ ((Γ.extend arg σ).extend self σ) a [σ] arg [] 1 τ body =
      .ok b := by
    cases body with
    | mk ss tail pos =>
      obtain ⟨t,ok⟩ := term
      rw [unpack.eq_def]
      cases h : Check.hasTryLet ss <;>
        simp [h] at ok <;>
        simp [h,trBlockAt.eq_def,ok,STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]
  obtain ⟨b,done⟩ := inner
  rw [unpack.eq_def]
  simp only [Front.tupTy,read,Bind.bind,Except.bind]
  change ∃ t, (unpack (n+2) Φ ((Γ.extend arg σ).extend self σ) a [σ] arg [] 1 τ body >>=
    fun u => pure (Tm.letIn self v u)) = .ok t
  rw [done]
  exact ⟨_,rfl⟩

/-- The retry sentinel is distinct from exhaustion for every source
key, including the empty string. -/
theorem retryError (key : String) : recErr key ≠ exhausted := by
  intro bad
  have len := congrArg String.length bad
  change ("translator: " ++ key ++ " is recursive").length = 23 at len
  rw [String.length_append,String.length_append] at len
  change 12 + key.length + 13 = 23 at len
  omega

def RetryTerm (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (key : String)
    (home : Nat) (σ τ : Ty) (body : SBlock) : Prop :=
  let a := scope c key home
  let sv := a.temp "receiver"
  let own := {a with recs := [(key,σ,τ)], self := some sv}
  RetryBlock n (Φ.extend key σ τ) ((Γ.extend (a.temp "args") σ).extend sv σ) own body τ

/-- Subsumption can widen a variable, but it cannot introduce
one that is absent from the environment. -/
theorem variableBinding {v : Var} (typed : HasTypeM Φ Γ (.var v) ρ) :
    ∃ σ, Γ v = some σ ∧ TypedTLA.Subtype σ ρ := by
  generalize eq : TypedTLA.Expr.var v = e at typed
  induction typed <;> cases eq
  case var h => exact ⟨_,h,.refl _⟩
  case sub _ ih =>
    obtain ⟨σ,hit,le⟩ := ih rfl
    exact ⟨σ,hit,.trans le (by assumption)⟩

/-- A direct variable retains its actual lookup type. A computed
receiver gets a fresh let at the type of its translated term. -/
def bindingType (recv : Tm Φ Γ ρ) : Ty :=
  match recv.e with
  | .var v => (Γ v).getD ρ
  | _ => ρ

theorem bindingType.variable {recv : Tm Φ Γ ρ} {v : Var} (eq : recv.e = .var v) :
    Γ v = some (bindingType recv) := by
  have typed := recv.ok
  rw [eq] at typed
  obtain ⟨σ,hit,_⟩ := variableBinding typed
  simp [bindingType,eq,hit]

theorem bindingType.exact {recv : Tm Φ Γ ρ}
    (read : ∀ v, recv.e = .var v → Γ v = some ρ) : bindingType recv = ρ := by
  unfold bindingType
  split
  · rename_i v eq
    simp [read v eq]
  · rfl

/-- The tail reads the type of the receiver binding. On recursive
retry this is the declared parameter type after unpacking. -/
def Tail (n : Nat) (Φ : FnTyEnv) (a : Cx) (ρ : Ty) (x : SExpr) (τ : Ty) : Prop :=
  ∀ (Δ : TyEnv) (v : Var), Δ v = some ρ →
    ∃ b, tr n Φ Δ {a with self := some v} x = .ok ⟨τ,b⟩

theorem Tail.ordinary {a : Cx} {recv : Tm Φ Γ ρ} {p : Span}
    (term : Tail n Φ a (bindingType recv) x τ) : BodyTerm (n+1) a recv (.mk [] x p) τ := by
  unfold BodyTerm
  dsimp only
  split <;> simp only [block,Check.hasTryLet,List.any_nil,Bool.false_eq_true,↓reduceIte,trBlock.eq_def]
  · rename_i v eq
    exact term Γ v (bindingType.variable eq)
  · rename_i other
    rw [bindingType.exact (recv := recv) (fun v eq => (other v eq).elim)] at term
    exact term (Γ.extend (a.temp "receiver") ρ) (a.temp "receiver") (by simp [TyEnv.extend])

theorem Tail.retry {p : Span}
    (term : Tail n (Φ.extend key σ τ) {scope c key home with recs := [(key,σ,τ)]} σ x τ) :
    RetryTerm (n+1) Φ Γ c key home σ τ (.mk [] x p) := by
  let a := scope c key home
  let sv := a.temp "receiver"
  simp only [RetryTerm,RetryBlock,Check.hasTryLet,List.any_nil,Bool.false_eq_true,↓reduceIte,trBlock.eq_def]
  exact term ((Γ.extend (a.temp "args") σ).extend sv σ) sv (by simp [TyEnv.extend])

theorem installedCall (arg : Tm (Φ.extend key σ τ) Γ σ) :
    ∃ v, Tm.call key arg τ = .ok v := by
  have read : Φ.extend key σ τ key = some (σ,τ) := by simp [FnTyEnv.extend]
  unfold Tm.call
  split <;> rename_i eq <;> rw [read] at eq <;> cases eq
  simp [pure,Except.pure]

set_option maxHeartbeats 1600000 in
/-- The active predicate retries immediately. Its actual argument is
the translation under the extended environment, not the first term. -/
theorem retry {recv : Tm Φ Γ ρ}
    (item : c.st.fnDefs.get? key = some (fn,home))
    (sig : c.st.callables.get? key = some (.fn [t] r))
    (kind : fn.kind = .fn) (receiver : fn.selfParam.isSome = true) (empty : fn.params = [])
    (param : Front.lay c.st Front.layDepth t = some σ)
    (layout : Front.lay c.st Front.layDepth r = some τ)
    (localUnit : home = c.unit) (noneYet : c.recs = []) (active : c.active.contains key = true)
    (ret : (r == .nat) = false) (arg : (t == .nat) = false)
    (replay : ∃ v, tr (n+3) (Φ.extend key σ τ) Γ c x = .ok ⟨σ,v⟩)
    (term : RetryTerm n Φ Γ c key home σ τ fn.body) :
    ∃ b, inlineFn (n+4) Φ Γ c key (some ⟨ρ,recv⟩) (some x) [] = .ok ⟨τ,b⟩ := by
  subst home
  obtain ⟨v,read⟩ := replay
  obtain ⟨b,done⟩ := unpackReceiver term
  have mapped : [t].mapM c.lay = .ok [σ] := by
    rw [List.mapM_cons,Cx.lay,param]; rfl
  have result : c.lay r = .ok τ := by rw [Cx.lay,layout]; rfl
  have dest : [t].mapM natDest = .ok [false] := by rw [List.mapM_cons,natDest,arg]; rfl
  obtain ⟨self,has⟩ := Option.isSome_iff_exists.mp receiver
  have pureFn : (fn.kind == .action) = false := by rw [kind]; rfl
  have noLookup : List.lookup key ([] : List (String × Ty × Ty)) = none := rfl
  rw [inlineFn.eq_def]
  simp only [item,sig,pureFn,mapped,result,dest,has,empty,Option.isSome_some,Bool.true_and,
    bne_self_eq_false,Bool.false_and,noneYet,noLookup,active,Bool.false_eq_true,
    ↓reduceIte,natDest,ret,pure,Except.pure,Bind.bind,Except.bind,throw,throwThe,MonadExceptOf.throw,
    tryTranslation,retryError,List.any_cons,List.any_nil,id_eq,Bool.false_or,Front.tupTy,read,
    Functor.map,Except.map,List.drop_succ_cons,List.drop_zero,List.zip_nil_right,
    List.mapM_nil,List.length_nil,List.map_nil,Option.map_some]
  have packed : tupOf [σ] [⟨σ,v⟩] = .ok v := by
    simp only [tupOf,List.map_cons,List.map_nil,↓reduceDIte]
    rfl
  erw [packed]
  dsimp only
  rw [dite_eq_left (by rfl)]
  obtain ⟨u,ok⟩ := installedCall v
  simp only [scope,stacks,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,noneYet] at done
  erw [done,ok]
  exact ⟨_,rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr.GetterInline
