import Pipeline.Surface.Tr.Whole.Records.BodyRecordPayloads
import Pipeline.Surface.Tr.Whole.Records.BodyRecordOrdered

/-! F0019, #440. Value matches test constructors in declaration order.
Only a successful prefix can reach the next payload. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open Front (CTy)
open BodyStmt (Ready letEnv)
open Families.Matching (Constructor Cases sum Ordered)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {Φ : FnTyEnv} {Γ Δ : TyEnv} {c : Cx} {k : Nat} {xs : Arms}
  {τ : Ty} {cs tail : Cases} {t : CTy}

/-- The right-hand side of a sum match sees the remaining sum.
No payload variable or field let from the left branch escapes. -/
inductive ValueChain (c : Cx) (k : Nat) (xs : Arms) (Γ : TyEnv) (cs : Cases) :
    TyEnv → Cases → Prop where
  | start : ValueChain c k xs Γ cs Γ cs
  | next {env ctor p pair rest binds body}
      (prior : ValueChain c k xs Γ cs env ((ctor,p)::pair::rest))
      (hit : ctorArm ctor.1 (ctor.2.map c.patternField) k xs = .ok (binds,body)) :
      ValueChain c k xs Γ cs (env.extend (generated "m") (sum (pair::rest))) (pair::rest)

theorem ValueChain.member (path : ValueChain c k xs Γ cs Δ tail) :
    ∀ item ∈ tail, item ∈ cs := by
  induction path with
  | start => exact fun _ h => h
  | next _ _ ih => exact fun x h => ih x (List.mem_cons_of_mem _ h)

def ValueRefusal (c : Cx) (k : Nat) (xs : Arms) (Γ : TyEnv) (cs : Cases) (msg : String) : Prop :=
  ∃ env ctor p rest, ValueChain c k xs Γ cs env ((ctor,p)::rest) ∧
    ctorArm ctor.1 (ctor.2.map c.patternField) k xs = .error msg

private def payloadBranch (Φ : FnTyEnv) (c : Cx) (τ : Ty) (k : Nat) (xs : Arms)
    (env : TyEnv) (ctor : Constructor) (p : Ty) :
    E ((x : Var) × Tm Φ (env.extend x p) τ) := do
  let (binds, body) ← ctorArm ctor.1 (ctor.2.map c.patternField) k xs
  let ts ← ctor.2.mapM (c.lay ·.ty)
  let x := if binds.isEmpty then generated "ignore" else generated "p"
  let (ls, scope) := fieldLets (Φ := Φ) c ts x binds
  let b ← wrapLets ls (env.extend x p) fun Δ => trAt k Φ Δ scope τ body
  return ⟨x,b⟩

private theorem chainResult (path : ValueChain c k xs Γ cs Δ tail)
    (nonempty : tail ≠ []) (a : Tm Φ Δ (sum tail))
    (child : ∀ {env ctor p rest binds body},
      ValueChain c k xs Γ cs env ((ctor,p)::rest) →
      ctorArm ctor.1 (ctor.2.map c.patternField) k xs = .ok (binds,body) →
      ∃ v, payloadBranch Φ c τ k xs env ctor p = .ok v) :
    let run := matchChain (generated "m") (payloadBranch Φ c τ k xs) Δ tail a
    (∃ v, run = .ok v) ∨ ∃ msg, ValueRefusal c k xs Γ cs msg ∧ run = .error msg := by
  induction tail generalizing Δ with
  | nil => contradiction
  | cons pair rest ih =>
    obtain ⟨ctor,p⟩ := pair
    dsimp only
    cases probe : ctorArm ctor.1 (ctor.2.map c.patternField) k xs with
    | error msg =>
      right
      refine ⟨msg,⟨Δ,ctor,p,rest,path,probe⟩,?_⟩
      have declined : payloadBranch Φ c τ k xs Δ ctor p = .error msg := by
        rw [payloadBranch,probe]; rfl
      cases rest with
      | nil => rw [matchChain,declined]; rfl
      | cons pair rest => cases pair; rw [matchChain,declined]; rfl
    | ok pair =>
      obtain ⟨binds,body⟩ := pair
      obtain ⟨⟨x,b⟩,hit⟩ := child path probe
      cases rest with
      | nil => exact .inl ⟨Tm.letIn x a b,by rw [matchChain,hit]; rfl⟩
      | cons pair rest =>
        obtain ⟨next,q⟩ := pair
        let ty := sum ((next,q)::rest)
        let tmp := generated "m"
        have lookup : Δ.extend tmp ty tmp = some ty := by simp [TyEnv.extend]
        obtain ⟨v,read⟩ := BodyStmt.Guard.variableRead (Φ := Φ) lookup
        dsimp only at read
        rcases ih (.next path probe) (by simp) v with ⟨r,done⟩ | ⟨msg,declined,fail⟩
        · left
          refine ⟨Tm.matchSum a x b tmp r,?_⟩
          rw [matchChain,hit]
          simp only [Bind.bind,Except.bind]
          erw [read]
          dsimp only
          erw [done]
          rfl
        · right
          refine ⟨msg,declined,?_⟩
          rw [matchChain,hit]
          simp only [Bind.bind,Except.bind]
          erw [read]
          dsimp only
          erw [fail]

private theorem mapLength {α β : Type} {f : α → E β} {as : List α} {bs : List β}
    (ok : as.mapM f = .ok bs) : as.length = bs.length := by
  induction as generalizing bs with
  | nil => cases ok; rfl
  | cons a as ih =>
    rw [List.mapM_cons] at ok
    cases head : f a <;> rw [head] at ok <;> try contradiction
    cases tail : as.mapM f <;> rw [tail] at ok <;> try contradiction
    cases ok
    exact congrArg Nat.succ (ih tail)

theorem valuePayloadCount {ctors : List Constructor} {pts : List Ty}
    (names : c.ctorInfo t = .ok ctors) (types : c.payloadTys t = .ok pts) :
    ctors.length = pts.length := by
  have rows : c.ctors t = .ok (ctors.map fun ctor => ctor.2.map (·.ty)) := by
    cases t <;> try contradiction
    case option => cases names; rfl
    case def_ id =>
      simp only [Cx.ctorInfo] at names
      simp only [Cx.ctors]
      cases site : c.st.types[id]? <;> rw [site] at names <;> try contradiction
      rename_i item
      obtain ⟨name,kind⟩ := item
      cases kind <;> try contradiction
      cases names
      simp [List.map_map,Function.comp_def,pure,Except.pure]
  simp only [Cx.payloadTys,rows,Bind.bind,Except.bind] at types
  simpa only [List.length_map] using mapLength types

/-- Zipping the two tables preserves the full sum and the field
layouts for every visited payload, including empty payloads. -/
theorem valuePayloads {ctors : List Constructor} {σ : Ty}
    (clear : c.st.opaqueTys = []) (names : c.ctorInfo t = .ok ctors)
    (layout : Front.lay c.st Front.layDepth t = some σ) :
    ∃ pts, c.payloadTys t = .ok pts ∧ ctors.length = pts.length ∧
      σ = sum (ctors.zip pts) ∧
      ∀ ctor p, (ctor,p) ∈ ctors.zip pts → ∃ ts,
        ctor.2.mapM (c.lay ·.ty) = .ok ts ∧ p = Front.payloadTy ts ∧
        BodyStmt.Guard.Layouts c (ctor.2.map (·.ty)) ts := by
  obtain ⟨pts,rfl,types,slots⟩ := flatLayouts clear names layout
  have len := valuePayloadCount names types
  refine ⟨pts,types,len,?_,?_⟩
  · rw [sum,List.map_snd_zip (Nat.le_of_eq len.symm)]
  intro ctor p mem
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨left,right⟩ := List.getElem?_zip_eq_some.mp hit
  obtain ⟨ts,mapped,slot,layouts⟩ := slots ctor i (List.mk_mem_zipIdx_iff_getElem?.mpr left)
  exact ⟨ts,mapped,Option.some.inj (right.symm.trans slot),layouts⟩

variable {st b z after : St} {rs : BodyLimits.RequestRoots st} {d pathFuel : Nat}
  {e : SExpr} {s : Span} {want : Option CTy} {raw result : V} {σ : Ty}

/-- Only the first two cases retry without a pattern probe.
A failed probe keeps the original message, including fuel errors. -/
inductive ValueRetry (c : Cx) (k : Nat) (xs : Arms) (Γ : TyEnv) (cs : Cases)
    (t : CTy) : String → Prop where
  | binder (ordered : flatNames c t xs = false) :
      ValueRetry c k xs Γ cs t "translator: pattern requires ordered matching"
  | empty (known : flatNames c t xs = true) (noCases : cs = []) :
      ValueRetry c k xs Γ cs t "translator: a match on a type without constructors"
  | declined {msg} (known : flatNames c t xs = true) (failure : ValueRefusal c k xs Γ cs msg) :
      ValueRetry c k xs Γ cs t msg

def PayloadChildren (Φ : FnTyEnv) (st : St) (d : Nat) (b : St) (e : SExpr) (xs : Arms)
    (want : Option CTy) (t : CTy) (τ : Ty) (c : Cx) (k : Nat) (Γ : TyEnv) (cs : Cases) : Prop :=
  flatNames c t xs = true → ∀ env ctor p rest binds body pat pos fuel ts,
      ValueChain c k xs Γ cs env ((ctor,p)::rest) →
      ctorArm ctor.1 (ctor.2.map c.patternField) k xs = .ok (binds,body) →
      ValueBranch st d b e xs want t τ (.mk pat body pos) → CheckedHead d t pat →
      (∀ ps sp, pat ≠ Pattern.mk (.or ps) sp) →
      fuel ≤ k → patBinds ctor.1 (ctor.2.map c.patternField) fuel pat = some (.ok binds) →
      ctor.2.mapM (c.lay ·.ty) = .ok ts → p = Front.payloadTy ts →
      BodyStmt.Guard.Layouts c (ctor.2.map (·.ty)) ts →
      let x := if binds.isEmpty then generated "ignore" else generated "p"
      let pair := fieldLets (Φ := Φ) c ts x binds
      ∃ v, trAt k Φ (letEnv pair.1 (env.extend x p)) pair.2 τ body = .ok v

/-- A successful probe runs the branch in the context returned by
fieldLets. A refusal never visits a later constructor. -/
theorem valueChainResult {caller : Cx} (a : Tm Φ Γ (sum cs))
    (visit : Visit rs (d+1) b (.mk (.match_ e xs) s) want raw z result after pathFuel Γ caller τ)
    (recorded : ∀ {v u}, (Check.exprAt d e none).run b = .ok (v,u) → v.ty = t)
    (slots : ∀ ctor p, (ctor,p) ∈ cs → ∃ ts,
      ctor.2.mapM (c.lay ·.ty) = .ok ts ∧ p = Front.payloadTy ts ∧
      BodyStmt.Guard.Layouts c (ctor.2.map (·.ty)) ts)
    (child : PayloadChildren Φ st d b e xs want t τ c k Γ cs) :
    let run := trArms (k+1) Φ Γ c t τ (generated "m") (generated "p") xs cs a
    (∃ v, run = .ok v) ∨ ∃ msg, ValueRetry c k xs Γ cs t msg ∧ run = .error msg := by
  dsimp only
  rw [trArms]
  cases known : flatNames c t xs with
  | false => exact .inr ⟨_,.binder known,rfl⟩
  | true =>
    by_cases empty : cs = []
    · subst cs
      exact .inr ⟨_,.empty known rfl,by simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,matchChain]; rfl⟩
    have one : ∀ {env ctor p rest binds body},
        ValueChain c k xs Γ cs env ((ctor,p)::rest) →
        ctorArm ctor.1 (ctor.2.map c.patternField) k xs = .ok (binds,body) →
        ∃ v, payloadBranch Φ c τ k xs env ctor p = .ok v := by
      intro env ctor p rest binds body path hit
      obtain ⟨ts,mapped,slot,layouts⟩ := slots ctor p (path.member _ (.head _))
      obtain ⟨pat,pos,fuel,le,origin,checked,single,chosen⟩ := valueSelected visit recorded hit
      have bodyHit := child known env ctor p rest binds body pat pos fuel ts path hit
        origin checked single le chosen mapped slot layouts
      have ready :
          let x := if binds.isEmpty then generated "ignore" else generated "p"
          Ready (fieldLets (Φ := Φ) c ts x binds).1 (env.extend x p) := by
        rw [slot]
        cases h : binds.isEmpty
        · exact payloadReady single chosen layouts "p"
        · exact payloadReady single chosen layouts "ignore"
      obtain ⟨v,done⟩ := BodyStmt.wrapValue (body := fun Δ =>
        trAt k Φ Δ (fieldLets (Φ := Φ) c ts
          (if binds.isEmpty then generated "ignore" else generated "p") binds).2 τ body)
        ready bodyHit
      refine ⟨⟨_,v⟩,?_⟩
      simp only [payloadBranch,hit,mapped,Bind.bind,Except.bind,done] <;> rfl
    rcases chainResult .start empty a one with ok | ⟨msg,refused,fail⟩
    · exact .inl ok
    · exact .inr ⟨msg,.declined known refused,fail⟩

theorem QueueAt.budget {n : Nat} {queue : Arms} {v : Open Φ σ}
    (path : QueueAt c t v n xs k queue) : k ≤ n := by
  induction path with
  | start => exact Nat.le_refl _
  | next _ _ _ _ ih | expand _ ih => exact Nat.le_trans (Nat.le_succ _) ih

/-- For the visited prefix the pattern plan and the child must
use the same test, let order and output context. -/
structure OrderedInput (Φ : FnTyEnv) (st : St) (d : Nat) (b : St) (e : SExpr) (xs : Arms)
    (want : Option CTy) (t : CTy) (τ σ : Ty) (c : Cx) (n : Nat) (Γ : TyEnv) : Prop where
  room : ∀ {k queue}, QueueAt c.deeper t (fun _ => varAt (Φ := Φ) (c.temp "ms") σ)
    n xs k queue → 0 < k
  branch : ∀ {k p body pos rest},
    QueueAt c.deeper t (fun _ => varAt (Φ := Φ) (c.temp "ms") σ)
      n xs (k+1) (.mk p body pos :: rest) →
    k < n → (∀ ps sp, p ≠ Pattern.mk (.or ps) sp) →
    ValueBranch st d b e xs want t τ (.mk p body pos) → CheckedHead d t p →
    let env := Γ.extend (c.temp "ms") σ
    ∃ r : PRes Φ,
      matchPat .testing k c.deeper p t σ (fun _ => varAt (c.temp "ms") σ) = .ok r ∧
      Ready r.lets env ∧ (∃ test, r.cond env = .ok test) ∧
      ∃ a, trAt k Φ (letEnv r.lets env) r.cx τ body = .ok a

theorem OrderedInput.ordered {caller : Cx}
    (visit : Visit rs (d+1) b (.mk (.match_ e xs) s) want raw z result after pathFuel Γ caller τ)
    (recorded : ∀ {v u}, (Check.exprAt d e none).run b = .ok (v,u) → v.ty = t)
    (input : OrderedInput Φ st d b e xs want t τ σ c k Γ) :
    ∃ a, Ordered c.deeper t (fun _ => varAt (Φ := Φ) (c.temp "ms") σ)
      (Γ.extend (c.temp "ms") σ) τ k xs a := by
  refine orderedValues visit recorded input.room ?_ ?_
  · intro j p body pos rest path single source checked
    obtain ⟨r,hit,ready,test,_⟩ := input.branch path path.budget single source checked
    exact ⟨r,hit,ready,test⟩
  · intro j p body pos rest r path single source hit _
    obtain ⟨q,matched,_,_,child⟩ := input.branch path path.budget single source source.checked
    rw [hit] at matched
    cases matched
    exact child

/-- A marked non-variant still takes the ordered path at the caller's
temporary name. The visit remains in the original checker context. -/
theorem sequentialValue {a : Tm Φ Γ σ} {caller : Cx} {mark fee}
    (visit : Visit rs (d+1) b (.mk (.match_ e xs) s) want raw z result after pathFuel Γ caller τ)
    (recorded : ∀ {v u}, (Check.exprAt d e none).run b = .ok (v,u) → v.ty = t)
    (entry : ValueEntry caller s mark fee) (context : c = {caller with met := mark})
    (target : c.tyAt s = .ok τ)
    (read : c.checkTy e.sp = .ok t) (child : tr k Φ Γ c e = .ok ⟨σ,a⟩)
    (refused : c.ctorInfo t = .error "translator: not a variant")
    (input : OrderedInput Φ st d b e xs want t τ σ c k Γ) :
    ∃ v, tr (k+1) Φ Γ c (.mk (.match_ e xs) s) = .ok ⟨τ,v⟩ := by
  obtain ⟨v,ordered⟩ := input.ordered visit recorded
  cases entry with
  | plain absent =>
    have plain : c.wantAtRec c.unit s = none := by rw [context]; exact absent
    exact ⟨_,Families.Matching.sequential plain target read child refused (by decide) ordered⟩
  | @marked dst hit =>
    have marked : (c.met != some (c.unit,s.lo,s.hi)) = false := by simp [context]
    have found : c.wantAtRec c.unit s = some dst := by rw [context]; exact hit
    refine ⟨Tm.letIn (c.temp "ms") a v,?_⟩
    rw [tr,found]
    simp only [marked,Bool.false_eq_true,↓reduceIte,target,read,child,refused,
      Bind.bind,Except.bind,tryTranslation,ordered.sound]
    rfl

/-- The scrutinee is evaluated before either strategy. Flat success
uses one less unit of fuel for every payload. Only a completed refusal
can restart the original queue at the larger budget. -/
theorem flatValueDispatch {ctors : List Constructor} {caller : Cx} {mark fee}
    (visit : Visit rs (d+1) b (.mk (.match_ e xs) s) want raw z result after pathFuel Γ caller τ)
    (recorded : ∀ {v u}, (Check.exprAt d e none).run b = .ok (v,u) → v.ty = t)
    (entry : ValueEntry caller s mark fee) (context : c = {caller with met := mark})
    (target : c.tyAt s = .ok τ)
    (read : c.checkTy e.sp = .ok t) (layout : Front.lay c.st Front.layDepth t = some σ)
    (child : ∃ a : Tm Φ Γ σ, tr (k+1) Φ Γ c e = .ok ⟨σ,a⟩)
    (names : c.ctorInfo t = .ok ctors)
    (branches : ∀ pts, c.payloadTys t = .ok pts →
      PayloadChildren Φ st d b e xs want t τ c k Γ (ctors.zip pts))
    (paid : ∀ pts, c.payloadTys t = .ok pts → flatNames c t xs = true →
      ∀ msg, ValueRefusal c k xs Γ (ctors.zip pts) msg → msg ≠ exhausted)
    (retry : ∀ pts, c.payloadTys t = .ok pts → ∀ msg, ValueRetry c k xs Γ (ctors.zip pts) t msg →
      OrderedInput Φ st d b e xs want t τ σ c (k+1) Γ) :
    ∃ v, tr (k+2) Φ Γ c (.mk (.match_ e xs) s) = .ok ⟨τ,v⟩ := by
  obtain ⟨g,model,hc⟩ := visit.checked
  obtain ⟨history⟩ := BodyHistory.checkedHistory hc
  have clear := BodyHistory.Pass.noOpaque history
  rw [← visit.finalState] at clear
  have state : c.st = caller.st := by rw [context]
  rw [← state] at clear
  have skip : ∀ dst, c.wantAtRec c.unit s = some dst →
      (c.met != some (c.unit,s.lo,s.hi)) = false := by
    intro dst hit
    cases entry with
    | plain absent =>
      rw [context] at hit
      change caller.wantAtRec caller.unit s = some dst at hit
      rw [absent] at hit
      contradiction
    | marked => simp [context]
  obtain ⟨pts,types,len,rfl,slots⟩ := valuePayloads clear names layout
  obtain ⟨a,term⟩ := child
  rcases valueChainResult a visit recorded slots (branches pts types) with
    ⟨v,hit⟩ | ⟨msg,reason,failed⟩
  · refine ⟨v,?_⟩
    rw [tr]
    split
    case' h_1 dst found => simp only [skip dst found,Bool.false_eq_true,↓reduceIte]
    all_goals
      simp only [target,read,term,names,types,Bind.bind,Except.bind,len,bne_self_eq_false,
        Bool.false_eq_true,↓reduceIte,STm.at,Tm.at?,sum,dite_eq_left rfl,pure,Except.pure,Tm.cast]
      erw [hit]
      rfl
  have finished : msg ≠ exhausted := by
    cases reason with
    | binder | empty => decide
    | declined known refusal => exact paid pts types known _ refusal
  obtain ⟨v,ordered⟩ := (retry pts types msg reason).ordered visit recorded
  cases found : c.wantAtRec c.unit s with
  | none => exact ⟨_,Families.Matching.retry found target read names types len term failed finished ordered⟩
  | some dst =>
    refine ⟨Tm.letIn (c.temp "ms") a v,?_⟩
    rw [tr,found]
    simp only [skip dst found,target,read,term,names,types,Bind.bind,Except.bind,len,bne_self_eq_false,
      Bool.false_eq_true,↓reduceIte,STm.at,Tm.at?,sum,dite_eq_left rfl,pure,Except.pure,Tm.cast]
    erw [failed]
    simp only [tryTranslation,finished,↓reduceIte]
    erw [ordered.sound]

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
