import Pipeline.Surface.Tr.Whole.Records.BodyLimits
import Pipeline.Surface.Tr.Families.Records
import Pipeline.Surface.Tr.Families.Flat
import Pipeline.Surface.Tr.Model

/-! F0019, #440. Records and pattern matching, first checkpoint.
The named lemmas are independent of the unfinished examples below. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open Pipeline.Surface.Front (CTy)

variable {st : St} {rs : BodyLimits.RequestRoots st}
  {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {τ σ : Ty}
  {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
  {d k : Nat} {sp : Span} {before after : St} {want : Option CTy} {v : V}

-- Local projection of BodyStmt at 4f61c23e until the shared #440 trace lands.
/-- The checker exposes the most recent binding at every spelling. A graph
can read a checker slot or shadow it with an ordinary source binding. -/
structure Scope (b : St) (Γ : TyEnv) (c : Cx) : Prop where
  receiver : b.body.hasSelf = true → ∃ x τ, c.self = some x ∧
    Front.lay c.st Front.layDepth b.body.selfTy = some τ ∧ Γ x = some τ
  visible : ∀ name t info,
    (b.body.scopes.findSome? fun sc => sc.lookup name) = some (t,info) →
    ∃ x τ, (c.locals.lookup name = some x ∨
      (c.locals.lookup name = none ∧ name = "self" ∧ c.self = some x)) ∧
      Front.lay c.st Front.layDepth t = some τ ∧ Γ x = some τ
/- Until the shared trace lands, project the pre-block state from the
same resolved input as Check.run. On a successful run there are no
collected errors. Stop at the requested key, retaining all prior writes. -/
private def recordingStart (st : St) : St :=
  { units := st.units, model := st.model, plain := st.plain, record := true }

/-- The common part of defineCallable and defineMono before block entry. -/
private def install (key : String) (f : SFn) (owner : Option Check.Ty)
    (mono synthetic : Bool) : Check.M St := do
  let (params,ctx) ← match (← get).callables.get? key with
    | some (.fn ps _) => pure (ps,Check.Ctx.fn)
    | some (.action ps _) => pure (ps,Check.Ctx.action)
    | _ => Check.err f.span "missing callable"
  let mut b : Check.Body := { ctx, owner }
  let mut types := params
  if f.selfParam.isSome then
    let t :: rest := types | Check.err f.span "missing receiver"
    b := { b with hasSelf := true, selfTy := t, scopes := [[("self",t,.none)]] }
    types := rest
  for (.mk n pt _,t) in f.params.zip types do
    b := { b with scopes := [(n.text,t,Check.Opaque.ofType pt) :: b.scopes.head!] }
  let s ← get
  return { s with within := some key, synthetic, inMono := mono, selfTy? := owner, body := b }

private def pendingEntry (key : String) : Check.M (Option St) := do
  for _ in [0:checkDepth] do
    let mb :: rest := (← get).pending | return none
    modify fun s => { s with pending := rest }
    if mb.key == key then
      return some (← Check.inUnit mb.unit (Check.withSubst mb.subst
        (install key mb.item (some mb.owner) true (Check.lawCopy none mb.item))))
    Check.inUnit mb.unit (Check.withSubst mb.subst (Check.defineMono mb))
  Check.err default "pending entry beyond checkDepth"

private def recordedEntry (key : String) : Check.M St := do
  Check.declareTypes
  Check.declareConsts false
  Check.checkGivens
  Check.defineTypes
  Check.declareCallables
  Check.declareDerived
  Check.declareSpecs
  let _ ← Check.defineConsts
  for u in List.range (← get).units.size do
    for (owner,iface,f) in ← Check.inUnit u Check.fnItems do
      if (← Check.inUnit u (Check.callableKey owner f iface)) == key then
        return ← Check.inUnit u do
          install key f (← owner.mapM Check.namedType) false (Check.lawCopy owner f)
      Check.inUnit u (Check.defineCallable owner iface f)
  if let some b ← pendingEntry key then return b
  let _ ← Check.inUnit 0 (Check.lowerModel false)
  let some b ← pendingEntry key | Check.err default "missing recorded entry"
  return b

/-- The equality covers the entire St, including scopes, substitutions,
receiver and recording history. Deriving this projection by inversion of
the committed run is the shared trace obligation. -/
structure CommittedEntry (st : St) (key : String) (start : St) : Prop where
  recorded : ∃ info final, (Check.run false).run (recordingStart st) = .ok (info,final) ∧
    st = { final with effects := st.effects }
  atEntry : ((recordedEntry key).run (recordingStart st)).map Prod.fst = .ok start
/-- At a request root the checker enters a scope before the first statement.
Keep the actual predicate occurrence, including its BooleanAt witness. -/
structure Entry (rs : BodyLimits.RequestRoots st) (step : Bool) (r : BodyLimits.Root)
    (b : St) (c : Cx) : Prop where
  requested : if step then
      (r = rs.initial ∧ st.callables.get? r.key = some (.action [] rs.state) ∧
        c = Cx.forCall st r.unit r.key r.fn.name.text) ∨
      (r = rs.next ∧ st.callables.get? r.key = some (.action [rs.state] rs.state) ∧
        c = (Cx.forCall st r.unit r.key r.fn.name.text).bindState r.fn)
    else (∃ i : Nat, ∃ p, rs.tests[i]? = some p ∧ r = p.val) ∧
      c = (Cx.forCall st r.unit r.key r.fn.name.text).bindState r.fn
  installed : st.fnDefs.get? r.key = some (r.fn,r.unit)
  block : ∃ start finish : St,
    CommittedEntry st r.key start ∧
    start.cur = r.unit ∧ start.within = some r.key ∧
    start.body.hasSelf = r.fn.selfParam.isSome ∧
    (start.body.hasSelf = true → start.body.selfTy = rs.state) ∧
    Check.enter.run start = .ok ((),b) ∧
    (if step then (Check.stepBlock r.fn.body rs.state).run start = .ok ((),finish)
     else ∃ result, (Check.block r.fn.body (some .bool)).run start = .ok (result,finish) ∧
       result.ty = .bool)

/-- Pattern lets are evaluated in order. The final environment, including
the temporary, is the one in which the suffix must be proved. -/
def letEnv : List (PLet Φ) → TyEnv → TyEnv
  | [], Δ => Δ
  | l :: ls, Δ => letEnv ls (Δ.extend l.x l.ty)

def Ready : List (PLet Φ) → TyEnv → Prop
  | [], _ => True
  | l :: ls, Δ => (∃ t, l.v Δ = .ok t) ∧ Ready ls (Δ.extend l.x l.ty)

theorem wrapValue {ls : List (PLet Φ)} {τ : Ty} {body : Open Φ τ}
    (ready : Ready ls Γ) (child : ∃ t, body (letEnv ls Γ) = .ok t) :
    ∃ t, wrapLets ls Γ body = .ok t := by
  induction ls generalizing Γ with
  | nil => exact child
  | cons l ls ih =>
    obtain ⟨⟨u,val⟩,rest⟩ := ready
    obtain ⟨v,done⟩ := ih rest child
    rw [wrapLets,val,done]
    exact ⟨_,rfl⟩

theorem wrapAction {ls : List (PLet Φ)} {body : (Δ : TyEnv) → E (F Δ)}
    (ready : Ready ls Γ) (child : ∃ a, body (letEnv ls Γ) = .ok a) :
    ∃ a, wrapLetsA alg ls Γ body = .ok a := by
  induction ls generalizing Γ with
  | nil => exact child
  | cons l ls ih =>
    obtain ⟨⟨u,val⟩,rest⟩ := ready
    obtain ⟨v,done⟩ := ih rest child
    rw [wrapLetsA,val,done]
    exact ⟨_,rfl⟩


/-- The checker and translator both have an empty product, with no child reads. -/
theorem emptyTuple (run : (Check.exprBodyAt (d+1) (.mk (.tuple []) sp) want).run before =
    .ok (v,after)) (plain : cx.wantAtRec cx.unit sp = none) :
    before = after ∧ v.ty = .tuple [] ∧
    ∃ t, tr (k+2) Φ Γ cx (.mk (.tuple []) sp) = .ok ⟨Front.tupTy [],t⟩ := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  change Except.ok (ε := Check.Diag)
    (({ ty := .tuple [], plain := .pack [] } : V),before) = .ok (v,after) at run
  cases run
  refine ⟨rfl,rfl,Tm.tup [] [] rfl,?_⟩
  rw [tr,plain]
  simp only [trList]
  rfl

theorem tupleCons {e : SExpr} {es : List SExpr} {a : STm Φ Γ} {xs : List (STm Φ Γ)}
    (first : tr k Φ Γ cx e = .ok a) (rest : trList k Φ Γ cx es = .ok xs) :
    trList (k+1) Φ Γ cx (e::es) = .ok (a::xs) := by
  rw [trList,first,rest]
  rfl

theorem emptyRecord {id : Nat} {name : String}
    (layout : Families.Records.Layout cx sp id name [] [])
    (p : _root_.Surface.Path) (args : List TypeExpr) :
    ∃ t, tr (k+2) Φ Γ cx (.mk (.struct p args [] none) sp) = .ok ⟨Front.tupTy [],t⟩ :=
  ⟨_,Families.Records.construct layout .nil p args⟩

set_option maxHeartbeats 1500000 in
/-- A nullary variant may have siblings with nonempty payloads. -/
theorem nullaryAt {ts : List Ty} {i : Nat} (slot : ts[i]? = some .bool) :
    ∃ t : Tm Φ Γ (Front.sumTy ts), nullary ts i = .ok t := by
  unfold nullary
  induction ts generalizing i with
  | nil => simp at slot
  | cons a ts ih =>
    cases ts with
    | nil =>
      cases i with
      | zero =>
        have eq : a = .bool := by simpa using slot
        subst a
        exact ⟨Tm.boolLit false,rfl⟩
      | succ i => simp at slot
    | cons b ts =>
      cases i with
      | zero =>
        have eq : a = .bool := by simpa using slot
        subst a
        exact ⟨Tm.inl (Front.sumTy (b::ts)) (Tm.boolLit false),rfl⟩
      | succ i =>
        have tail : (b::ts)[i]? = some .bool := by simpa using slot
        obtain ⟨t,run⟩ := ih tail
        let liftRight : E (Tm Φ Γ (Front.sumTy (b::ts))) →
            E (Tm Φ Γ (Front.sumTy (a::b::ts))) :=
          fun child => do return Tm.inr a (← child)
        exact ⟨Tm.inr a t,congrArg liftRight run⟩

theorem constructorPath {c : CTy} {ts : List Ty} {i : Nat} {s : Span}
    (recorded : cx.res s = .ok (.ctor c i))
    (payloads : cx.payloadTys c = .ok ts) (slot : ts[i]? = some .bool) :
    ∃ t, trPath (k+1) Φ Γ cx s sp = .ok ⟨Front.sumTy ts,t⟩ := by
  obtain ⟨t,hit⟩ := nullaryAt (Φ := Φ) (Γ := Γ) slot
  refine ⟨t,?_⟩
  rw [trPath,recorded]
  simp only [Bind.bind,Except.bind,payloads,hit]
  rfl

theorem component {e : SExpr} {is : Span} {cs : List CTy} {ts : List Ty} {i : Nat}
    {u : Tm Φ Γ (Front.tupTy ts)} {a : STm Φ Γ}
    (plain : cx.wantAtRec cx.unit sp = none) (read : cx.checkTy e.sp = .ok (.tuple cs))
    (layout : cs.mapM cx.lay = .ok ts) (child : trAt k Φ Γ cx (Front.tupTy ts) e = .ok u)
    (slot : Tm.field ts i u = .ok a) :
    tr (k+1) Φ Γ cx (.mk (.component e i is) sp) = .ok a := by
  rw [tr,plain]
  simp only [Bind.bind,Except.bind,read,layout,child,slot]

theorem storedField {e : SExpr} {f : Ident} {c : CTy} {fs : List Check.Field}
    {ts : List Ty} {i : Nat} {u : Tm Φ Γ (Front.tupTy ts)} {a : STm Φ Γ}
    (plain : cx.wantAtRec cx.unit sp = none) (read : cx.checkTy e.sp = .ok c)
    (ordinary : readsHandler cx c = .ok ()) (decl : cx.structFields c = .ok fs)
    (layout : fs.mapM (cx.lay ·.ty) = .ok ts)
    (index : fs.findIdx? (·.name == f.text) = some i)
    (child : trAt k Φ Γ cx (Front.tupTy ts) e = .ok u) (slot : Tm.field ts i u = .ok a) :
    tr (k+1) Φ Γ cx (.mk (.field e f) sp) = .ok a := by
  rw [tr,plain]
  simp only [Bind.bind,Except.bind,read,ordinary,decl,layout,index,child,slot]

/-- Both bound expressions are translated in the retained recording owner. -/
theorem boundChild {key : String} {e : SExpr} {u : Nat} {adjust : Bool} {a : Tm Φ Γ .int}
    (recorded : cx.st.boundExprs.get? key = some (e,u,adjust))
    (child : trAt k Φ Γ { cx with
      unit := u, key := cx.st.boundOwner key, locals := [], self := none } .int e = .ok a) :
    trBound (k+1) Φ Γ cx key = .ok (a,adjust) := by
  rw [trBound]
  simp only [recorded,child,Bind.bind,Except.bind] <;> rfl

theorem rangeField {main : Nat} {lo hi : String} {x : SOpen Φ}
    {l h a : Tm Φ Γ .int} {excl : Bool}
    (lower : trBound 1000 Φ Γ cx lo = .ok (l,false))
    (upper : trBound 1000 Φ Γ cx hi = .ok (h,excl))
    (field : x Γ = .ok ⟨.int,a⟩) :
    ∃ p, tyOk cx main (k+1) (.range lo hi) x = .ok (some p) ∧
      p Γ = .ok (Tm.mem a (Tm.rangeSet (if excl then exclBounds l h else (l,h)).1
        (if excl then exclBounds l h else (l,h)).2)) := by
  let p : Open Φ .bool := fun Δ => do
    let (left,_) ← trBound 1000 Φ Δ cx lo
    let (right,adj) ← trBound 1000 Φ Δ cx hi
    let (left,right) := if adj then exclBounds left right else (left,right)
    return Tm.mem (← (← x Δ).at .int "an integer") (Tm.rangeSet left right)
  refine ⟨p,by rw [tyOk]; rfl,?_⟩
  unfold p
  rw [lower,upper,field]
  simp only [Bind.bind,Except.bind] <;>
    cases (if excl then exclBounds l h else (l,h)) <;> rfl

abbrev Arms := List _root_.Surface.Arm

/-- Translation of a checked pattern must yield usable lets, not just a
condition. The arm sees exactly the result of those lets. -/
def Matched (Γ : TyEnv) (c : Cx) (n : Nat) (p : Pattern) (t : CTy)
    (u : Open Φ σ) : Prop :=
  ∃ r, matchPat n c p t σ u = .ok r ∧ Ready r.lets Γ ∧ ∃ a, r.cond Γ = .ok a

variable {u : Open Φ σ} {t : CTy} {p : Pattern} {arms : Arms}

theorem wildcard : Matched Γ cx (k+1) (.mk .wild sp) t u := by
  refine ⟨⟨trueO,true,[],cx⟩,?_,True.intro,Tm.boolLit true,rfl⟩
  rw [matchPat]
  rfl

theorem namePattern {x : Ident} {s : Span}
    (free : ctorOf cx t ⟨[x],s⟩ = .ok none) (read : ∃ a, u Γ = .ok a) :
    Matched Γ cx (k+1) (.mk (.path ⟨[x],s⟩) sp) t u := by
  refine ⟨⟨trueO,true,[⟨cx.name x.text,σ,u⟩],cx.bind x.text⟩,?_,
    ⟨read,True.intro⟩,Tm.boolLit true,rfl⟩
  rw [matchPat]
  simp only [free]
  rfl

theorem boolPattern {input : Open Φ .bool} {x : Tm Φ Γ .bool}
    (read : input Γ = .ok x) (b : Bool) :
    Matched Γ cx (k+1) (.mk (.bool b) sp) t input := by
  let test : Open Φ .bool := fun Δ => do
    return Tm.eq (← (← input Δ).at? .bool "a boolean") (Tm.boolLit b)
  refine ⟨⟨test,false,[],cx⟩,?_,True.intro,Tm.eq x (Tm.boolLit b),?_⟩
  · rw [matchPat]; rfl
  · change test Γ = _
    unfold test
    rw [read]
    rfl

theorem intPattern {input : Open Φ .int} {x : Tm Φ Γ .int}
    (read : input Γ = .ok x) (i : Int) :
    Matched Γ cx (k+1) (.mk (.int i) sp) t input := by
  let test : Open Φ .bool := fun Δ => do
    return Tm.eq (← (← input Δ).at? .int "an integer") (Tm.intLit i)
  refine ⟨⟨test,false,[],cx⟩,?_,True.intro,Tm.eq x (Tm.intLit i),?_⟩
  · rw [matchPat]; rfl; simp
  · change test Γ = _
    unfold test
    rw [read]
    rfl

theorem fixedPattern {s w} {input : Open Φ (.bv s w)} {x : Tm Φ Γ (.bv s w)}
    (read : input Γ = .ok x) (i : Int) :
    Matched Γ cx (k+1) (.mk (.int i) sp) t input := by
  let test : Open Φ .bool := fun Δ => do
    return Tm.eq (← (← input Δ).at? (.bv s w) "a fixed-width integer") (Tm.bvLit s w i)
  refine ⟨⟨test,false,[],cx⟩,?_,True.intro,Tm.eq x (Tm.bvLit s w i),?_⟩
  · rw [matchPat]; rfl
  · change test Γ = _
    unfold test
    simp only [read,Bind.bind,Except.bind,Tm.at?,dite_eq_left rfl,pure,Except.pure] <;> rfl

theorem noFields {ts : List Ty} {input : Open Φ (Front.tupTy ts)} (r : PRes Φ) :
    subPats (k+1) cx ts input [] r = .ok r := by
  rw [subPats]; rfl

theorem binderWild :
    bindPat (Φ := Φ) k cx (.mk .wild sp) t σ = .ok (cx.name "_",[],cx.bind "_") := rfl

theorem binderName (x : Ident) (s : Span) :
    bindPat (Φ := Φ) k cx (.mk (.path ⟨[x],s⟩) sp) t σ =
      .ok (cx.name x.text,[],cx.bind x.text) := rfl

theorem valueEnd :
    trArmsSeq (k+1) Φ Γ cx τ t σ u [] =
      .ok (Tm.mapIdx (Tm.mapEmpty .bool τ) (Tm.boolLit false)) := by
  rw [trArmsSeq]; rfl

theorem actionEnd :
    trArmsSeqA (k+1) Φ Γ cx F alg out t σ u [] =
      .ok (alg.req (Tm.unreachable .bool) (alg.any [])) := by
  rw [trArmsSeqA]; rfl

/-- Action analogue of Families.Matching.Ordered. The body is translated
in r.cx and only the failure branch goes back to the outer scope. -/
theorem actionCons {r : PRes Φ} {body : SExpr} {a : Tm Φ Γ .bool}
    (single : ∀ ps s, p ≠ Pattern.mk (.or ps) s)
    (pattern : matchPat k cx p t σ u = .ok r)
    (ready : Ready r.lets Γ)
    (child : ∃ b, trA k Φ (letEnv r.lets Γ) r.cx F alg out body = .ok b)
    (test : r.cond Γ = .ok a)
    (later : r.isTrue = false → ∃ b, trArmsSeqA k Φ Γ cx F alg out t σ u arms = .ok b) :
    ∃ b, trArmsSeqA (k+1) Φ Γ cx F alg out t σ u (.mk p body sp :: arms) = .ok b := by
  obtain ⟨b,done⟩ := wrapAction (alg := alg)
    (body := fun Δ => trA k Φ Δ r.cx F alg out body) ready child
  rw [trArmsSeqA]
  · cases yes : r.isTrue with
    | true =>
      simp only [pattern,Bind.bind,Except.bind,done,yes,↓reduceIte]
      exact ⟨b,rfl⟩
    | false =>
      obtain ⟨tail,rest⟩ := later yes
      simp only [pattern,Bind.bind,Except.bind,done,yes,Bool.false_eq_true,↓reduceIte,test,rest]
      exact ⟨_,rfl⟩
  · exact single

theorem guardPattern {r : PRes Φ} {e tail : SExpr} {ss : List SStmt}
    {a : Tm Φ Γ σ} {cond : Tm Φ (Γ.extend (cx.temp "l") σ) .bool}
    (read : cx.checkTy e.sp = .ok t) (rhs : tr k Φ Γ cx e = .ok ⟨σ,a⟩)
    (pat : matchPat (Φ := Φ) k cx.deeper p t σ (fun _ => varAt (cx.temp "l") σ) = .ok r)
    (test : r.cond (Γ.extend (cx.temp "l") σ) = .ok cond)
    (ready : Ready r.lets (Γ.extend (cx.temp "l") σ))
    (child : ∃ b, trBlockA k Φ (letEnv r.lets (Γ.extend (cx.temp "l") σ))
      r.cx F alg out ss tail = .ok b) :
    ∃ b, trBlockA (k+1) Φ Γ cx F alg out (.requireLet p e sp :: ss) tail = .ok b := by
  obtain ⟨b,done⟩ := wrapAction (alg := alg)
    (body := fun Δ => trBlockA k Φ Δ r.cx F alg out ss tail) ready child
  rw [trBlockA.eq_def]
  simp only [read,rhs,Bind.bind,Except.bind,pat,test,done]
  exact ⟨_,rfl⟩

/-- A prefix fixes the state of a tuple child, including all earlier writes. -/
def componentChecks (xs : List SExpr) (w : Option CTy) : List (SExpr × Option CTy) :=
  let wants : List (Option CTy) := match w with
    | some (.tuple ts) => if ts.length == xs.length then ts.map some else xs.map fun _ => none
    | _ => xs.map fun _ => none
  xs.zip wants

/-- Temporary entry and child edges. Depth counts exprAt, including the two
recording wrappers. Translation spends its own budget. -/
inductive ValuePath (rs : BodyLimits.RequestRoots st) (c : Cx) :
    Nat → St → SExpr → Option CTy → Nat → Prop where
  | predicate {r b e s} (entry : Entry rs false r b c) (body : r.fn.body = .mk [] e s) :
      ValuePath rs c (checkDepth-1) b e (some .bool) 998
  | returned {r b z s} {e : SExpr} (entry : Entry rs true r b c)
      (body : r.fn.body = .mk [] e s)
      (ordinary : match e.k with
        | .any .. | .block .. | .if_ .. | .match_ .. | .random .. => False
        | _ => True)
      (probe : (Check.actionCallAt (checkDepth-2) e).run b = .ok (none,z)) :
      ValuePath rs c (checkDepth-2) z e (some rs.state) 998
  | rhs {r b p e s ss tail bs} (entry : Entry rs false r b c)
      (body : r.fn.body = .mk (.let_ p none e s :: ss) tail bs) :
      ValuePath rs c (checkDepth-1) b e none 997
  | guard {r b e s ss tail bs} (entry : Entry rs true r b c)
      (body : r.fn.body = .mk (.require e s :: ss) tail bs) :
      ValuePath rs c (checkDepth-2) b e (some .bool) 998
  | scrutinee {i b e as_ s w n}
      (parent : ValuePath rs c (i+3) b (.mk (.match_ e as_) s) w (n+1))
      (plain : c.wantAtRec c.unit s = none) :
      ValuePath rs c i b e none n
  | field {i b e f s w n}
      (parent : ValuePath rs c (i+3) b (.mk (.field e f) s) w (n+2))
      (plain : c.wantAtRec c.unit s = none)
      (stored : c.resAtRec c.unit f.span = none) :
      ValuePath rs c i b e none n
  | component {i b e j pos s w n}
      (parent : ValuePath rs c (i+3) b (.mk (.component e j pos) s) w (n+2))
      (plain : c.wantAtRec c.unit s = none) :
      ValuePath rs c i b e none n
  | firstField {i b e f fs s w n owner} {id : Nat} {name : String}
      {decls : List Check.Field} {field : Check.Field}
      (parent : ValuePath rs c (i+4) b
        (.mk (.struct owner [] ((f,some e)::fs) none) s) w (n+4))
      (plain : c.wantAtRec c.unit s = none)
      (record : b.types[id]? = some ⟨name,.struct decls⟩)
      (resolved :
        (∃ x, owner.segments = [x] ∧ x.text = "Self" ∧ b.body.owner = some (.def_ id)) ∨
        (∃ u x, (Check.scopedPath owner).run b = .ok ((u,[x]),b) ∧
          x.text ≠ "Self" ∧ b.genericStructs.contains (b.units[u]!.pre ++ x.text) = false ∧
          b.names.get? (b.units[u]!.pre ++ x.text) = some (.def_ id)))
      (slot : decls.find? (·.name == f.text) = some field) :
      ValuePath rs c i b e (some field.ty) n
  | element {i b xs s w n e a z vs} {pre rest : List (SExpr × Option CTy)}
      (parent : ValuePath rs c (i+3) b (.mk (.tuple xs) s) w (n+2+pre.length))
      (plain : c.wantAtRec c.unit s = none)
      (position : componentChecks xs w = pre ++ (e,a)::rest)
      (earlier : (pre.mapM fun x => Check.exprAt i x.1 x.2).run b = .ok (vs,z)) :
      ValuePath rs c i z e a n

structure Visit (rs : BodyLimits.RequestRoots st) (d : Nat) (b : St) (e : SExpr)
    (w : Option CTy) (raw : V) (mid : St) (result : V) (z : St)
    (fuel : Nat) (Γ : TyEnv) (c : Cx) (τ : Ty) : Prop where
  checked : ∃ g m, Check.checkModel g m true = .ok st
  clear : BodyLimits.scan st = .ok ()
  path : ValuePath rs c (d+2) b e w fuel
  scope : Scope b Γ c
  finalState : c.st = st
  unit : b.cur = c.unit
  owner : b.within = some c.key
  recording : b.record = true
  site : BodyLimits.site c e.sp = .ok ()
  body : (Check.exprBodyAt d e w).run b = .ok (raw,mid)
  recorded : ∃ q, (Check.exprInnerAt (d+1) e w).run b = .ok (raw,q) ∧
    (Check.expectedV e raw w).run q = .ok (result,z)
  effective : (Check.exprAt (d+2) e w).run b = .ok (result,z)
  layout : Front.lay st Front.layDepth result.ty = some τ

private def stepPrefix (d : Nat) (t state : CTy) (xs : Arms) : Check.M Unit := do
  for .mk p x _ in xs do
    Check.scope do
      let _ ← Check.patternAt d p t none
      Check.stepBranchAt d x state

/-- Replay inference order through the requested arm, including the
needsContext probes before the first pattern. -/
private def armStart (d : Nat) (t : CTy) (want : Option CTy) (xs : Arms)
    (index : Nat) : Check.M St := do
  let mut order := List.range xs.length
  if want.isNone then
    if let some i ← order.findM? fun i => do
        let .mk _ body _ := xs[i]!
        return !(← Check.needsContextAt d body) then
      order := i :: order.filter (· != i)
  let mut w := want
  for i in order do
    if i == index then
      Check.enter
      return ← get
    let .mk pat body _ := xs[i]!
    let result ← Check.scope do
      let _ ← Check.patternAt d pat t none
      Check.exprAt d body w
    if w.isNone then w := some (Check.siblingTy result.ty)
  Check.err default "missing arm"

/-- Match patterns start after the actual scrutinee and scope entry.
A require-let stays in the enclosing scope. A nested tuple starts after
the earlier pattern results, with no invented suffix state. -/
inductive PatternPath (rs : BodyLimits.RequestRoots st) :
    Nat → St → Pattern → CTy → Prop where
  | guard {r b c p e s ss tail bs v m}
      (entry : Entry rs true r b c)
      (body : r.fn.body = .mk (.requireLet p e s :: ss) tail bs)
      (value : (Check.exprAt (checkDepth-2) e none).run b = .ok (v,m)) :
      PatternPath rs (checkDepth-2) m p v.ty
  | step {r b c e s p x a pre rest bs v m q z}
      (entry : Entry rs true r b c)
      (body : r.fn.body = .mk [] (.mk (.match_ e (pre ++ .mk p x a :: rest)) s) bs)
      (value : (Check.exprAt (checkDepth-2) e none).run b = .ok (v,m))
      (prior : (stepPrefix (checkDepth-2) v.ty rs.state pre).run m = .ok ((),q))
      (enter : Check.enter.run q = .ok ((),z)) :
      PatternPath rs (checkDepth-2) z p v.ty
  | value {c i b e p x a xs s w n v m z} {j : Nat}
      (parent : ValuePath rs c (i+3) b (.mk (.match_ e xs) s) w n)
      (arm : xs[j]? = some (.mk p x a))
      (scrut : (Check.exprAt i e none).run b = .ok (v,m))
      (enter : (armStart i v.ty w xs j).run m = .ok (z,z)) :
      PatternPath rs i z p v.ty
  | tuple {i b xs s ts ps m q a} {pre rest : List (Pattern × CTy)}
      (parent : PatternPath rs (i+1) b (.mk (.tuple xs) s) (.tuple ts))
      (position : xs.zip ts = pre ++ (q,a)::rest)
      (earlier : (pre.mapM fun x => Check.patternAt i x.1 x.2 none).run b = .ok (ps,m)) :
      PatternPath rs i m q a

/-- Both queues expand in source order. Binding agreement for the
body must come from inversion of patternAt at the recorded arm. -/
theorem expandAt {ps : List Pattern} {e : SExpr} {a : Span} :
    trArmsSeq (k+1) Φ Γ cx τ t σ u (.mk (.mk (.or ps) sp) e a :: arms) =
      trArmsSeq k Φ Γ cx τ t σ u (ps.map (_root_.Surface.Arm.mk · e a) ++ arms) ∧
    trArmsSeqA (k+1) Φ Γ cx F alg out t σ u (.mk (.mk (.or ps) sp) e a :: arms) =
      trArmsSeqA k Φ Γ cx F alg out t σ u (ps.map (_root_.Surface.Arm.mk · e a) ++ arms) := by
  constructor
  · rw [trArmsSeq]
  · rw [trArmsSeqA]

/-- Each projection starts in the previous pattern's actual context. -/
theorem subCons {ts : List Ty} {input : Open Φ (Front.tupTy ts)}
    {j : Nat} {rest : List (Nat × Pattern × CTy)} {acc r last : PRes Φ}
    (first : matchPat k acc.cx p t (ts.getD j .bool)
      (fieldO ts j input (ts.getD j .bool)) = .ok r)
    (later : subPats k cx ts input rest
      ⟨(andAlso acc.cond acc.isTrue r.cond r.isTrue).1,
       (andAlso acc.cond acc.isTrue r.cond r.isTrue).2,acc.lets ++ r.lets,r.cx⟩ = .ok last) :
    subPats (k+1) cx ts input ((j,p,t)::rest) acc = .ok last := by
  rw [subPats]
  simp only [first,Bind.bind,Except.bind]
  exact later

/-- All successful pattern checks admit induction at smaller checker depth.
The result and post-state are fixed even for a wildcard. -/
theorem patternInduction (selected : BodyLimits.roots st = .ok rs)
    {result : Check.IPat} (path : PatternPath rs d before p t)
    (run : (Check.patternAt d p t none).run before = .ok (result,after))
    (P : Nat → St → Pattern → CTy → Check.IPat → St → Prop)
    (step : ∀ n b kind s a r z, PatternPath rs (n+1) b (.mk kind s) a →
      (Check.patternAt (n+1) (.mk kind s) a none).run b = .ok (r,z) →
      BodyLimits.SpanInjective st →
      (∀ i, i ≤ n → ∀ b' p' a' r' z', PatternPath rs i b' p' a' →
        (Check.patternAt i p' a' none).run b' = .ok (r',z') → P i b' p' a' r' z') →
      P (n+1) b (.mk kind s) a r z) :
    P d before p t result after := by
  induction d using Nat.strongRecOn generalizing before p t result after with
  | ind n ih =>
    cases n with
    | zero => rw [Check.patternAt] at run; contradiction
    | succ n =>
      cases p with
      | mk kind s =>
        apply step n before kind s t result after path run (BodyLimits.roots_spanInjective selected)
        intro i smaller b q a r z edge child
        exact ih i (Nat.lt_succ_of_le smaller) edge child

/- After arm expansion the two refused pattern forms are exactly the
scanner branches BitPattern and NestedAlternative. -/
set_option maxHeartbeats 1000000 in
example (selected : BodyLimits.roots st = .ok rs)
    (checked : ∃ g m, Check.checkModel g m true = .ok st)
    (clear : BodyLimits.scan st = .ok ())
    {result : Check.IPat} (path : PatternPath rs d before p t)
    (run : (Check.patternAt d p t none).run before = .ok (result,after))
    (owner : cx.st = st) (layout : Front.lay st Front.layDepth t = some σ)
    (allowed : BodyLimits.pattern cx false (k+1) t p = .ok ())
    (read : ∃ a, u Γ = .ok a) :
    Matched Γ cx (k+1) p t u := by
  refine patternInduction selected path run (fun _ _ q a _ _ =>
    ∀ (c : Cx) (n : Nat) (Δ : TyEnv) (ty : Ty) (x : Open Φ ty),
      c.st = st → Front.lay st Front.layDepth a = some ty →
      BodyLimits.pattern c false (n+1) a q = .ok () →
      (∃ v, x Δ = .ok v) → Matched Δ c (n+1) q a x)
    ?_ cx k Γ σ u owner layout allowed read
  intro depth b kind s a r z edge source spans ih c n Δ ty x final lay ok input
  cases kind with
  | wild => exact wildcard
  | bool value =>
    have eq : ty = .bool := by
      sorry -- invert expectTy and use the Boolean layout
    subst ty
    obtain ⟨v,h⟩ := input
    exact boolPattern h value
  | int i =>
    have shape : ty = .int ∨ ∃ sign width, ty = .bv sign width := by
      sorry -- invert bvWant or isInt, including range types
    rcases shape with rfl | ⟨sign,width,rfl⟩
    · obtain ⟨v,h⟩ := input
      exact intPattern h i
    · obtain ⟨v,h⟩ := input
      exact fixedPattern h i
  | bitVec lit =>
    rw [BodyLimits.pattern] at ok
    contradiction
  | path q =>
    cases h : ctorOf c a q with
    | error msg => sorry -- payload layout lookup
    | ok ctor =>
      cases ctor with
      | some info => sorry -- nullary constructor test
      | none =>
        have one : ∃ id pos, q = ⟨[id],pos⟩ := by
          sorry -- single-segment binding after failed constructor resolution
        obtain ⟨id,pos,rfl⟩ := one
        exact namePattern h input
  | positional => sorry -- ordered payload projection under the temporary
  | named => sorry -- declaration indices, shorthand and omitted rest
  | tuple => sorry -- apply ih to each checked prefix, compose with subCons
  | or =>
    rw [BodyLimits.pattern] at ok
    contradiction


/-- The shared path and call dispatch belongs here only at constructors. -/
inductive Form (c : Cx) : ExprKind → Prop where
  | tuple (xs) : Form c (.tuple xs)
  | struct (p args fs base) : Form c (.struct p args fs base)
  | field (e f) : Form c (.field e f)
  | component (e i s) : Form c (.component e i s)
  | matchValue (e xs) : Form c (.match_ e xs)
  | guarded (e xs) : Form c (.guardedMatch e xs)
  | path (p : _root_.Surface.Path) (t i)
      (ctor : c.resAtRec c.unit p.span = some (.ctor t i)) : Form c (.path p)
  | generic (p args member) : Form c (.genericPath p args member)
  | call (e : SExpr) (args) (p : _root_.Surface.Path)
      (callee : e.k = .path p ∨ ∃ ts m, e.k = .genericPath p ts (some m))
      (ctor : (∃ t i, c.resAtRec c.unit p.span = some (.ctor t i)) ∨
        p.segments.map (·.text) = ["Some"]) : Form c (.call e args)

variable {e : SExpr} {value : V} {z : St}

/-- Strong induction at the raw checker equation. The motive below
requires the recorded wrappers and a path back to the selected entry. -/
theorem bodyInduction (selected : BodyLimits.roots st = .ok rs)
    (run : (Check.exprBodyAt d e want).run before = .ok (v,after))
    (P : Nat → St → SExpr → Option CTy → V → St → Prop)
    (step : ∀ n b kind s w r m,
      (Check.exprBodyAt (n+1) (.mk kind s) w).run b = .ok (r,m) →
      BodyLimits.SpanInjective st →
      (∀ i, i ≤ n → ∀ b' e' w' v' z',
        (Check.exprBodyAt i e' w').run b' = .ok (v',z') → P i b' e' w' v' z') →
      P (n+1) b (.mk kind s) w r m) :
    P d before e want v after := by
  induction d using Nat.strongRecOn generalizing before e want v after with
  | ind n ih =>
    cases n with
    | zero => rw [Check.exprBodyAt] at run; contradiction
    | succ n =>
      cases e with
      | mk kind s =>
        apply step n before kind s want v after run (BodyLimits.roots_spanInjective selected)
        intro i smaller b x w a m checked
        exact ih i (Nat.lt_succ_of_le smaller) checked

set_option maxHeartbeats 1500000 in
example (selected : BodyLimits.roots st = .ok rs)
    (form : Form cx e.k)
    (visit : Visit rs d before e want v after value z (k+1) Γ cx τ) :
    ∃ a, tr (k+1) Φ Γ cx e = .ok ⟨τ,a⟩ := by
  refine bodyInduction selected visit.body (fun i b x w r m => ∀ y q n Δ c target,
    Form c x.k → Visit rs i b x w r m y q (n+1) Δ c target →
    ∃ a, tr (n+1) Φ Δ c x = .ok ⟨target,a⟩) ?_ value z k Γ cx τ form visit
  intro depth b kind s w r m checked spans ih y q n Δ c target which reached
  by_cases direct : c.wantAtRec c.unit s = none ∧
      Front.lay st Front.layDepth r.ty = some target
  case neg => sorry -- conversion at the enclosing site, including Nat
  obtain ⟨plain,layout⟩ := direct
  change Form c kind at which
  cases which with
  | guarded =>
    rw [Check.exprBodyAt.eq_def] at checked
    simp only [_root_.Surface.Expr.k] at checked
    contradiction
  | tuple xs =>
    cases xs with
    | nil =>
      cases n with
      | zero => sorry -- BodyFuel for the empty list
      | succ n =>
        obtain ⟨_,ty,a,hit⟩ := emptyTuple (Φ := Φ) (Γ := Δ) (k := n) checked plain
        rw [ty] at layout
        have empty : Front.lay st Front.layDepth (.tuple []) = some (Front.tupTy []) := by
          rw [Front.layDepth,Front.lay,Front.layAll] <;> rfl
        rw [empty] at layout
        cases layout
        exact ⟨a,hit⟩
    | cons x xs => sorry -- componentChecks, recorded children and tupleCons
  | component => sorry -- checked index and layout, then component
  | field x f =>
    cases h : c.resAtRec c.unit f.span with
    | none => sorry -- storedField and projection of the receiver
    | some res => sorry -- derived field receiver and selected callable
  | struct p args fs base =>
    cases base with
    | none =>
      by_cases variant : ∃ id name cs, r.ty = .def_ id ∧
          st.types[id]? = some ⟨name,.variant cs⟩
      · sorry -- named payload row and injection, excluding OptionStruct
      · sorry -- declaration-order row, explicit destinations and shorthands
    | some x =>
      by_cases variableBase : ∃ ts, ∃ u : Tm Φ Δ (Front.tupTy ts), ∃ name,
          trAt n Φ Δ c (Front.tupTy ts) x = .ok u ∧ u.e = .var name
      · sorry -- variable spread and inherited fields
      · sorry -- computed base under its generated let
  | path p t i ctor =>
    have data : ∃ j ts, n = j+1 ∧ c.res p.span = .ok (.ctor t i) ∧
        c.payloadTys t = .ok ts ∧ ts[i]? = some .bool ∧ target = Front.sumTy ts := by
      sorry -- recover payload slot and fuel from the checker and scan
    obtain ⟨j,ts,rfl,res,types,slot,rfl⟩ := data
    obtain ⟨a,hit⟩ := constructorPath (Φ := Φ) (Γ := Δ) (sp := s) (k := j) res types slot
    exact ⟨a,by rw [tr,plain]; exact hit⟩
  | generic => sorry -- specialized nullary path under the instance owner
  | call x args p callee ctor =>
    rcases ctor with recorded | inferred
    · sorry -- positional constructor, trArgs and injection
    · sorry -- inferred Some after declaration precedence
  | matchValue x xs =>
    cases w with
    | none => sorry -- inferred first arm, joinSiblings and source permutation
    | some t => sorry -- flat dispatch or ordered retry, expandAt for alternatives

theorem letWild (info : Check.Opaque) :
    Check.letPatternAt (d+1) (.mk .wild sp) t info = Check.bind "_" t := by
  rw [Check.letPatternAt] <;> rfl

theorem letEmpty (info : Check.Opaque) :
    Check.letPatternAt (d+1) (.mk (.tuple []) sp) (.tuple []) info =
      Check.bind "(tuple)" (.tuple []) := by
  rw [Check.letPatternAt] <;> rfl

/- Predicate lets use the source name directly or introduce a temporary
and match bindingPattern. Domain binders use bindPat instead. -/
example {root : BodyLimits.Root} {ss : List SStmt} {tail : SExpr} {bs : Span}
    (selected : BodyLimits.roots st = .ok rs) (clear : BodyLimits.scan st = .ok ())
    (entry : Entry rs false root before cx)
    (body : root.fn.body = .mk (.let_ p none e sp :: ss) tail bs)
    (rhs : (Check.exprAt (checkDepth-1) e none).run before = .ok (v,after))
    (binding : (Check.letPatternAt (checkDepth-1) p v.ty v.plain).run after = .ok ((),z))
    (layout : Front.lay st Front.layDepth v.ty = some τ)
    (scope : Scope before Γ cx) :
    (∃ x s pos, p = .mk (.path ⟨[x],s⟩) pos) ∨
    ∃ r, matchPat (Φ := Φ) 998 cx.deeper (bindingPattern p) v.ty τ
      (fun _ => varAt (cx.temp "l") τ) = .ok r ∧ r.isTrue = true ∧
      Ready r.lets (Γ.extend (cx.temp "l") τ) := by
  cases p with
  | mk kind pos =>
    cases kind with
    | wild => sorry -- RefutableBinding excludes a constructor called _
    | path q =>
      obtain ⟨x,s,rfl⟩ : ∃ x s, q = ⟨[x],s⟩ := by
        sorry -- invert the singleton test in letPatternAt
      exact Or.inl ⟨x,s,pos,rfl⟩
    | tuple => sorry -- bindingPattern, RefutableBinding and recursive let prefixes
    | int | bool | bitVec | or | positional | named =>
      rw [Check.letPatternAt.eq_def] at binding
      contradiction

/- Step matches check their scrutinee and each scoped branch at one
smaller depth. The continuation must accept every returned state. -/
example {root : BodyLimits.Root} {bs : Span}
    (selected : BodyLimits.roots st = .ok rs) (clear : BodyLimits.scan st = .ok ())
    (entry : Entry rs true root before cx)
    (body : root.fn.body = .mk [] (.mk (.match_ e arms) sp) bs)
    (step : (Check.stepAt (checkDepth-1) (.mk (.match_ e arms) sp) rs.state).run before =
      .ok ((),after))
    (layout : Front.lay st Front.layDepth rs.state = some τ)
    (scope : Scope before Γ cx)
    (accept : ∀ Δ (x : Tm Φ Δ τ), ∃ a, out.k Δ ⟨τ,x⟩ = .ok a) :
    ∃ a, trA 999 Φ Γ cx F alg out (.mk (.match_ e arms) sp) = .ok a := by
  rw [trA.eq_def]
  change ∃ a, trMatchA 998 Φ Γ cx F alg out e arms = .ok a
  by_cases flat : ∃ t cs, cx.checkTy e.sp = .ok t ∧ cx.ctorInfo t = .ok cs
  · sorry -- constructor dispatch, including retry if a branch fails
  · sorry -- ordered actionCons, actionEnd and expandAt

/- The generated invariant starts at 400. A direct field has 399 left,
and each bound restarts at 1000 in its own recording owner. -/
example {id : Nat} {name lo hi : String} {fs : List Check.Field} {f : Check.Field}
    {x : SOpen Φ} {a : Tm Φ Γ .int}
    (checked : ∃ g m, Check.checkModel g m true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (clear : BodyLimits.scan st = .ok ())
    (state : rs.state = .def_ id) (decl : st.types[id]? = some ⟨name,.struct fs⟩)
    (home : st.typeUnits[id]? = some rs.initial.unit)
    (visible : st.opaqueTys.contains id = false)
    (member : f ∈ fs) (range : f.ty = .range lo hi)
    (context : cx = { st, unit := rs.initial.unit, fn := "type_ok" })
    (field : x Γ = .ok ⟨.int,a⟩) :
    ∃ p, tyOk cx rs.initial.unit 399 f.ty x = .ok (some p) ∧ ∃ q, p Γ = .ok q := by
  have bounds : ∃ l h adjust, trBound 1000 Φ Γ cx lo = .ok (l,false) ∧
      trBound 1000 Φ Γ cx hi = .ok (h,adjust) := by
    sorry -- invert both boundConstAt visits and apply boundChild in each owner
  obtain ⟨l,h,adjust,lower,upper⟩ := bounds
  obtain ⟨p,build,run⟩ := rangeField (main := rs.initial.unit) (k := 398) lower upper field
  rw [range]
  exact ⟨p,build,_,run⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
