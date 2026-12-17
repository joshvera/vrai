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
        obtain ⟨t,run⟩ := ih i (by simpa using slot)
        refine ⟨Tm.inr a t,?_⟩
        change (do let u ← Tm.inject (b::ts) i (Φ := Φ) (Γ := Γ) ⟨.bool,Tm.boolLit false⟩
                   pure (Tm.inr a u)) = _
        rw [run]
        rfl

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
    (child : trAt k Φ Γ { cx with unit := u, key := cx.st.boundOwner key,
      locals := [], self := none } .int e = .ok a) :
    trBound (k+1) Φ Γ cx key = .ok (a,adjust) := by
  rw [trBound]
  simp only [recorded,child]
  rfl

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
  cases excl with
  | false => rfl
  | true => simp only [↓reduceIte]; cases exclBounds l h <;> rfl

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
    rw [read]
    rfl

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

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords

