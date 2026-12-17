import Pipeline.Surface.Tr.Whole.Records.BodySiteFailure
import Pipeline.Surface.Tr.Whole.Records.BodyPatternFailure

/-! F0019, #440. Isolate a failed visit in the selected request. The
positive witnesses use source syntax, recorded facts and budgets only.
Keep the unclassified recursive calls separate, with their actual error. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (Problem ScanCx site RequestRoots Root roots scan scanRoot stmtCost directValue
  stateScope boundVisit)
open BodyLimits.Failure (visit suffix rootCx charge rootRun expected immediate tested
  BindingIssue BindingReady bindingCases)

variable {g : Graph} {m : String} {p : Problem} {c : ScanCx} {n d : Nat}
  {e : Expr} {tag : BodyLimits.Tag} {step : Bool} {st : Check.St} {rs : RequestRoots st}

inductive ValueLimit (a : Cx) (fuel : Nat) (x : Expr) : BodyLimits.Tag → Prop where
  | recorded (why : SiteLimit a x.sp 64 t) : ValueLimit a fuel x t
  | spent (le : fuel ≤ charge a x.sp) : ValueLimit a fuel x .bodyFuel
  | terminal (leaf : BodyLimits.Failure.Leaf x.k (some t)) : ValueLimit a fuel x t

theorem ValueLimit.rejects (why : ValueLimit c n e tag) :
    visit (d+1) c n (.value e) ≠ .ok () := by
  intro ok
  obtain ⟨clean,room⟩ := BodyLimits.Failure.valueSite ok
  cases why with
  | recorded bad => exact bad.rejects clean
  | spent le => exact Nat.not_le_of_lt room le
  | terminal leaf =>
    obtain ⟨_,bad⟩ := BodyLimits.Failure.leafRun (d := d) leaf clean room
    exact nomatch (ok.symm.trans bad)

structure ValueRest (a : Cx) (fuel : Nat) (x : Expr) : Prop where
  clean : site a x.sp = .ok ()
  room : charge a x.sp < fuel
  more : ∀ t, ¬ BodyLimits.Failure.Leaf x.k t

theorem valueFailure (hc : Check.checkModel g m true = .ok c.st)
    (bad : visit (d+1) c n (.value e) = .error p) :
    (Located c e.sp p ∧ ∃ t, p.kind = .limit t ∧ ValueLimit c n e t) ∨ ValueRest c n e := by
  rcases BodyLimits.Failure.valueStart bad with fail | ⟨clean,short | room⟩
  · obtain ⟨loc,t,eq,why⟩ := siteFailure hc fail
    exact .inl ⟨loc,t,eq,.recorded why⟩
  · obtain ⟨le,_,rfl⟩ := short
    exact .inl ⟨⟨rfl,rfl,rfl⟩,_,rfl,.spent le⟩
  by_cases simple : ∃ t, BodyLimits.Failure.Leaf e.k t
  · obtain ⟨t,leaf⟩ := simple
    have run := BodyLimits.Failure.leafRun (d := d) leaf clean room
    cases t with
    | none =>
      change visit (d+1) c n (.value e) = .ok () at run
      exact nomatch (run.symm.trans bad)
    | some t =>
      obtain ⟨_,run⟩ := run
      cases Except.error.inj (bad.symm.trans run)
      exact .inl ⟨⟨rfl,rfl,rfl⟩,t,rfl,.terminal leaf⟩
  exact .inr ⟨clean,room,fun t ht => simple ⟨t,ht⟩⟩

inductive TailLimit (a : Cx) (x : Expr) : Bool → Nat → BodyLimits.Tag → Prop where
  | predicate (why : ValueLimit a k x t) : TailLimit a x false k t
  | empty : TailLimit a x true 0 .bodyFuel
  | returned (plain : directValue x.k = true) (why : ValueLimit a k x t) :
      TailLimit a x true (k+1) t

theorem TailLimit.rejects (why : TailLimit c e step n tag) :
    visit (d+2) c n (if step then .action e else .value e) ≠ .ok () := by
  cases why with
  | predicate bad => exact bad.rejects
  | empty =>
    obtain ⟨_,bad⟩ := BodyLimits.Failure.actionZero (c := c) (d := d+1) (e := e)
    exact fun ok => nomatch (ok.symm.trans bad)
  | returned plain bad =>
    rw [ite_eq_left rfl,BodyLimits.Failure.direct plain]
    exact bad.rejects

inductive TailRest (a : Cx) (x : Expr) : Bool → Nat → Prop where
  | predicate (more : ValueRest a k x) : TailRest a x false k
  | returned (plain : directValue x.k = true) (more : ValueRest a k x) : TailRest a x true (k+1)
  | action (other : directValue x.k = false) : TailRest a x true (k+1)

theorem tailFailure (hc : Check.checkModel g m true = .ok c.st)
    (bad : visit (d+2) c n (if step then .action e else .value e) = .error p) :
    (Located c e.sp p ∧ ∃ t, p.kind = .limit t ∧ TailLimit c e step n t) ∨ TailRest c e step n := by
  cases step with
  | false =>
    rcases valueFailure (d := d+1) (e := e) hc bad with ⟨loc,t,eq,why⟩ | more
    · exact .inl ⟨loc,t,eq,.predicate why⟩
    exact .inr (.predicate more)
  | true =>
    cases n with
    | zero =>
      obtain ⟨_,run⟩ := BodyLimits.Failure.actionZero (c := c) (d := d+1) (e := e)
      cases Except.error.inj (bad.symm.trans run)
      exact .inl ⟨⟨rfl,rfl,rfl⟩,_,rfl,.empty⟩
    | succ k =>
      cases plain : directValue e.k with
      | false => exact .inr (.action plain)
      | true =>
        rw [ite_eq_left rfl,BodyLimits.Failure.direct plain] at bad
        rcases valueFailure hc bad with ⟨loc,t,eq,why⟩ | more
        · exact .inl ⟨loc,t,eq,.returned plain why⟩
        exact .inr (.returned plain more)

/-- A cleared prefix can be removed before *any* continuation. -/
def Cleared (d : Nat) (c : ScanCx) (n : Nat) (step : Bool) (xs : List Stmt) : Prop :=
  ∀ ys tail, suffix d c n step (xs ++ ys) tail =
    suffix d c (n - (xs.map (stmtCost step)).sum) step ys tail

def Stops (d : Nat) (c : ScanCx) (n : Nat) (step : Bool) (x : Stmt) (p : Problem) : Prop :=
  ∀ ys tail, suffix d c n step (x :: ys) tail = .error p

variable {xs : List Stmt} {x : Stmt}

private theorem Cleared.cons
    (pass : ∀ ys tail, suffix d c n step (x :: ys) tail =
      suffix d c (n - stmtCost step x) step ys tail)
    (rest : Cleared d c (n - stmtCost step x) step xs) :
    Cleared d c n step (x :: xs) := by
  intro ys tail
  simp only [List.cons_append,List.map_cons,List.sum_cons,← Nat.sub_sub,pass]
  exact rest ys tail

theorem splitSuffix (bad : suffix d c n step xs e = .error p) :
    (∃ before x after, xs = before ++ x :: after ∧ Cleared d c n step before ∧
      Stops d c (n - (before.map (stmtCost step)).sum) step x p) ∨
    (Cleared d c n step xs ∧ visit d c (n - (xs.map (stmtCost step)).sum - 1)
      (if step then .action e else .value e) = .error p) := by
  induction xs generalizing n with
  | nil =>
    rw [BodyLimits.Failure.empty] at bad
    exact .inr ⟨fun _ _ => rfl,bad⟩
  | cons x xs ih =>
    rcases BodyLimits.Failure.head (d := d) (c := c) (n := n) (step := step) x with
        pass | ⟨q,stop⟩
    · rw [pass] at bad
      rcases ih bad with ⟨ys,y,zs,rfl,prior,fail⟩ | ⟨prior,fail⟩
      · refine .inl ⟨x :: ys,y,zs,rfl,.cons pass prior,?_⟩
        simpa only [List.map_cons,List.sum_cons,← Nat.sub_sub] using fail
      · refine .inr ⟨.cons pass prior,?_⟩
        simpa only [List.map_cons,List.sum_cons,← Nat.sub_sub] using fail
    cases Except.error.inj (bad.symm.trans (stop xs e))
    exact .inl ⟨[],x,xs,rfl,fun _ _ => rfl,stop⟩

theorem suffixAfter {ys : List Stmt} (ok : suffix d c n step (xs ++ ys) e = .ok ()) :
    suffix d c (n - (xs.map (stmtCost step)).sum) step ys e = .ok () := by
  induction xs generalizing n with
  | nil => exact ok
  | cons x xs ih =>
    rw [List.cons_append] at ok
    rcases BodyLimits.Failure.head (d := d) (c := c) (n := n) (step := step) x with
        pass | ⟨_,stop⟩
    · rw [pass] at ok
      simpa only [List.map_cons,List.sum_cons,← Nat.sub_sub] using ih ok
    exact nomatch (ok.symm.trans (stop (xs ++ ys) e))

theorem suffixTail (ok : suffix d c n step xs e = .ok ()) :
    visit d c (n - (xs.map (stmtCost step)).sum - 1)
      (if step then .action e else .value e) = .ok () := by
  rw [← List.append_nil xs] at ok
  have pass := suffixAfter ok
  rwa [BodyLimits.Failure.empty] at pass

/-- Positions in the request order, including repeated predicates. -/
inductive RootAt (rs : RequestRoots st) : Nat → Bool → Root → Prop where
  | initial : RootAt rs 0 true rs.initial
  | next : RootAt rs 1 true rs.next
  | predicate {i : Nat} {q} (hit : rs.tests[i]? = some q) : RootAt rs (i+2) false q.val

variable {r : Root} {i : Nat}

structure FirstRoot (rs : RequestRoots st) (i : Nat) (step : Bool) (r : Root) (p : Problem) : Prop where
  member : RootAt rs i step r
  prior : ∀ {j b a}, j < i → RootAt rs j b a → scanRoot st b a = .ok ()
  failed : scanRoot st step r = .error p

theorem RootFailure.first (failure : RootFailure rs p) : ∃ i b a, FirstRoot rs i b a p := by
  cases failure with
  | initial bad =>
    exact ⟨_,_,_,.initial,fun lt _ => False.elim (Nat.not_lt_zero _ lt),bad⟩
  | next init bad =>
    refine ⟨_,_,_,.next,?_,bad⟩
    intro j b a lt hit
    cases hit <;> first | exact init | omega
  | predicate init next failure =>
    obtain ⟨k,q,hit,bad,early⟩ := failure.position
    refine ⟨_,_,_,.predicate hit,?_,bad⟩
    intro j b a lt pos
    cases pos with
    | initial => exact init
    | next => exact next
    | predicate found => exact early _ (by omega) _ found

theorem RootAt.scanned (member : RootAt rs i step r) (selected : roots st = .ok rs)
    (ok : scan st = .ok ()) : scanRoot st step r = .ok () := by
  unfold scan at ok
  obtain ⟨_,sel,h⟩ := BodyLimits.splitRun ok
  obtain rfl := Except.ok.inj (sel.symm.trans selected)
  obtain ⟨_,_,h⟩ := BodyLimits.splitRun h
  obtain ⟨_,_,h⟩ := BodyLimits.splitRun h
  obtain ⟨_,initial,h⟩ := BodyLimits.splitRun h
  obtain ⟨_,next,h⟩ := BodyLimits.splitRun h
  obtain ⟨_,tests,_⟩ := BodyLimits.splitRun h
  cases member with
  | initial => exact initial
  | next => exact next
  | predicate hit => exact BodyLimits.eachScan tests _ (List.mem_of_getElem? hit)

def afterPrefix (step : Bool) (xs : List Stmt) : Nat :=
  (if step then 1000 else 999) - (xs.map (stmtCost step)).sum

theorem RootAt.tail (member : RootAt rs i step r) (selected : roots st = .ok rs)
    (ok : scan st = .ok ()) {sp} (body : r.fn.body = .mk xs e sp) :
    visit 1000 (rootCx st r) (afterPrefix step xs - 1)
      (if step then .action e else .value e) = .ok () := by
  have pass := member.scanned selected ok
  rw [rootRun body] at pass
  exact suffixTail pass

/-- A statement that stops every continuation cannot have passed even
when all actual tails run out of fuel. Use a fresh diagnostic span. -/
theorem Stops.notCleared (hc : Check.checkModel g m true = .ok c.st)
    (stop : Stops (d+2) c n step x p) : ¬ Cleared (d+2) c n step [x] := by
  intro pass
  let s : Span := ⟨p.span.lo+1,p.span.lo+1⟩
  let y : Expr := .mk (.bool true) s
  have fail := stop [] y
  change suffix (d+2) c n step ([x] ++ []) y = .error p at fail
  rw [pass,BodyLimits.Failure.empty] at fail
  generalize n - _ - 1 = k at fail
  rcases tailFailure hc fail with ⟨loc,_⟩ | more
  · have eq : p.span.lo = p.span.lo+1 := congrArg Span.lo loc.site
    omega
  cases more with
  | predicate rest | returned _ rest => exact rest.more _ .boolean
  | action other => contradiction

theorem ValueRest.nonliteral {a : Cx} (more : ValueRest a n e) :
    ∀ i sp, e ≠ .mk (.int i) sp := by
  rintro i sp rfl
  exact more.more _ .integer

section Guards
variable {s : Span} {pat : Pattern}

inductive ExpectedLimit (a : Cx) (x : Expr) : Nat → BodyLimits.Tag → Prop where
  | spent : ExpectedLimit a x 0 .bodyFuel
  | direct (fast : immediate a x = true) (why : SiteLimit a x.sp 64 t) :
      ExpectedLimit a x (k+1) t
  | value (slow : immediate a x = false) (why : ValueLimit a k x t) :
      ExpectedLimit a x (k+1) t

theorem ExpectedLimit.rejects (why : ExpectedLimit c e n tag) :
    expected (d+1) c n e ≠ .ok () := by
  intro ok
  cases why with
  | spent =>
    obtain ⟨_,bad⟩ := BodyLimits.Failure.expectedZero (c := c) (d := d+1) (e := e)
    exact nomatch (ok.symm.trans bad)
  | direct fast why =>
    rw [BodyLimits.Failure.expectedSucc,ite_eq_left fast] at ok
    exact why.rejects ok
  | value slow why =>
    simp only [BodyLimits.Failure.expectedSucc,slow,Bool.false_eq_true,↓reduceIte] at ok
    exact why.rejects ok

theorem expectedFailure (hc : Check.checkModel g m true = .ok c.st)
    (bad : expected (d+1) c n e = .error p) :
    (Located c e.sp p ∧ ∃ t, p.kind = .limit t ∧ ExpectedLimit c e n t) ∨
    (∃ k, n = k+1 ∧ immediate c e = false ∧ ValueRest c k e ∧
      visit (d+1) c k (.value e) = .error p) := by
  cases n with
  | zero =>
    obtain ⟨_,run⟩ := BodyLimits.Failure.expectedZero (c := c) (d := d+1) (e := e)
    cases Except.error.inj (bad.symm.trans run)
    exact .inl ⟨⟨rfl,rfl,rfl⟩,_,rfl,.spent⟩
  | succ k =>
    rw [BodyLimits.Failure.expectedSucc] at bad
    split at bad
    · rename_i fast
      obtain ⟨loc,t,eq,why⟩ := siteFailure hc bad
      exact .inl ⟨loc,t,eq,.direct fast why⟩
    rename_i slow
    have off := Bool.eq_false_iff.mpr slow
    rcases valueFailure hc bad with ⟨loc,t,eq,why⟩ | more
    · exact .inl ⟨loc,t,eq,.value off why⟩
    exact .inr ⟨k,rfl,off,more,bad⟩

private theorem Stops.failed {x : Stmt} {op : BodyLimits.Result}
    (hc : Check.checkModel g m true = .ok c.st)
    (stop : Stops (d+2) c n step x p)
    (run : ∀ ys tail, suffix (d+2) c n step (x :: ys) tail =
      (op >>= fun _ => suffix (d+2) c (n - stmtCost step x) step ys tail)) :
    op = .error p := by
  cases h : op with
  | ok =>
    apply False.elim
    apply stop.notCleared hc
    intro ys tail
    rw [List.singleton_append,run,h]
    rfl
  | error q =>
    have out := stop [] (.mk (.bool true) default)
    rw [run,h] at out
    exact out

theorem Stops.guard (hc : Check.checkModel g m true = .ok c.st)
    (stop : Stops (d+2) c n step (.require e s) p) :
    expected (d+2) c (n-1) e = .error p :=
  stop.failed hc fun _ _ => BodyLimits.Failure.guardRun

theorem Stops.matchGuard (hc : Check.checkModel g m true = .ok c.st)
    (stop : Stops (d+2) c n step (.requireLet pat e s) p) :
    tested (d+2) c (n-1) pat e = .error p :=
  stop.failed hc fun _ _ => BodyLimits.Failure.matchRun

inductive GuardLimit (a : Cx) (fuel : Nat) : Stmt → Span → BodyLimits.Tag → Prop where
  | expected {x : Expr} (why : ExpectedLimit a x (fuel-1) t) :
      GuardLimit a fuel (.require x sp) x.sp t
  | scrutinee {x : Expr} (why : ValueLimit a (fuel-1) x t) :
      GuardLimit a fuel (.requireLet q x sp) x.sp t
  | pattern {x : Expr} (read : BodyLimits.typed a x.sp = some ty)
      (why : PatternIssue a false (fuel-1) ty q loc (.limit t)) :
      GuardLimit a fuel (.requireLet q x sp) loc t

variable {ys : List Stmt} {tail : Expr}

theorem GuardLimit.rejects (why : GuardLimit c n x s tag) :
    suffix (d+1) c n step (x :: ys) tail ≠ .ok () := by
  intro ok
  cases why with
  | expected why =>
    rw [BodyLimits.Failure.guardRun] at ok
    obtain ⟨_,pass,_⟩ := BodyLimits.splitRun ok
    exact why.rejects pass
  | scrutinee why =>
    rw [BodyLimits.Failure.matchRun] at ok
    obtain ⟨_,pass,_⟩ := BodyLimits.splitRun ok
    unfold tested at pass
    obtain ⟨_,read,_⟩ := BodyLimits.splitRun pass
    exact why.rejects read
  | pattern read why =>
    rw [BodyLimits.Failure.matchRun] at ok
    obtain ⟨_,pass,_⟩ := BodyLimits.splitRun ok
    unfold tested at pass
    obtain ⟨_,_,checked⟩ := BodyLimits.splitRun pass
    simp only [read] at checked
    exact why.rejects checked

/-- After recovering the checked pattern, only recursive values and
ordinary bindings need further analysis. -/
inductive GuardRest (d : Nat) (c : ScanCx) (step : Bool) (fuel : Nat) (p : Problem) : Stmt → Prop where
  | expected {y : Expr} (room : fuel-1 = j+1) (slow : immediate c y = false)
      (more : ValueRest c j y) (bad : visit d c j (.value y) = .error p) :
      GuardRest d c step fuel p (.require y sp)
  | scrutinee {y : Expr} (more : ValueRest c (fuel-1) y)
      (bad : visit d c (fuel-1) (.value y) = .error p) :
      GuardRest d c step fuel p (.requireLet q y sp)
  | binding (ready : BindingReady c step q ann y) : GuardRest d c step fuel p (.let_ q ann y sp)

/-- This is a premise of the local inversion only. At selected roots
the actual committed slot supplies the scrutinee type before scanning. -/
def GuardRead (a : Cx) : Stmt → Prop
  | .requireLet q y _ => ∃ ty, BodyLimits.typed a y.sp = some ty ∧ PatternKnown a q ty
  | _ => True

def GuardReads (rs : RequestRoots st) : Prop :=
  ∀ {j b r before x after y sp}, RootAt rs j b r →
    r.fn.body = .mk (before ++ x :: after) y sp → GuardRead (rootCx st r) x

inductive StatementLimit (c : ScanCx) (step : Bool) (n : Nat) : Stmt → Span → BodyLimits.Tag → Prop where
  | guard (why : GuardLimit c n stmt loc t) : StatementLimit c step n stmt loc t
  | binding (why : BindingIssue c step q ann y loc t) :
      StatementLimit c step n (.let_ q ann y sp) loc t

theorem guardFailure (hc : Check.checkModel g m true = .ok c.st)
    (stop : Stops (d+2) c n step x p) (present : GuardRead c x) :
    (∃ loc t, Located c loc p ∧ p.kind = .limit t ∧ StatementLimit c step n x loc t) ∨
      GuardRest (d+2) c step n p x := by
  cases x with
  | let_ q ann y sp =>
    rcases bindingCases c step q ann y with ready | ⟨loc,t,msg,why,fail⟩
    · exact .inr (.binding ready)
    have eq := (stop [] y).symm.trans (fail (d+2) n sp [] y)
    cases eq
    exact .inl ⟨loc,t,⟨rfl,rfl,rfl⟩,rfl,.binding why⟩
  | require y sp =>
    rcases expectedFailure hc (stop.guard hc) with ⟨loc,t,eq,why⟩ | ⟨_,room,slow,more,bad⟩
    · exact .inl ⟨_,t,loc,eq,.guard (.expected why)⟩
    exact .inr (.expected room slow more bad)
  | requireLet q y sp =>
    have bad := stop.matchGuard hc
    unfold tested at bad
    rcases failedBind bad with fail | ⟨_,_,rest⟩
    · rcases valueFailure hc fail with ⟨loc,t,eq,why⟩ | more
      · exact .inl ⟨_,t,loc,eq,.guard (.scrutinee why)⟩
      exact .inr (.scrutinee more fail)
    obtain ⟨ty,read,known⟩ := present
    simp only [read] at rest
    obtain ⟨loc,whereAt,why⟩ := patternFailure rest
    rcases why.kinds with miss | ⟨t,eq⟩
    · exact False.elim (known why miss)
    rw [eq] at why
    exact .inl ⟨loc,t,whereAt,eq,.guard (.pattern read why)⟩

end Guards

/-- Source of a bound visit. The budget and key come from the same
generated state check, even for an adjusted or shared endpoint. -/
structure BoundAt (rs : RequestRoots st) (k : String) (x : Expr) (u : Nat) (adjust : Bool) : Prop where
  reached : ∃ j lo hi, Path (stateScope st rs.initial.unit) 400 rs.state (j+1) (.range lo hi) ∧
    k ∈ [lo,hi]
  hit : st.boundExprs.get? k = some (x,u,adjust)

/-- No scan equation occurs in these source witnesses. -/
inductive RequestLimit (rs : RequestRoots st) : Cx → Span → BodyLimits.Tag → Prop where
  | state (why : StateLimit (stateScope st rs.initial.unit) rs.state {} t) :
      RequestLimit rs (stateScope st rs.initial.unit) rs.initial.site t
  | bound {x : Expr} (source : BoundAt rs k x u adjust)
      (why : ValueLimit (endpoint (stateScope st rs.initial.unit) k u) (1000-2) x t) :
      RequestLimit rs (endpoint (stateScope st rs.initial.unit) k u) x.sp t
  | guard {r : Root} {x : Stmt} (member : RootAt rs j b r)
      (body : r.fn.body = .mk (before ++ x :: after) y sp)
      (why : GuardLimit (rootCx st r) (afterPrefix b before) x loc t) :
      RequestLimit rs (rootCx st r) loc t
  | binding {r : Root} (member : RootAt rs j b r)
      (body : r.fn.body = .mk (before ++ .let_ q ann v s :: after) y sp)
      (why : BindingIssue (rootCx st r) b q ann v loc t) :
      RequestLimit rs (rootCx st r) loc t
  | tail {r : Root} {x : Expr} (member : RootAt rs j b r) (body : r.fn.body = .mk ys x sp)
      (why : TailLimit (rootCx st r) x b (afterPrefix b ys - 1) t) :
      RequestLimit rs (rootCx st r) x.sp t

theorem RequestLimit.rejects {a s} (why : RequestLimit rs a s tag)
    (selected : roots st = .ok rs) : scan st ≠ .ok () := by
  intro ok
  obtain ⟨⟨S,lay⟩,seen⟩ := BodyLimits.scanLayout selected ok
  cases why with
  | state why =>
    cases why with
    | shape fault => exact nomatch (lay.symm.trans fault.missing)
    | generated path => exact Nat.lt_irrefl _ (path.positive seen)
  | bound source why =>
    obtain ⟨⟨_,_,_,path,side⟩,hit⟩ := source
    obtain ⟨_,_,_,same,pass⟩ := path.bound seen side
    cases Option.some.inj (hit.symm.trans same)
    rw [BodyLimits.Failure.boundRun] at pass
    exact why.rejects pass
  | guard member body why =>
    have pass := member.scanned selected ok
    rw [rootRun body] at pass
    exact why.rejects (d := 999) (suffixAfter pass)
  | binding member body why =>
    have pass := member.scanned selected ok
    rw [rootRun body] at pass
    exact why.rejects (suffixAfter pass)
  | tail member body why => exact why.rejects (d := 998) (member.tail selected ok body)

def Named (rs : RequestRoots st) (p : Problem) : Prop :=
  ∃ a s t, Located a s p ∧ p.kind = .limit t ∧ RequestLimit rs a s t

/-- Remaining calls retain the checker source or the exact first root,
a removable statement prefix and the failed continuation. -/
inductive OpenVisit (rs : RequestRoots st) (p : Problem) : Prop where
  | bound {x : Expr} (source : BoundAt rs k x u adjust)
      (writer : EndpointSource st k x u adjust)
      (more : ValueRest (endpoint (stateScope st rs.initial.unit) k u) (1000-2) x)
      (bad : boundVisit (endpoint (stateScope st rs.initial.unit) k u) (1000-2) x = .error p)
  | statement {x : Stmt} {r : Root} (first : FirstRoot rs j b r p)
      (body : r.fn.body = .mk (before ++ x :: after) y sp)
      (prior : Cleared 1000 (rootCx st r) (if b then 1000 else 999) b before)
      (bad : Stops 1000 (rootCx st r) (afterPrefix b before) b x p)
      (more : GuardRest 1000 (rootCx st r) b (afterPrefix b before) p x)
  | tail {r : Root} (first : FirstRoot rs j b r p) (body : r.fn.body = .mk ys y sp)
      (prior : Cleared 1000 (rootCx st r) (if b then 1000 else 999) b ys)
      (more : TailRest (rootCx st r) y b (afterPrefix b ys - 1))
      (bad : visit 1000 (rootCx st r) (afterPrefix b ys - 1)
        (if b then .action y else .value y) = .error p)

theorem visitFailure {key} (hc : Check.checkModel g m true = .ok st)
    (initial : st.callables.get? key = some (.action [] rs.state))
    (selected : roots st = .ok rs) (bad : scan st = .error p)
    (reads : GuardReads rs) :
    Named rs p ∨ OpenVisit rs p := by
  refine checkedFailure hc initial selected bad ?_ ?_ ?_
  · exact fun t loc eq why => .inl ⟨_,_,t,loc,eq,.state why⟩
  · intro j lo hi k y u adj path side hit writer fail
    have src : BoundAt rs k y u adj := ⟨⟨j,lo,hi,path,side⟩,hit⟩
    rw [BodyLimits.Failure.boundRun] at fail
    rcases valueFailure hc fail with ⟨loc,t,eq,why⟩ | more
    · exact .inl ⟨_,_,t,loc,eq,.bound src why⟩
    exact .inr (.bound src writer more fail)
  intro _ _ _ failure
  obtain ⟨j,b,a,first⟩ := failure.first
  have fail := first.failed
  cases body : a.fn.body with
  | mk ys y sp =>
    rw [rootRun body] at fail
    rcases splitSuffix fail with ⟨before,x,after,rfl,prior,stop⟩ | ⟨prior,last⟩
    · rcases guardFailure (d := 998) hc stop (reads first.member body) with ⟨loc,t,whereAt,eq,why⟩ | more
      · cases why with
        | guard why => exact .inl ⟨_,loc,t,whereAt,eq,.guard first.member body why⟩
        | binding why => exact .inl ⟨_,loc,t,whereAt,eq,.binding first.member body why⟩
      exact .inr (.statement first body prior stop more)
    rcases tailFailure (d := 998) (step := b) (e := y) hc last with ⟨loc,t,eq,why⟩ | more
    · exact .inl ⟨_,_,t,loc,eq,.tail first.member body why⟩
    exact .inr (.tail first body prior more last)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
