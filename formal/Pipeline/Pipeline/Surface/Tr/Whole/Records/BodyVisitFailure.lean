import Pipeline.Surface.Tr.Whole.Records.BodyProbeRecorded
import Pipeline.Surface.Tr.Whole.Records.BodyStmtInterval
import Pipeline.Surface.Tr.Whole.Records.BodyActionChild
import Pipeline.Surface.Tr.Whole.Records.BodyBindingKnown

/-! F0019, #440. Isolate a failed visit in the selected request. The
positive witnesses use source syntax, recorded facts and budgets only.
Keep the unclassified recursive calls separate, with their actual error. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (Problem ScanCx site RequestRoots Root roots scan scanRoot stmtCost directValue
  stateScope boundVisit)
open BodyLimits.Failure (visit suffix rootCx charge rootRun expected immediate tested
  BindingIssue bindingCases Accepted restricted Eligible operandsRun)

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

inductive TailLimit (a : Cx) (x : Expr) : Bool → Nat → Span → BodyLimits.Tag → Prop where
  | predicate (why : ValueLimit a k x t) : TailLimit a x false k x.sp t
  | empty : TailLimit a x true 0 x.sp .bodyFuel
  | returned (plain : directValue x.k = true) (why : ValueLimit a k x t) :
      TailLimit a x true (k+1) x.sp t
  | dispatch (why : DispatchIssue a k x loc t) : TailLimit a x true (k+1) loc t

theorem TailLimit.rejects {loc} (why : TailLimit c e step n loc tag) :
    visit (d+2) c n (if step then .action e else .value e) ≠ .ok () := by
  cases why with
  | predicate bad => exact bad.rejects
  | empty =>
    obtain ⟨_,bad⟩ := BodyLimits.Failure.actionZero (c := c) (d := d+1) (e := e)
    exact fun ok => nomatch (ok.symm.trans bad)
  | returned plain bad =>
    rw [ite_eq_left rfl,BodyLimits.Failure.direct plain]
    exact bad.rejects
  | dispatch bad => exact bad.rejects (d := d+1)

def IsCall (x : Expr) : Prop := ∃ pos recv args, BodyLimits.Failure.CallForm x pos recv args

inductive TailRest (depth : Nat) (a : ScanCx) (x : Expr) (err : Problem) : Bool → Nat → Prop where
  | predicate (more : ValueRest a k x) : TailRest depth a x err false k
  | returned (plain : directValue x.k = true) (more : ValueRest a k x) :
      TailRest depth a x err true (k+1)
  | dispatch (edge : DispatchChild a k x child) (bad : Child.run (depth-1) child = .error err) :
      TailRest depth a x err true (k+1)
  | action (other : directValue x.k = false) (plain : ¬ IsCall x) : TailRest depth a x err true (k+1)

theorem tailFailure {selectedRoots} (hc : Check.checkModel g m true = .ok c.st)
    (selected : roots c.st = .ok selectedRoots)
    (bad : visit (d+2) c n (if step then .action e else .value e) = .error p) :
    (∃ loc t, Located c loc p ∧ p.kind = .limit t ∧ TailLimit c e step n loc t) ∨
      TailRest (d+2) c e p step n := by
  cases step with
  | false =>
    rcases valueFailure (d := d+1) (e := e) hc bad with ⟨loc,t,eq,why⟩ | more
    · exact .inl ⟨_,t,loc,eq,.predicate why⟩
    exact .inr (.predicate more)
  | true =>
    cases n with
    | zero =>
      obtain ⟨_,run⟩ := BodyLimits.Failure.actionZero (c := c) (d := d+1) (e := e)
      cases Except.error.inj (bad.symm.trans run)
      exact .inl ⟨_,_,⟨rfl,rfl,rfl⟩,rfl,.empty⟩
    | succ k =>
      cases plain : directValue e.k with
      | false =>
        by_cases call : IsCall e
        · obtain ⟨_,_,_,form⟩ := call
          rcases dispatchFailure (d := d+1) hc selected form bad with ⟨_,_,loc,eq,why⟩ | more
          · exact .inl ⟨_,_,loc,eq,.dispatch why⟩
          obtain ⟨_,edge,fail⟩ := more.child form
          exact .inr (.dispatch edge fail)
        exact .inr (.action plain call)
      | true =>
        rw [ite_eq_left rfl,BodyLimits.Failure.direct plain] at bad
        rcases valueFailure hc bad with ⟨loc,t,eq,why⟩ | more
        · exact .inl ⟨_,t,loc,eq,.returned plain why⟩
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
  have literal {j k} (bad : visit (j+1) c k (.value y) = .error p) : False := by
    rcases valueFailure hc bad with ⟨loc,_⟩ | rest
    · have eq : p.span.lo = p.span.lo+1 := congrArg Span.lo loc.site
      omega
    exact rest.more _ .boolean
  cases step with
  | false => exact literal (j := d+1) fail
  | true =>
    cases k with
    | zero =>
      obtain ⟨_,bad⟩ := BodyLimits.Failure.actionZero (c := c) (d := d+1) (e := y)
      have eq : p.span.lo = p.span.lo+1 :=
        congrArg (fun a => a.span.lo) (Except.error.inj (fail.symm.trans bad))
      omega
    | succ k =>
      rw [ite_eq_left rfl,BodyLimits.Failure.direct (e := y) rfl] at fail
      exact literal fail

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

section Operands
open BodyLimits.Failure (destination destinationRun rhs ordinary
  operands draw? boundKey drawDomain Maps mapPicks drawRun)
open BodyLimits (typed simple pattern)

variable {w : Option Check.Ty} {q : Pattern} {loc : Span}

inductive RhsLimit (a : Cx) (n : Nat) (e : Expr) : Option Check.Ty → BodyLimits.Tag → Prop where
  | value {w : Option Check.Ty} (plain : w.any mentionsNat = false) (why : ValueLimit a n e t) :
      RhsLimit a n e w t
  | conversion (nested : natNested t = true) (raw : (a.wantAtRec a.unit e.sp).isNone = true)
      (read : typed a e.sp = some src) (why : Comparison 64 src t) :
      RhsLimit a n e (some t) .natDepth
  | expected (nat : mentionsNat t = true) (why : ExpectedLimit a e (n-1) kind) :
      RhsLimit a n e (some t) kind

private theorem plainRhs (plain : w.any mentionsNat = false) :
    rhs d c n w e = visit d c n (.value e) := by
  cases w with
  | none => rfl
  | some t =>
    change mentionsNat t = false at plain
    simp [rhs,plain]

theorem RhsLimit.rejects (why : RhsLimit c n e w tag) :
    rhs (d+1) c n w e ≠ .ok () := by
  intro ok
  cases why with
  | value plain why => rw [plainRhs plain] at ok; exact why.rejects ok
  | conversion nested raw read why =>
    have nat := (Bool.and_eq_true _ _).mp nested |>.2
    simp only [rhs,nat,↓reduceIte,destinationRun,nested,raw,read,Bool.and_self] at ok
    obtain ⟨_,pass,_⟩ := BodyLimits.splitRun ok
    exact why.rejects pass
  | expected nat why =>
    simp only [rhs,nat,↓reduceIte,destinationRun] at ok
    split at ok
    · split at ok
      · exact why.rejects (BodyLimits.splitRun ok).choose_spec.2
      exact why.rejects ok
    exact why.rejects ok

structure PendingValue (d : Nat) (c : ScanCx) (n : Nat) (e : Expr) (p : Problem) : Prop where
  more : ValueRest c n e
  bad : visit d c n (.value e) = .error p

theorem rhsFailure (hc : Check.checkModel g m true = .ok c.st)
    (bad : rhs (d+1) c n w e = .error p) :
    (Located c e.sp p ∧ ∃ t, p.kind = .limit t ∧ RhsLimit c n e w t) ∨
    (∃ k, (k = n ∨ n-1 = k+1) ∧ PendingValue (d+1) c k e p) := by
  cases plain : w.any mentionsNat with
  | false =>
    rw [plainRhs plain] at bad
    rcases valueFailure hc bad with ⟨whereAt,t,kind,why⟩ | more
    · exact .inl ⟨whereAt,t,kind,.value plain why⟩
    exact .inr ⟨_,.inl rfl,more,bad⟩
  | true =>
    cases w with
    | none => contradiction
    | some t =>
      change mentionsNat t = true at plain
      simp only [rhs,plain,↓reduceIte,destinationRun] at bad
      split at bad
      case' isTrue yes =>
        split at bad
        case' h_1 src read =>
          rcases failedBind bad with fail | ⟨_,_,later⟩
          · obtain ⟨whereAt,kind,why⟩ := conversionFailure fail
            obtain ⟨nested,raw⟩ := (Bool.and_eq_true _ _).mp yes
            exact .inl ⟨whereAt,_,kind,.conversion nested raw read why⟩
          replace bad := later
      all_goals
        rcases expectedFailure hc bad with ⟨whereAt,tag,kind,why⟩ | ⟨k,room,_,more,fail⟩
        · exact .inl ⟨whereAt,tag,kind,.expected plain why⟩
        exact .inr ⟨k,.inr room,more,fail⟩

/-- Distinguish an ordinary binding from a generator and a bound
action. The two latter forms are only available in step position. -/
def Ordinary (a : Cx) (step : Bool) (e : Expr) : Prop :=
  step = true → draw? e = none ∧ boundKey a e = none

def bindFuel (step : Bool) (n : Nat) := n - (if step then 2 else 1)

theorem Ordinary.run (plain : Ordinary c step e) :
    operands d c n step q w e = ordinary d c (bindFuel step n) q w e := by
  cases step
  · rfl
  simp only [operands,↓reduceIte,(plain rfl).1,(plain rfl).2,bindFuel]

variable {key : String} {t : Check.Ty} {ps : List Check.Ty} {dom : Expr}

theorem boundRun (plain : draw? e = none) (hit : boundKey c e = some key)
    (sig : c.st.callables.get? key = some (.action ps t)) :
    operands d c n true q w e =
      (pattern c true (n-2) t q >>= fun _ => visit d c (n-1) (.action e)) := by
  simp only [operands,↓reduceIte,plain,hit,sig]

theorem drawValue (draw : draw? e = some dom) (plain : ¬ ∃ k v, Maps dom k v) :
    operands d c n true q w e = visit d c (n-1) (.value dom) := by
  simp only [operands,↓reduceIte,draw]
  rcases drawRun (dom := dom) (d := d) (c := c) (n := n-1) with ⟨_,run⟩ | ⟨k,v,shape,_⟩
  · exact run
  exact False.elim (plain ⟨k,v,shape⟩)

section Picks
open BodyLimits (budget enumeration)
open BodyLimits.Failure (picksRun)

/-- Both sets are visited at the original budget. Only a nonempty
closed domain visits the value set again after paying for each key. -/
inductive PickLimit (a : Cx) (fuel : Nat) (keys vals : Expr) : Span → BodyLimits.Tag → Prop where
  | keys (why : ValueLimit a (fuel-1) keys reason) : PickLimit a fuel keys vals keys.sp reason
  | vals (why : ValueLimit a (fuel-1) vals reason) : PickLimit a fuel keys vals vals.sp reason
  | unknown (miss : enumeration a keys = .error msg) :
      PickLimit a fuel keys vals keys.sp .openEnumeration
  | spent (size : enumeration a keys = .ok (.closed count)) (short : fuel-1 ≤ count) :
      PickLimit a fuel keys vals keys.sp .bodyFuel
  | last (size : enumeration a keys = .ok (.closed count)) (many : count > 0)
      (why : ExpectedLimit a vals (fuel-1-count) reason) :
      PickLimit a fuel keys vals vals.sp reason

variable {keys vals : Expr}

theorem PickLimit.rejects (why : PickLimit c n keys vals s tag) :
    mapPicks (d+1) c n keys vals ≠ .ok () := by
  intro pass
  rw [picksRun] at pass
  obtain ⟨_,dom,rest⟩ := BodyLimits.splitRun pass
  obtain ⟨_,ran,done⟩ := BodyLimits.splitRun rest
  cases why with
  | keys why => exact why.rejects dom
  | vals why => exact why.rejects ran
  | unknown miss => rw [miss] at done; contradiction
  | spent size short =>
    simp only [size,Nat.sub_eq_zero_of_le short] at done
    obtain ⟨_,bad,_⟩ := BodyLimits.splitRun done
    contradiction
  | last size many why =>
    simp only [size,many,↓reduceIte] at done
    exact why.rejects (BodyLimits.splitRun done).choose_spec.2

inductive PickRest (depth : Nat) (a : ScanCx) (fuel : Nat) (keys vals : Expr)
    (err : Problem) : Prop where
  | keys (bad : PendingValue depth a (fuel-1) keys err)
  | vals (bad : PendingValue depth a (fuel-1) vals err)
  | last (size : enumeration a keys = .ok (.closed count)) (many : count > 0)
      (cost : fuel-1-count = k+1) (slow : immediate a vals = false)
      (bad : PendingValue depth a k vals err)

theorem picksFailure (hc : Check.checkModel g m true = .ok c.st)
    (bad : mapPicks (d+1) c n keys vals = .error p) :
    (∃ loc t, Located c loc p ∧ p.kind = .limit t ∧ PickLimit c n keys vals loc t) ∨
    PickRest (d+1) c n keys vals p := by
  rw [picksRun] at bad
  rcases failedBind bad with fail | ⟨_,_,rest⟩
  · rcases valueFailure hc fail with ⟨whereAt,t,kind,why⟩ | more
    · exact .inl ⟨_,_,whereAt,kind,.keys why⟩
    exact .inr (.keys ⟨more,fail⟩)
  rcases failedBind rest with fail | ⟨_,_,done⟩
  · rcases valueFailure hc fail with ⟨whereAt,t,kind,why⟩ | more
    · exact .inl ⟨_,_,whereAt,kind,.vals why⟩
    exact .inr (.vals ⟨more,fail⟩)
  split at done
  · rename_i hit
    cases done
    exact .inl ⟨_,_,⟨rfl,rfl,rfl⟩,rfl,.unknown hit⟩
  · contradiction
  rename_i count hit
  rcases failedBind done with short | ⟨_,_,last⟩
  · unfold budget at short
    split at short <;> try contradiction
    rename_i zero
    have empty := eq_of_beq zero
    cases short
    exact .inl ⟨_,_,⟨rfl,rfl,rfl⟩,rfl,.spent hit (by omega)⟩
  split at last <;> try contradiction
  rename_i many
  rcases expectedFailure hc last with ⟨whereAt,t,kind,why⟩ | ⟨k,cost,slow,more,fail⟩
  · exact .inl ⟨_,_,whereAt,kind,.last hit many why⟩
  exact .inr (.last hit many cost slow ⟨more,fail⟩)

end Picks

inductive OperandLimit (a : ScanCx) (fuel : Nat) (mode : Bool)
    (pat : Pattern) (want : Option Check.Ty) (x : Expr) : Span → BodyLimits.Tag → Prop where
  | rhs (plain : Ordinary a mode x)
      (why : RhsLimit a (bindFuel mode fuel - 1) x want reason) :
      OperandLimit a fuel mode pat want x x.sp reason
  | pattern (plain : Ordinary a mode x) (unpack : (simple pat).isNone = true)
      (read : typed a x.sp = some raw)
      (why : PatternIssue a true (bindFuel mode fuel) raw pat atSite (.limit reason)) :
      OperandLimit a fuel mode pat want x atSite reason
  | draw {y : Expr} (act : mode = true) (hit : draw? x = some y)
      (plain : ¬ ∃ k v, Maps y k v) (why : ValueLimit a (fuel-1) y reason) :
      OperandLimit a fuel mode pat want x y.sp reason
  | maps (act : mode = true) (hit : draw? x = some y) (shape : Maps y k v)
      (why : PickLimit a (fuel-1) k v atSite reason) :
      OperandLimit a fuel mode pat want x atSite reason
  | bound (act : mode = true) (plain : draw? x = none) (hit : boundKey a x = some k)
      (sig : a.st.callables.get? k = some (.action args out))
      (why : PatternIssue a true (fuel-2) out pat atSite (.limit reason)) :
      OperandLimit a fuel mode pat want x atSite reason
  | action (act : mode = true) (plain : draw? x = none) (hit : boundKey a x = some k)
      (why : TailLimit a x true (fuel-1) atSite reason) :
      OperandLimit a fuel mode pat want x atSite reason

theorem OperandLimit.rejects (why : OperandLimit c n step q w e loc tag) :
    operands (d+2) c n step q w e ≠ .ok () := by
  intro pass
  cases why with
  | rhs plain why =>
    rw [plain.run] at pass
    unfold ordinary at pass
    obtain ⟨_,run,_⟩ := BodyLimits.splitRun pass
    exact why.rejects run
  | pattern plain unpack read why =>
    rw [plain.run] at pass
    unfold ordinary at pass
    obtain ⟨_,_,rest⟩ := BodyLimits.splitRun pass
    simp only [unpack,read,↓reduceIte] at rest
    exact why.rejects rest
  | draw act hit plain why =>
    subst step
    rw [drawValue hit plain] at pass
    exact why.rejects pass
  | maps act hit shape why =>
    subst step
    simp only [operands,↓reduceIte,hit,shape.run] at pass
    exact why.rejects pass
  | bound act plain hit sig why =>
    subst step
    rw [boundRun plain hit sig] at pass
    obtain ⟨_,run,_⟩ := BodyLimits.splitRun pass
    exact why.rejects run
  | action act plain hit why =>
    subst step
    obtain ⟨_,_,sig⟩ := boundSignature hit
    rw [boundRun plain hit sig] at pass
    obtain ⟨_,_,run⟩ := BodyLimits.splitRun pass
    exact why.rejects (d := d) run

def RhsRecorded (a : Cx) (mode : Bool) (x : Expr) : Prop :=
  (mode = true → draw? x = none) → (∃ t, typed a x.sp = some t) ∨
    (mode = true ∧ ∃ call last, ProbeAt a x call last)

inductive OperandRest (depth : Nat) (a : ScanCx) (fuel : Nat) (mode : Bool)
    (pat : Pattern) (want : Option Check.Ty) (x : Expr) (err : Problem) : Prop where
  | rhs (plain : Ordinary a mode x)
      (cost : k = bindFuel mode fuel - 1 ∨ bindFuel mode fuel - 1 - 1 = k+1)
      (more : PendingValue depth a k x err)
  | probe (act : mode = true) (gap : DispatchGap a x)
      (plain : Ordinary a mode x) (unpack : (simple pat).isNone = true)
      (miss : typed a x.sp = none) (whereAt : Located a x.sp err) (kind : err.kind = .missingRecord)
  | draw (act : mode = true) (hit : draw? x = some y) (plain : ¬ ∃ k v, Maps y k v)
      (more : PendingValue depth a (fuel-1) y err)
  | maps (act : mode = true) (hit : draw? x = some y) (shape : Maps y k v)
      (more : PickRest depth a (fuel-1) k v err)
  | action (act : mode = true) (plain : draw? x = none) (hit : boundKey a x = some k)
      (more : TailRest depth a x err true (fuel-1)) (bad : visit depth a (fuel-1) (.action x) = .error err)

theorem operandFailure {selectedRoots} (hc : Check.checkModel g m true = .ok c.st)
    (selected : roots c.st = .ok selectedRoots) (ok : Eligible c step q e)
    (known : BindingKnown q) (recorded : RhsRecorded c step e)
    (bad : operands (d+2) c n step q w e = .error p) :
    (∃ s t, Located c s p ∧ p.kind = .limit t ∧ OperandLimit c n step q w e s t) ∨
      OperandRest (d+2) c n step q w e p := by
  by_cases plain : Ordinary c step e
  · rw [plain.run] at bad
    unfold ordinary at bad
    rcases failedBind bad with fail | ⟨_,_,rest⟩
    · rcases rhsFailure hc fail with ⟨whereAt,t,kind,why⟩ | ⟨_,cost,more⟩
      · exact .inl ⟨_,_,whereAt,kind,.rhs plain why⟩
      exact .inr (.rhs plain cost more)
    split at rest <;> try contradiction
    rename_i unpack
    split at rest
    · rename_i raw read
      obtain ⟨s,whereAt,why⟩ := patternFailure rest
      rcases why.kinds with miss | ⟨t,kind⟩
      · rw [miss] at why
        exact False.elim (known why)
      rw [kind] at why
      exact .inl ⟨_,_,whereAt,kind,.pattern plain unpack read why⟩
    · rename_i miss
      cases rest
      rcases recorded (fun h => (plain h).1) with ⟨t,read⟩ | ⟨act,_,_,checked⟩
      · exact False.elim (miss t read)
      have gap := checked.gap selected act ok (plain act).1 (plain act).2
      exact .inr (.probe act gap plain unpack (by cases eq : typed c e.sp with
        | none => rfl
        | some t => exact False.elim (miss t eq)) ⟨rfl,rfl,rfl⟩ rfl)
  cases step
  · exact False.elim (plain (by intro h; contradiction))
  cases draw : draw? e with
  | some dom =>
    simp only [operands,↓reduceIte,draw] at bad
    rcases drawRun (dom := dom) (d := d+2) (n := n-1) (c := c) with
      ⟨simpleDom,run⟩ | ⟨k,v,shape,run⟩
    · rw [run] at bad
      rcases valueFailure hc bad with ⟨whereAt,t,kind,why⟩ | more
      · exact .inl ⟨_,_,whereAt,kind,.draw rfl draw simpleDom why⟩
      exact .inr (.draw rfl draw simpleDom ⟨more,bad⟩)
    rw [run] at bad
    rcases picksFailure hc bad with ⟨_,_,whereAt,kind,why⟩ | more
    · exact .inl ⟨_,_,whereAt,kind,.maps rfl draw shape why⟩
    exact .inr (.maps rfl draw shape more)
  | none =>
    cases hit : boundKey c e with
    | none => exact False.elim (plain fun _ => ⟨draw,hit⟩)
    | some k =>
      obtain ⟨_,_,sig⟩ := boundSignature hit
      rw [boundRun draw hit sig] at bad
      rcases failedBind bad with fail | ⟨_,_,rest⟩
      · obtain ⟨s,whereAt,why⟩ := patternFailure fail
        rcases why.kinds with miss | ⟨t,kind⟩
        · rw [miss] at why
          exact False.elim (known why)
        rw [kind] at why
        exact .inl ⟨_,_,whereAt,kind,.bound rfl draw hit sig why⟩
      rcases tailFailure (step := true) (e := e) hc selected rest with ⟨_,t,whereAt,kind,why⟩ | more
      · exact .inl ⟨_,_,whereAt,kind,.action rfl draw hit why⟩
      exact .inr (.action rfl draw hit more rest)

theorem OperandLimit.stops {ann sp ys tail} (ok : Eligible c step q e)
    (fit : Accepted c e (restricted c step e) ann w) (why : OperandLimit c n step q w e loc tag) :
    suffix (d+2) c n step (.let_ q ann e sp :: ys) tail ≠ .ok () := by
  intro pass
  rw [operandsRun ok fit] at pass
  obtain ⟨_,run,_⟩ := BodyLimits.splitRun pass
  exact why.rejects run

end Operands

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
  | binding (ok : Eligible c step q y) (fit : Accepted c y (restricted c step y) ann w)
      (more : OperandRest d c fuel step q w y p) : GuardRest d c step fuel p (.let_ q ann y sp)

/-- This is a premise of the local inversion only. At selected roots
the committed visit supplies guard types and checks binding patterns. -/
def GuardRead (a : Cx) (mode : Bool) : Stmt → Prop
  | .requireLet q y _ => ∃ ty, BodyLimits.typed a y.sp = some ty ∧ PatternKnown a q ty
  | .let_ q _ y _ => BindingKnown q ∧ RhsRecorded a mode y
  | .require .. => True

def GuardReads (rs : RequestRoots st) : Prop :=
  ∀ {j b r before x after y sp}, RootAt rs j b r →
    r.fn.body = .mk (before ++ x :: after) y sp → GuardRead (rootCx st r) b x

inductive StatementLimit (c : ScanCx) (step : Bool) (n : Nat) : Stmt → Span → BodyLimits.Tag → Prop where
  | guard (why : GuardLimit c n stmt loc t) : StatementLimit c step n stmt loc t
  | binding (why : BindingIssue c step q ann y loc t) :
      StatementLimit c step n (.let_ q ann y sp) loc t
  | operand (ok : Eligible c step q y) (fit : Accepted c y (restricted c step y) ann w)
      (why : OperandLimit c n step q w y loc t) : StatementLimit c step n (.let_ q ann y sp) loc t

theorem guardFailure {selectedRoots} (hc : Check.checkModel g m true = .ok c.st)
    (selected : roots c.st = .ok selectedRoots)
    (stop : Stops (d+2) c n step x p) (present : GuardRead c step x) :
    (∃ loc t, Located c loc p ∧ p.kind = .limit t ∧ StatementLimit c step n x loc t) ∨
      GuardRest (d+2) c step n p x := by
  cases x with
  | let_ q ann y sp =>
    rcases bindingCases c step q ann y with ready | ⟨loc,t,msg,why,fail⟩
    · obtain ⟨ok,w,fit⟩ := ready
      have fail := stop.failed hc fun _ _ => operandsRun ok fit
      rcases operandFailure hc selected ok present.1 present.2 fail with ⟨loc,t,whereAt,eq,why⟩ | more
      · exact .inl ⟨_,_,whereAt,eq,.operand ok fit why⟩
      exact .inr (.binding ok fit more)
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
  | operand {r : Root} (member : RootAt rs j b r)
      (body : r.fn.body = .mk (before ++ .let_ q ann v s :: after) y sp)
      (ok : Eligible (rootCx st r) b q v)
      (fit : Accepted (rootCx st r) v (restricted (rootCx st r) b v) ann w)
      (why : OperandLimit (rootCx st r) (afterPrefix b before) b q w v loc t) :
      RequestLimit rs (rootCx st r) loc t
  | tail {r : Root} {x : Expr} (member : RootAt rs j b r) (body : r.fn.body = .mk ys x sp)
      (why : TailLimit (rootCx st r) x b (afterPrefix b ys - 1) loc t) :
      RequestLimit rs (rootCx st r) loc t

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
  | operand member body active fit why =>
    have pass := member.scanned selected ok
    rw [rootRun body] at pass
    exact why.stops (d := 998) active fit (suffixAfter pass)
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
      (more : TailRest 1000 (rootCx st r) y p b (afterPrefix b ys - 1))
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
    · rcases guardFailure (d := 998) hc selected stop (reads first.member body) with ⟨loc,t,whereAt,eq,why⟩ | more
      · cases why with
        | guard why => exact .inl ⟨_,loc,t,whereAt,eq,.guard first.member body why⟩
        | binding why => exact .inl ⟨_,loc,t,whereAt,eq,.binding first.member body why⟩
        | operand ok fit why => exact .inl ⟨_,loc,t,whereAt,eq,.operand first.member body ok fit why⟩
      exact .inr (.statement first body prior stop more)
    rcases tailFailure (d := 998) (step := b) (e := y) hc selected last with ⟨_,t,loc,eq,why⟩ | more
    · exact .inl ⟨_,_,t,loc,eq,.tail first.member body why⟩
    exact .inr (.tail first body prior more last)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
