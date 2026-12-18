import Pipeline.Surface.Tr.Whole.Records.BodyBinderRequirements

/-! F0019, #440. Isolate the first failing statement at any depth,
including a nested block whose children all run at depth zero. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (ScanCx Problem stmtCost)
open BodyLimits.Failure (visit suffix expected tested)
section Isolate
variable {g : Graph} {m : String} {p : Problem} {c : ScanCx} {n d : Nat}
  {step : Bool} {x : Stmt} {e : Expr} {s : Span} {pat : Pattern}

/-- A statement that stops every continuation cannot have passed even
when all actual tails run out of fuel. Use a fresh diagnostic span. -/
theorem Stops.notCleared (hc : Check.checkModel g m true = .ok c.st)
    (stop : Stops d c n step x p) : ¬ Cleared d c n step [x] := by
  intro pass
  let s : Span := ⟨p.span.lo+1,p.span.lo+1⟩
  let y : Expr := .mk (.bool true) s
  have fail := stop [] y
  change suffix d c n step ([x] ++ []) y = .error p at fail
  rw [pass,BodyLimits.Failure.empty] at fail
  generalize n - _ - 1 = k at fail
  have literal {j k} (bad : visit j c k (.value y) = .error p) : False := by
    cases j with
    | zero =>
      have eq : p.span.lo = p.span.lo+1 :=
        congrArg (fun a => a.span.lo) (Except.error.inj (bad.symm.trans
          (show visit 0 c k (.value y) = .error ⟨.limit .bodyFuel,c.unit,c.key,s,"body depth"⟩ from rfl)))
      omega
    | succ j =>
      rcases valueFailure hc bad with ⟨loc,_⟩ | rest
      · have eq : p.span.lo = p.span.lo+1 := congrArg Span.lo loc.site
        omega
      exact rest.more _ .boolean
  cases step with
  | false => exact literal fail
  | true =>
    cases d with
    | zero =>
      have eq : p.span.lo = p.span.lo+1 :=
        congrArg (fun a => a.span.lo) (Except.error.inj (fail.symm.trans
          (show visit 0 c k (.action y) = .error ⟨.limit .bodyFuel,c.unit,c.key,s,"body depth"⟩ from rfl)))
      omega
    | succ d =>
      cases k with
      | zero =>
        obtain ⟨_,bad⟩ := BodyLimits.Failure.actionZero (c := c) (d := d) (e := y)
        have eq : p.span.lo = p.span.lo+1 :=
          congrArg (fun a => a.span.lo) (Except.error.inj (fail.symm.trans bad))
        omega
      | succ k =>
        rw [ite_eq_left rfl,BodyLimits.Failure.direct (e := y) rfl] at fail
        exact literal fail

theorem Stops.failed {x : Stmt} {op : BodyLimits.Result}
    (hc : Check.checkModel g m true = .ok c.st)
    (stop : Stops d c n step x p)
    (run : ∀ ys tail, suffix d c n step (x :: ys) tail =
      (op >>= fun _ => suffix d c (n - stmtCost step x) step ys tail)) :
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
    (stop : Stops d c n step (.require e s) p) :
    expected d c (n-1) e = .error p :=
  stop.failed hc fun _ _ => BodyLimits.Failure.guardRun

theorem Stops.matchGuard (hc : Check.checkModel g m true = .ok c.st)
    (stop : Stops d c n step (.requireLet pat e s) p) :
    tested d c (n-1) pat e = .error p :=
  stop.failed hc fun _ _ => BodyLimits.Failure.matchRun

end Isolate
open BodyLimits (typed simple)
open BodyLimits.Failure (operands rhs ordinary boundKey draw? Maps mapPicks drawRun)

namespace Requirements
variable {d n : Nat} {c : ScanCx} {p : Pattern} {x : Expr} {w : Option Check.Ty}
  {step : Bool} {keys vals : Expr}

def observed (c : ScanCx) (b : Bool) (n : Nat) (p : Pattern) (x : Expr) : Requirements Unit :=
  match typed c x.sp with
  | some ty => checkPattern c b n ty p
  | none => fault x.sp .missingRecord

def guardPattern (c : ScanCx) (n : Nat) (p : Pattern) (x : Expr) : Requirements Unit := do
  require (.job c n (.value x))
  observed c false n p x

theorem guardAccounts :
    Accounts d c (guardPattern c n p x) (tested d c n p x) := by
  unfold guardPattern tested
  apply Accounts.bind (Accounts.child rfl)
  intro _
  unfold observed
  cases typed c x.sp
  · exact Accounts.absent
  exact patternAccounts

def picks (c : ScanCx) (n : Nat) (keys vals : Expr) : Requirements Unit :=
  ⟨fun _ => True,fun z k => z = keys.sp ∧ ∃ tag, k = .limit tag ∧ PickFault c n keys tag,
   PickChild c n keys vals⟩

theorem picksAccounts :
    Accounts d c (picks c n keys vals) (mapPicks d c n keys vals) := by
  constructor
  · intro _ ok
    refine ⟨trivial,?_,fun _ edge => PickChild.passes edge ok⟩
    rintro _ _ ⟨_,_,_,why⟩
    exact why.rejects ok
  · exact fun _ _ => Subsingleton.elim _ _
  · intro p bad
    rcases pickCases bad with ⟨loc,tag,eq,why⟩ | ⟨child,edge,err⟩
    · exact .inl ⟨_,loc,⟨rfl,tag,eq,why⟩,.inr ⟨_,eq⟩⟩
    exact .inr (.inl ⟨child,edge,by cases edge <;> rfl,err⟩)

def input (c : ScanCx) (n : Nat) (w : Option Check.Ty) (x : Expr) : Child :=
  match w with
  | some t => if mentionsNat t then .argument c n t x else .job c n (.value x)
  | none => .job c n (.value x)

theorem inputAccounts :
    Accounts d c (require (input c n w x)) (rhs d c n w x) := by
  unfold input rhs
  cases w
  · exact Accounts.child rfl
  rename_i ty
  cases h : mentionsNat ty <;> simp only [h,Bool.false_eq_true,↓reduceIte]
  · exact Accounts.child (x := .job c n (.value x)) rfl
  exact Accounts.child (x := .argument c n ty x) rfl

def assign (c : ScanCx) (n : Nat) (p : Pattern) (w : Option Check.Ty) (x : Expr) :
    Requirements Unit := do
  require (input c (n-1) w x)
  if (simple p).isNone then observed c true n p x

theorem assignAccounts :
    Accounts d c (assign c n p w x) (ordinary d c n p w x) := by
  unfold assign ordinary
  apply Accounts.bind inputAccounts
  intro _
  apply branch
  · unfold observed
    cases typed c x.sp
    · exact Accounts.absent
    exact patternAccounts
  exact Accounts.pure _

/-- Identify an operand family without executing a visit. The map draw
witness records the two source arguments, even if a child fails before
the size probe is reached. -/
inductive OperandPlan (c : ScanCx) (n : Nat) (p : Pattern) (w : Option Check.Ty) (x : Expr) :
    Bool → Requirements Unit → Prop where
  | plain (ordinary : active = true → draw? x = none ∧ boundKey c x = none) :
      OperandPlan c n p w x active (assign c (n - (if active then 2 else 1)) p w x)
  | action (noDraw : draw? x = none) (hit : boundKey c x = some key)
      (sig : c.st.callables.get? key = some (.action ps ret)) :
      OperandPlan c n p w x true (do
        checkPattern c true (n-2) ret p
        require (.job c (n-1) (.action x)))
  | draw (hit : draw? x = some dom) (single : ¬ ∃ a b, Maps dom a b) :
      OperandPlan c n p w x true (require (.job c (n-1) (.value dom)))
  | maps (hit : draw? x = some dom) (shape : Maps dom left right) :
      OperandPlan c n p w x true (picks c (n-1) left right)

theorem operandPlan : ∃ req, OperandPlan c n p w x step req := by
  cases step
  · exact ⟨_,.plain (by intro h; contradiction)⟩
  cases hit : draw? x with
  | none =>
    cases action : boundKey c x with
    | none => exact ⟨_,.plain (fun _ => ⟨hit,action⟩)⟩
    | some key =>
      obtain ⟨_,_,sig⟩ := boundSignature action
      exact ⟨_,.action hit action sig⟩
  | some dom =>
    by_cases map : ∃ a b, Maps dom a b
    · obtain ⟨_,_,shape⟩ := map
      exact ⟨_,.maps hit shape⟩
    exact ⟨_,.draw hit map⟩

theorem OperandPlan.accounts {req : Requirements Unit} (plan : OperandPlan c n p w x step req) :
    Accounts d c req (operands d c n step p w x) := by
  cases plan with
  | plain ordinary =>
    cases step
    · exact assignAccounts
    simp only [operands,↓reduceIte,(ordinary rfl).1,(ordinary rfl).2]
    exact assignAccounts
  | action noDraw hit sig =>
    simp only [operands,↓reduceIte,noDraw,hit,sig]
    exact Accounts.bind patternAccounts (fun _ => Accounts.child (x := .job c (n-1) (.action x)) rfl)
  | draw hit single =>
    simp only [operands,↓reduceIte,hit]
    rename_i dom
    rcases drawRun (dom := dom) (d := d) (c := c) (n := n-1) with ⟨_,run⟩ | ⟨a,b,shape,_⟩
    · rw [run]
      exact Accounts.child rfl
    exact False.elim (single ⟨a,b,shape⟩)
  | maps hit shape =>
    simp only [operands,↓reduceIte,hit,shape.run]
    exact picksAccounts

open BodyLimits.Failure (Eligible Accepted restricted operandsRun bindingCases BindingIssue)
open BodyLimits (splitRun)
variable {g : Graph} {model : String} {err : Problem} {req : Requirements Unit}
  {stmt : Stmt} {ys : List Stmt} {tail : Expr}

inductive StatementPlan (c : ScanCx) (n : Nat) (step : Bool) : Stmt → Requirements Unit → Prop where
  | guard : StatementPlan c n step (.require y sp) (require (.expected c (n-1) y))
  | tested : StatementPlan c n step (.requireLet q y sp) (guardPattern c (n-1) q y)
  | rejected (why : BindingIssue c step q ann y loc tag) :
      StatementPlan c n step (.let_ q ann y sp) (fault loc (.limit tag))
  | let_ (ready : Eligible c step q y) (fit : Accepted c y (restricted c step y) ann want)
      (plan : OperandPlan c n q want y step r) :
      StatementPlan c n step (.let_ q ann y sp) r

theorem StatementPlan.passed (plan : StatementPlan c n step stmt req)
    (ok : suffix d c n step (stmt :: ys) tail = .ok ()) :
    (∀ z why, ¬ req.issue z why) ∧ ∀ child, req.needs child → child.run d = .ok () := by
  cases plan with
  | guard =>
    rw [BodyLimits.Failure.guardRun] at ok
    obtain ⟨_,pass,_⟩ := splitRun ok
    exact ⟨fun _ _ h => False.elim h,fun _ eq => Eq.symm eq ▸ pass⟩
  | tested =>
    rw [BodyLimits.Failure.matchRun] at ok
    exact (guardAccounts.ok (splitRun ok).choose_spec.1).2
  | rejected why => exact False.elim (why.rejects ok)
  | let_ ready fit plan =>
    rw [operandsRun ready fit] at ok
    exact (plan.accounts.ok (splitRun ok).choose_spec.1).2

/-- A statement may ask for the action expression or its operands.
Only a compound value visit directly enters a pure declaration. -/
private theorem StatementPlan.noReturn (plan : StatementPlan c n step stmt req)
    (h : ReturnFailure c.st req err) : False := by
  cases h with
  | tail _ _ _ _ edge _ _ _ _ =>
    have noObservation {b n p x child} : ¬ (observed c b n p x).needs child := by
      unfold observed
      split <;> exact fun bad => bad
    cases plan with
    | guard => cases edge
    | rejected => exact edge
    | tested =>
      rcases edge with eq | ⟨_,_,need⟩
      · cases eq
      exact noObservation need
    | let_ _ _ form =>
      cases form with
      | draw => cases edge
      | maps => cases edge
      | action =>
        rcases edge with bad | ⟨_,_,eq⟩
        · exact bad
        cases eq
      | plain =>
        rcases edge with eq | ⟨_,_,need⟩
        · unfold require input at eq
          split at eq
          · split at eq <;> cases eq
          cases eq
        split at need
        · exact noObservation need
        exact need

theorem stopAccounts (hc : Check.checkModel g model true = .ok c.st)
    (stop : Stops d c n step stmt err) :
    ∃ req, StatementPlan c n step stmt req ∧
      ((∃ s, Located c s err ∧ req.issue s err.kind ∧
        (err.kind = .missingRecord ∨ ∃ t, err.kind = .limit t)) ∨
      ∃ child, req.needs child ∧ child.state = c.st ∧ child.run d = .error err) := by
  cases stmt with
  | require y _ => exact ⟨_,.guard,.inr ⟨.expected c (n-1) y,rfl,rfl,stop.guard hc⟩⟩
  | requireLet q y sp =>
    refine ⟨_,.tested,?_⟩
    rcases guardAccounts.bad (stop.matchGuard hc) with localErr | child | ret
    · exact .inl localErr
    · exact .inr child
    exact False.elim ((StatementPlan.tested (sp := sp) (step := step)).noReturn ret)
  | let_ q ann y sp =>
    rcases bindingCases c step q ann y with ⟨ok,w,fit⟩ | ⟨loc,t,msg,why,fail⟩
    · obtain ⟨req,plan⟩ := operandPlan (c := c) (n := n) (p := q) (w := w) (x := y) (step := step)
      have bad := stop.failed hc fun _ _ => operandsRun ok fit
      refine ⟨req,.let_ ok fit plan,?_⟩
      rcases plan.accounts.bad bad with localErr | child | ret
      · exact .inl localErr
      · exact .inr child
      exact False.elim ((StatementPlan.let_ (sp := sp) ok fit plan).noReturn ret)
    have eq := (stop [] y).symm.trans (fail d n sp [] y)
    cases eq
    exact ⟨_,.rejected why,.inl ⟨_,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,.inr ⟨t,rfl⟩⟩⟩

end Requirements

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
