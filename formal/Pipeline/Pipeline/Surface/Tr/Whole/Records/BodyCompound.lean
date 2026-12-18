import Pipeline.Surface.Tr.Whole.Records.BodyBinderRequirements
import Pipeline.Surface.Tr.Whole.Records.BodyCalls

/-! F0019, #440. A comprehension or quantifier first checks its binders.
Only a nonempty sequence fold requires its projection and filter. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (Problem ScanCx simple keyMatches site budget)
open BodyLimits.Failure (visit charge valueSite)

namespace Requirements
variable {M : Type → Type} [Monad M] {c : ScanCx} {d n : Nat} {s : Span}
  {x key : Expr} {bs : List Binder} {filter : Option Expr} {seq : Bool}
  {q : Quant} {b : Block} {k : ExprKind}

def project (op : BinderOps c M) (n : Nat) (s : Span) (seq : Bool)
    (x : Expr) (bs : List Binder) (filter : Option Expr) : M Unit := do
  if !seq && bs.isEmpty then op.limit s .emptySetOf "set comprehension with zero binders"
  let reached ← domains op n (if seq then .sequence else .union) bs
  unless reached do return
  let last := n-bs.length-(if seq then 1 else 0)
  op.ask (.expected c last x) rfl
  if let some f := filter then op.ask (.expected c last f) rfl

def mapOf (op : BinderOps c M) (n : Nat) (key x : Expr) (bs : List Binder) : M Unit := do
  unless keyMatches key bs do op.limit key.sp .mapKey "expected binder name or ordered tuple"
  if let .tuple _ := key.k then
    let _ ← domains op n .union bs
    op.ask (.expected c (n-bs.length) key) rfl
    op.ask (.expected c (n-bs.length-1) x) rfl
  else
    let _ ← domains op (n+1) .set bs
    op.ask (.expected c n x) rfl

def quantify (op : BinderOps c M) (n : Nat) (s : Span) (q : Quant)
    (bs : List Binder) (b : Block) : M Unit := do
  match q with
  | .all | .exists_ =>
    let _ ← domains op n .set bs
    op.ask (.job c (n-bs.length-2) (.block false b)) rfl
  | .sum | .choose =>
    unless bs.length == 1 && bs.all (fun (.mk p _ _) => (simple p).isSome) do
      op.limit s .quantifierBinder "expected a single name"
    let _ ← domains op (n+1) (if q == .sum then .sum else .choose) bs
    op.ask (.job c (n-1) (.block false b)) rfl

theorem projectAccounts :
    Accounts d c (project (inputs c) n s seq x bs filter)
      (project (scans d c) n s seq x bs filter) := by
  unfold project
  apply branch stopped
  apply Accounts.bind domainsAccounts
  intro _
  apply branch
  · apply Accounts.bind Accounts.ask
    intro _
    cases filter
    · exact Accounts.pure _
    exact Accounts.ask
  exact Accounts.pure _

theorem mapAccounts :
    Accounts d c (mapOf (inputs c) n key x bs) (mapOf (scans d c) n key x bs) := by
  unfold mapOf
  apply branch
  case no => exact stopped
  split
  · exact Accounts.bind domainsAccounts (fun _ => Accounts.bind Accounts.ask (fun _ => Accounts.ask))
  exact Accounts.bind domainsAccounts (fun _ => Accounts.ask)

theorem quantAccounts :
    Accounts d c (quantify (inputs c) n s q bs b) (quantify (scans d c) n s q bs b) := by
  cases q
  all_goals first
    | exact Accounts.bind domainsAccounts (fun _ => Accounts.ask)
    | exact branch (Accounts.bind domainsAccounts (fun _ => Accounts.ask)) stopped

def plan (op : BinderOps c M) (n : Nat) (s : Span) (k : ExprKind) : M Unit :=
  match k with
  | .setOf e xs f => project op n s false e xs f
  | .seqOf e xs f => project op n s true e xs f
  | .mapOf a e xs => mapOf op n a e xs
  | .quant how xs body => quantify op n s how xs body
  | _ => calls op.toOps n s k

theorem planAccounts (form : CompoundForm k) :
    Accounts d c (plan (inputs c) n s k) (plan (scans d c) n s k) := by
  cases form with
  | call => exact callsAccounts (s := s) (k := .call _ _)
  | method => exact callsAccounts (s := s) (k := .method _ _ _)
  | field => exact callsAccounts (s := s) (k := .field _ _)
  | setOf | seqOf => exact projectAccounts
  | mapOf => exact mapAccounts
  | quant => exact quantAccounts

theorem valueAccounts (form : CompoundForm k) (clean : site c s = .ok ()) (room : charge c s < n) :
    Accounts d c (plan (inputs c) (valueBudget c n s) s k)
      (visit (d+1) c n (.value (.mk k s))) := by
  have paid : budget c s (n - charge c s) "expression" = .ok () := by
    simp [budget,Nat.ne_of_gt (Nat.sub_pos_of_lt room),pure,Except.pure]
  have eq : visit (d+1) c n (.value (.mk k s)) = (do
      site c s
      budget c s (n-charge c s) "expression"
      plan (scans d c) (valueBudget c n s) s k) := by
    cases form with
    | call => exact callsRun .call
    | field => exact callsRun .field
    | method => exact callsRun .method
    | _ => rfl
  rw [eq,clean,paid]
  exact planAccounts form

def forValue (c : ScanCx) (n : Nat) (s : Span) (k : ExprKind) :=
  plan (inputs c) (valueBudget c n s) s k

theorem passed (form : CompoundForm k)
    (ok : visit (d+1) c n (.value (.mk k s)) = .ok ()) :
    (∀ z why, ¬ (forValue c n s k).issue z why) ∧
      ∀ child, (forValue c n s k).needs child → child.run d = .ok () := by
  obtain ⟨clean,room⟩ := valueSite ok
  exact ((valueAccounts form clean room).ok ok).2

end Requirements

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
