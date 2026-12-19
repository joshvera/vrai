import Pipeline.Surface.Tr.Whole.Records.BodyRequirements
import Pipeline.Surface.Tr.Whole.Records.BodySetInput

/-! F0019, #440. Requirements for binder patterns and domain probes.
A range endpoint uses its own recording unit, including in a union
probe that visits a type separately from the domain expression. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (Problem ScanCx DomainStep Mode simple typed enumeration)

namespace Requirements
variable {M : Type → Type} [Monad M] {c : ScanCx} {d n : Nat} {s : Span}
  {p : Pattern} {t : Check.Ty} {step : DomainStep}

def sizing (c : ScanCx) (s : Span) (n : Nat) (step : DomainStep) (t : Check.Ty) :
    Requirements Nat :=
  let a := Sizing.ofType c n step t
  ⟨fun m => a.result = .ok m,
   fun z k => z = s ∧ a.result = .error k,
   fun child => ∃ key fuel e u adj, (key,fuel) ∈ a.targets ∧
     c.st.boundExprs.get? key = some (e,u,adj) ∧ child = .job (endpoint c key u) fuel (.value e)⟩

structure BinderOps (c : ScanCx) (M : Type → Type) extends Ops c M where
  slot : Span → M Unit
  test : Nat → Check.Ty → Pattern → M Unit
  size : Span → Nat → DomainStep → Check.Ty → M Nat

def inputs (c : ScanCx) : BinderOps c Requirements where
  toOps := source c
  slot := fun s => ⟨fun _ => True,fun z k =>
    z = s ∧ k = .limit .siteConflict ∧ TypeConflict c s .pattern, fun _ => False⟩
  test := fun n t p => ⟨fun _ => True, PatternIssue c true n t p, fun _ => False⟩
  size := sizing c

def scans (d : Nat) (c : ScanCx) : BinderOps c (Except Problem) where
  toOps := actual d c
  slot := fun s => BodyLimits.typeSite c s .pattern
  test := BodyLimits.pattern c true
  size := BodyLimits.sizeOfDomain (valueAt d) c

theorem sizeAccounts :
    Accounts d c ((inputs c).size s n step t) ((scans d c).size s n step t) := by
  have a := Sizing.accounts (valueAt d) c s n step t
  constructor
  · intro m pass
    obtain ⟨eq,ok⟩ := a.ok pass
    refine ⟨eq,?_,?_⟩
    · rintro _ _ ⟨_,err⟩
      exact nomatch eq.symm.trans err
    rintro _ ⟨_,_,_,_,_,hit,read,rfl⟩
    exact ok hit read
  · exact fun h g => Except.ok.inj (Eq.trans (Eq.symm h) g)
  · intro p fail
    rcases a.bad fail with ⟨loc,err,valid⟩ | ⟨key,fuel,e,u,adj,hit,read,err⟩
    · exact .inl ⟨_,loc,⟨rfl,err⟩,valid⟩
    exact .inr (.inl ⟨_,⟨key,fuel,e,u,adj,hit,read,rfl⟩,rfl,err⟩)

theorem slotAccounts :
    Accounts d c ((inputs c).slot s) ((scans d c).slot s) := by
  constructor
  · intro _ ok
    exact ⟨trivial,fun _ _ h => TypeConflict.excluded ok h.2.2,fun _ h => False.elim h⟩
  · exact fun _ _ => Subsingleton.elim _ _
  · intro p bad
    obtain ⟨loc,eq,why⟩ := typeFailure bad
    exact .inl ⟨_,loc,⟨rfl,eq,why⟩,.inr ⟨_,eq⟩⟩

variable {b : Bool}

def checkPattern (c : ScanCx) (b : Bool) (n : Nat) (t : Check.Ty) (p : Pattern) :
    Requirements Unit := ⟨fun _ => True,PatternIssue c b n t p,fun _ => False⟩

theorem patternAccounts :
    Accounts d c (checkPattern c b n t p) (BodyLimits.pattern c b n t p) := by
  constructor
  · intro _ ok
    exact ⟨trivial,fun _ _ why => PatternIssue.rejects why ok,fun _ h => False.elim h⟩
  · exact fun _ _ => Subsingleton.elim _ _
  · intro p bad
    obtain ⟨_,loc,why⟩ := patternFailure bad
    exact .inl ⟨_,loc,why,why.kinds⟩

theorem testAccounts :
    Accounts d c ((inputs c).test n t p) ((scans d c).test n t p) :=
  patternAccounts

def domains (op : BinderOps c M) (fuel : Nat) (mode : Mode) (bs : List Binder) :
    M Bool := do
  let count := bs.length
  for (.mk p d s, i) in bs.zipIdx do
    let n := fuel - i
    op.pay s n "binder"
    if mode == .sequence && (simple p).isNone then op.limit s .sequenceBinder "expected a name"
    op.slot p.sp
    let some t := c.patTyRec c.unit p.sp | op.absent p.sp "binder type"
    op.check p.sp t
    if (simple p).isNone then op.test (n-1) t p
    match d with
    | .type _ =>
      -- A typed outer probe starts tyDom with more fuel than this path.
      -- For listed types it immediately falls back to the symbolic union.
      let size ← op.size s (n-2) .typeDom t
      if mode == .sequence && size == 0 then return false
    | .in_ e =>
      if let some (.seq _) := typed c e.sp then
        if mode == .sum then op.limit e.sp .sequenceSum "sum over Seq"
        if mode == .sequence then
          let .seq xs := e.k | op.limit e.sp .sequenceDomain "nonliteral sequence"
          if xs.isEmpty then return false
          for x in xs do op.ask (.job c (n-2) (.value x)) rfl
          continue
      op.ask (.job c (n-2) (.value e)) rfl
      -- trUnion probes the type separately from translating the domain.
      -- Exhaustion propagates even when the symbolic union would fit.
      if mode == .union && i+1 < count && c.toCx.closedValues t then
        discard <| op.size s (n-1) .tyDom t
      if mode == .sequence then
        match enumeration c e with
        | .error msg | .ok (.fallback msg) => op.limit e.sp .openEnumeration msg
        | .ok (.closed 0) => return false
        | .ok (.closed _) => pure ()
  return true

variable {mode : Mode} {bs : List Binder}

theorem domainsRun : BodyLimits.domains (valueAt d) c n mode bs =
    domains (scans d c) n mode bs := rfl

theorem domainsAccounts :
    Accounts d c (domains (inputs c) n mode bs) (domains (scans d c) n mode bs) := by
  unfold domains
  apply Accounts.bind
  case right => rintro ⟨_|_,_⟩ <;> exact Accounts.pure _
  apply Accounts.loop
  rintro ⟨⟨p,dom,s⟩,i⟩ _
  apply Accounts.bind Accounts.pay
  intro _
  apply branch stopped
  apply Accounts.bind slotAccounts
  intro _
  split
  case h_2 => exact noRecord
  rename_i t _
  apply Accounts.bind Accounts.check
  intro _
  apply branch
  case' yes => apply Accounts.bind testAccounts; intro _
  all_goals
    cases dom
    case type => exact Accounts.bind sizeAccounts (fun _ => branch (Accounts.pure _) (Accounts.pure _))
    rename_i e
    dsimp only
    split
    case' h_1 =>
      apply branch stopped
      apply branch
      · split
        case h_2 => exact stopped
        apply branch (Accounts.pure _)
        apply Accounts.bind
        · apply Accounts.loop
          exact fun _ _ => Accounts.bind Accounts.ask (fun _ => Accounts.pure _)
        exact fun _ => Accounts.pure _
    all_goals
      apply Accounts.bind Accounts.ask
      intro _
      apply branch
      case' yes =>
        apply Accounts.bind
        · unfold discard
          exact Accounts.bind sizeAccounts (fun _ => Accounts.pure _)
        intro _
      all_goals
        apply branch
        · split <;> first | exact stopped | exact Accounts.pure _
        exact Accounts.pure _

end Requirements

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
