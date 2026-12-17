import Pipeline.Surface.Tr.Whole.Records.AssumptionFrame

/-! Collect closed reads independently of the block grammar and of tr.
Failure is distinct from an empty walk. Each reference contributes its
own site before the reads of the selected binding. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Assumptions
open _root_.Surface
open Constants (Site Value)

def resolve (cx : Cx) (sp : Span) : Option Check.Res :=
  (BodyLimits.resolution cx sp).toOption.join

private def label (cx : Cx) (id : Nat) : SExpr → Option Nat
  | .mk (.path ⟨[_],sp⟩) _ => do
    let .atom tid i ← resolve cx sp | none
    guard (tid == id)
    return i
  | _ => none

/-- Record the caller and the remaining trDest budget before descending.
Only the closed binding forms of Constants.Source may end a chain. -/
def bindingSites (cs : List Constants.Binding) (cx : Cx) :
    Nat → SExpr → Option (Value × List Site)
  | 0,_ => none
  | _+1,.mk (.int n) _ => some (.number n,[])
  | _+1,.mk (.bool b) _ => some (.flag b,[])
  | _+1,.mk (.set xs) sp => do
    let some (.set (.def_ id)) := cx.tyAtRec cx.unit sp | none
    return (.labels id (← xs.mapM (label cx id)),[])
  | k+2,.mk (.path ⟨[x],sp⟩) _ => do
    match ← resolve cx sp with
    | .atom id i => return (.label id i,[])
    | .const key =>
      let fuel+2 := k | none
      guard (x.text == key && !cx.consts.contains key)
      let b ← cs.find? (fun b => b.key == key)
      let (v,tail) ← bindingSites cs (Constants.own cx b) fuel b.value
      return (v,⟨cx,sp,b,k,v⟩ :: tail)
    | _ => none
  | _,_ => none

/-- The two operands of division both go through trAt. Equality infers
the left operand. Calls reset lexical bindings but retain the active keys. -/
def expressionSites (cs : List Constants.Binding) (cx : Cx) :
    Nat → SExpr → Option (List Site)
  | k+3,.mk (.binary .eq l r) _ => do
    return (← expressionSites cs cx (k+1) l) ++ (← expressionSites cs cx k r)
  | k+3,.mk (.binary .div l r) _ => do
    return (← expressionSites cs cx k l) ++ (← expressionSites cs cx k r)
  | k+5,.mk (.call (.mk (.path p) _) []) _ => do
    let .fn key ← resolve cx p.span | none
    guard (!cx.active.contains key && (cx.recs.lookup key).isNone)
    let (f,u) ← cx.st.fnDefs.get? key
    let some (.fn [] _) := cx.st.callables.get? key | none
    guard (f.kind == .fn && f.selfParam.isNone && f.params.isEmpty)
    let .mk [] tail _ := f.body | none
    expressionSites cs (Constants.callee cx key u) k tail
  | k+2,e@(.mk (.path ⟨[x],sp⟩) _) => do
    match ← resolve cx sp with
    | .local_ n =>
      guard (n == x.text && (cx.locals.lookup n).isSome)
      return []
    | _ => return (← bindingSites cs cx (k+2) e).2
  | k,e => (bindingSites cs cx k e).map Prod.snd

def sourceSites (cs : List Constants.Binding) (st : Check.St) (r : Occurrence) :
    Option (List Site) := do
  let cx := r.cx st
  match r.decl.body with
  | .mk [] tail _ => expressionSites cs cx 998 tail
  | .mk [.let_ (.mk (.path ⟨[x],_⟩) _) none e _] tail _ =>
    return (← expressionSites cs cx 997 e) ++ (← expressionSites cs (cx.bind x.text) 997 tail)
  | _ => none

end Pipeline.Surface.Tr.Fragment.Whole.Records.Assumptions
