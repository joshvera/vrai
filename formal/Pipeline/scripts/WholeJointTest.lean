import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Whole.Records.BindingChecks
import Pipeline.Surface.Tr.Whole.Records.AssumptionBlocks
import Pipeline.Surface.Tr.Whole.Records.JointLocal

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Joint.Controls
open _root_.Surface

#eval show Lean.CoreM Unit from do
  let audited := [``IndexedSplit.reconstruct,``IndexedSplit.interleave,``IndexedSplit.lookup,
    ``IndexedSplit.expansion,``IndexedSplit.assumptionItems,``IndexedSplit.fairValue,
    ``IndexedSplit.projected,``IndexedSplit.absent,``Projects.points,``Projects.flag,
    ``Projects.readings,``recorded_effective,``inspected_reachable,
    ``firstConflict_sound,``clear_excludes_hit,``Visits.run,``visits_of_success,
    ``Budget.padding_cut,``Budget.confirmed,``Visits.noUnsafe,``trace_screened,
    ``TraceCovered.confirmed,
    ``Visits.reachable,``TraceCovered.trace_eq,``TraceCovered.lookup,``uses_unique,
    ``Corresponds.length,``LocalRoots.bindings,``LocalRoots.closed,``LocalRoots.fairness]
  for thm in audited do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{thm} depends on {ax}"
  IO.println s!"Verified {audited.length} joint axiom reports"

private def raw (es : Whole2.Entries) (k : String) : Option Raw := do
  let [(.set n e sp,i)] := selectKey es.zipIdx k | none
  return ⟨i,n.span,e,sp⟩

private def shape (es : Whole2.Entries) : Except String Unit := do
  let names := es.map Check.modelKey
  unless names.eraseDups == names && es.all supported do throw "inventory"
  for k in keys do
    let value := raw es k
    unless (value.map (fun r => encExpr r.value)) == (settingIn es k).map encExpr do
      throw s!"projection {k}"
    if ["init","next"].contains k && value.isNone then throw "behavior"
    let some r := value | continue
    let e := r.value
    match k,e with
    | "deadlock",.mk (.bool _) _ | "fairness",.mk (.seq _) _ => pure ()
    | "fairness",_ | "deadlock",_ => throw "form"
    | "init",.mk (.path _) _ | "next",.mk (.path _) _ | "terminal",.mk (.path _) _ => pure ()
    | "init",_ | "next",_ | "terminal",_ => throw "form"
    | _,_ =>
      for x in listOf e do
        let .mk (.path _) _ := x | throw "form"

/-- Keep conflict priority observable even if another entry has an
invalid predicate or a malformed formula. This is a screen, not select. -/
private def inspect (g : Graph) (st : Check.St) : Except String Unit := do
  shape st.model.entries
  if let some w ← firstConflict g st 20000 then
    throw s!"conflict {w.pos.group} {w.pos.item}"
  let some state := st.stateTy | throw "state"
  for (i,e) in Constants.bindings st.model.entries do
    let .const x v _ := e | throw "binding"
    let some d := st.consts.get? x.text | throw "slot"
    unless slotOf st x.text == some i && d.fromModel && d.valueUnit == 0 &&
        d.value.map encExpr == some (encExpr v) do throw "slot"
  for w in entries st do
    let k := w.pos.group
    let .expr x := w.part | continue
    if k == "deadlock" || k == "properties" then continue
    let .mk (.path p) _ := x | throw "form"
    if k == "init" && p.segments.length == 1 then throw "free init"
    let some (.fn name) := resolve st w | throw "resolution"
    let some (f,0) := st.fnDefs.get? name | throw "definition"
    let some sig := st.callables.get? name | throw "signature"
    let wrong := s!"signature {k} {w.pos.item}"
    match k with
    | "init" | "next" =>
      unless BindingChecks.observedSite g st true p do throw "action"
    | "assumptions" =>
      let some file := g.files.head? | throw "source"
      let [id] := p.segments | throw "assumption owner"
      let [decl] := Assumptions.functions file id.text | throw "assumption source"
      let .fn [] .bool := sig | throw wrong
      unless id.text == name && encFnItem decl == encFnItem f &&
          f.selfParam.isNone && f.params.isEmpty do throw "assumption header"
    | "step_properties" | "step_constraints" =>
      unless Temporal.signature .step state sig do throw wrong
      unless Temporal.receiver .step f do throw "step header"
      Temporal.edge st x
    | _ =>
      unless Temporal.signature .state state sig do throw wrong
      unless BindingChecks.observedSite g st false p do throw "predicate"
  for w in entries st do
    match w.part with
    | .clause e => discard (Temporal.clause st 999 e)
    | .expr e => if w.pos.group == "properties" then Temporal.property st e
    | _ => pure ()

private def reads (g : Graph) (st : Check.St) : Except String (List Use) := do
  inspect g st
  let xs ← (trace g st 20000).mapError (fun err => s!"{st.model.name.text}: {repr err}")
  let ys ← (trace g st 40000).mapError (fun err => reprStr err)
  unless xs == ys do throw "allowance changed completed trace"
  if (trace g st 1).isOk || (firstConflict g st 1).isOk then throw "partial success"
  return xs

private def requests (xs : List Use) (k : String) := xs.filterMap fun u =>
  match u.payload with
  | .reference name => if u.pos.group == k && u.pos.path.isEmpty then some name else none
  | _ => none

private def checkMixed (g : Graph) (m : String) (n : Int) (stable : Nat) :
    Except String (List Use) := do
  let st ← Front.run g m
  let xs ← reads g st
  let closed := modelReads "assumptions" xs
  unless requests xs "assumptions" == ["good","other","good"] &&
      requests xs "properties" == ["Cell::goal","Cell::live","Cell::goal"] &&
      requests xs "invariants" == ["Cell::ok","Cell::ok"] &&
      closed.map (·.pos.item) == [0,1,2] &&
      closed.map (·.fuel) == [993,996,993] &&
      closed.all (fun u => u.payload == .constant "N" (some 2) (some n)) do
    throw s!"{m}: ordered references and binding sites {repr xs}"
  let t ← accept g m
  let expected := Assumptions.sourceResults Assumptions.Scalar.observe g m
  unless t.model.M.assumes.length == 3 && expected == some (Assumptions.outcomes t.model.M) &&
      t.model.M.fairness.length == 1 && t.props.map Prod.fst == ["goal","live","goal"] &&
      t.stabs.length == stable && t.leads.map Prod.fst == ["live"] &&
      t.model.M.deadlock == (m == "permuted") && t.ignored.isEmpty && t.propErrs.isEmpty do
    throw s!"{m}: translated groups"
  if m == "permuted" then
    unless t.terminalName == some "ok" && t.stepConstraintNames == ["edge"] &&
        t.constraintNames == ["ok"] do throw "singleton normalization"
  unless t.stepPropNames == (if m == "plain" then [] else ["edge"]) do throw "steps"
  return xs

private def replace (st : Check.St) (es : Whole2.Entries) : Check.St :=
  { st with model := { st.model with entries := es } }

private def rewriteList (st : Check.St) (key : String) (change : List SExpr → List SExpr) :=
  replace st (st.model.entries.map fun
    | e@(.set k (.mk (.seq xs) sp) loc) =>
      if k.text == key then .set k (.mk (.seq (change xs)) sp) loc else e
    | e => e)

private def requireError (answer : Except String Unit) (expected : String) : Except String Unit := do
  let .error msg := answer | throw s!"accepted {expected}"
  unless msg == expected do throw s!"expected {expected}, got {msg}"

private def temporalLookup (g : Graph) (xs : List Use) : Except String Unit := do
  let st ← Front.run g "joint"
  let some u := xs.find? (fun x => x.pos.group == "properties" && x.pos.item == 0 &&
      x.payload == .reference "Cell::ok") | throw "nested temporal reference"
  let ordinary : Key := (none,0,u.span.lo,u.span.hi)
  let inst := ("Cell::goal",0,u.span.lo,u.span.hi)
  let changed := { st with
    monoRes := st.monoRes.insert inst (.fn "Cell::bad"),
    resClash := st.resClash.insert (some "Cell::goal",0,u.span.lo,u.span.hi) }
  let same ← reads g changed
  unless u.lookupKey == some ordinary && same == xs do throw "temporal instance override"
  requireError (inspect g { changed with resClash := changed.resClash.insert ordinary })
    "conflict properties 0"

private def derivedLookup (g : Graph) (st : Check.St) (xs : List Use) : Except String Unit := do
  let some (f,0) := st.fnDefs.get? "Cell::quota" | throw "derived method"
  let .mk [] (.mk (.path p) _) _ := f.body | throw "derived body"
  let key := effective st (some "Cell::quota") 0 p.span
  let [read] := modelReads "constraints" xs | throw "derived read"
  unless xs.any (fun u => u.pos.group == "constraints" && u.payload == .call "Cell::quota") &&
      read.lookupKey == some key && read.active.head? == some "Cell::quota" &&
      read.fuel == 992 do throw "derived declaration not entered"
  let changed := { st with resClash := st.resClash.insert key }
  requireError (inspect g changed) "conflict constraints 0"
  let some hit ← firstConflict g changed 20000 | throw "missing clash inside derived method"
  unless query changed hit == some key do throw "wrong derived site"

private def collisions (g : Graph) : Except String Unit := do
  let st ← Front.run g "bad_constraint"
  let some (bad,0) := st.fnDefs.get? "Cell::bad" | throw "bad"
  let .mk [] (.mk (.path p) _) _ := bad.body | throw "bad path"
  let some (goal,0) := st.fnDefs.get? "Cell::goal" | throw "goal"
  let some (.mk (.seq [request]) _) := settingIn st.model.entries "properties" | throw "properties"
  let changed := { goal with body := .mk [] (.mk .hole goal.span) goal.span }
  let broken := { st with fnDefs := st.fnDefs.insert "Cell::goal" (changed,0) }
  unless (Temporal.property st request).isOk && !(Temporal.property broken request).isOk do
    throw "temporal mutation"
  let loc := p.span
  let ordinary : Key := (none,0,loc.lo,loc.hi)
  let h := st.resClash.insert ordinary
  for s in [broken,st] do
    requireError (inspect g { s with resClash := h }) "conflict constraints 1"
    let some w ← firstConflict g { s with resClash := h } 20000 | throw "missing clash"
    unless query s w == some ordinary do throw "different site"
  let inst := "Cell::bad"
  let mono := { st with monoRes := st.monoRes.insert (inst,0,loc.lo,loc.hi) (.const "N") }
  let overrideKey : Key := (some inst,0,loc.lo,loc.hi)
  requireError (inspect g { mono with resClash := h }) "signature constraints 1"
  requireError (inspect g { mono with resClash := st.resClash.insert overrideKey }) "conflict constraints 1"
  let some (unused,0) := st.fnDefs.get? "unused" | throw "unused"
  let .mk [] (.mk (.binary .eq (.mk (.path q) _) _) _) _ := unused.body | throw "unrelated"
  let unrelated := st.resClash.insert (none,0,q.span.lo,q.span.hi)
  requireError (inspect g { st with resClash := unrelated }) "signature constraints 1"

private def mutations (g : Graph) (xs : List Use) : Except String Unit := do
  let st ← Front.run g "joint"
  let es := st.model.entries
  let some e := es.find? (Requests.named "deadlock") | throw "deadlock"
  requireError (inspect g (replace st (es ++ [e]))) "inventory"
  let some (.mk (.path path) _) := settingIn es "init" | throw "init"
  let stale := { st with resAt := st.resAt.erase (0,path.span.lo,path.span.hi) }
  requireError (inspect g stale) "resolution"
  if (trace g stale 20000).isOk then throw "missing mandatory resolution"
  let some d := st.consts.get? "N" | throw "binding"
  let wrong := { d with value := some (.mk (.int 2) d.item.span) }
  requireError (inspect g { st with consts := st.consts.insert "N" wrong }) "slot"
  let fewer ← reads g (rewriteList st "assumptions" List.tail)
  unless requests fewer "assumptions" == ["other","good"] &&
      (modelReads "assumptions" fewer).length == 2 do throw "dropped occurrence"
  let swapped ← reads g (rewriteList st "properties" (fun ys => ys.drop 1 ++ ys.take 1))
  unless requests swapped "properties" == ["Cell::live","Cell::goal","Cell::goal"] do
    throw "goal order"
  let moved ← reads g (replace st es.reverse)
  for k in ["properties","assumptions","invariants"] do
    unless requests moved k == requests xs k do throw s!"whole group {k}"
  if moved == xs then throw "setting positions erased"
  let empty := rewriteList st "fairness" (fun _ => [])
  let broken := rewriteList st "fairness" (fun _ => [.mk .hole default])
  let a ← trFull empty
  let .error why := trFull broken | throw "accepted broken fairness"
  unless why == "translator: the model's fairness is not modelled (translator: fairness: not a list of fairness conditions)" &&
      a.model.M.fairness.isEmpty && a.ignored.isEmpty &&
      (inspect g empty).isOk && !(inspect g broken).isOk do
    throw "masked fairness failure"

private def gates (g : Graph) : Except String Unit := do
  let st ← Front.run g "permuted"
  let blockers := ["constraints","step_constraints","step_properties","terminal"]
  for keep in "" :: blockers do
    let only := replace st (st.model.entries.filter fun
      | .set k _ _ => !blockers.contains k.text || k.text == keep
      | _ => true)
    let t ← trFull only
    unless t.stabs.length == (if keep.isEmpty then 2 else 0) && t.leads.length == 1 do
      throw s!"stability gate {keep}"
  let s ← Front.run g "shadow"
  let shadow ← reads g s
  derivedLookup g s shadow
  let some (hidden,0) := s.fnDefs.get? "Cell::hidden" | throw "hidden"
  let .mk _ (.mk (.path localPath) _) _ := hidden.body | throw "hidden tail"
  let q := effective s (some "Cell::hidden") 0 localPath.span
  requireError (inspect g { s with resClash := s.resClash.insert q }) "conflict invariants 0"
  unless (modelReads "invariants" shadow).map (·.pos.item) == [1] &&
      requests shadow "invariants" == ["Cell::hidden","Cell::ok","Cell::hidden"] &&
      requests shadow "assumptions" == ["good","let_good"] do throw "shadowed repeated reference"
  let typed ← accept g "typed"
  let retains := fun (names : List String) => names == [typesName] &&
    names.length == typed.model.M.invs.length
  unless retains typed.invNames && !retains typed.invNames.tail do throw "generated invariant"

/- Independent of Work, its traversal and its budgets. Enumerate the
original entries using the local frame rules, including negative fixtures
before signature screening. An unhandled fixture shape fails the check. -/
namespace Budgets

private def bindings (g : Graph) (st : Check.St) : Option (List Constants.Binding) := do
  let file ← g.files.head?
  (Constants.bindings st.model.entries).mapM fun (i,e) => do
    let .const n v sp := e | none
    let item ← (Constants.declarations file).find? (·.name.text == n.text)
    let t ← st.constTys.get? n.text
    return ⟨i,n,v,sp,item,t⟩

-- Constants.Walk.field consumes four units. A receiver by itself has no reads.
private def action (cs : List Constants.Binding) (st : Check.St) (ref : SExpr)
    (tailFuel : Nat) : Option (List Constants.Site) := do
  let (f,u,key) ← (refFn st ref).toOption
  let cx : Cx := { st, unit := u, key, fn := f.name.text }
  let .mk stmts e _ := f.body
  match stmts with
  | [.let_ (.mk (.path ⟨[x],_⟩) _) none
      (.mk (.call (.mk (.path ⟨[op],_⟩) _) [.mk _ (.mk (.set [v]) _)]) _) _] =>
    guard (op.text == "one_of")
    let .mk (.struct _ [] [(_,some tail)] none) _ := e | none
    -- trBlockA passes 999 to the set and the remainder. The set calls
    -- trListAt 998, then trAt 997. Also check the bound local in the tail.
    return (← Assumptions.expressionSites cs cx 996 v) ++
      (← Assumptions.expressionSites cs (cx.bind x.text) 993 tail)
  | [] => pure ()
  | _ => failure
  match e with
  | .mk .selfValue _ => return []
  | .mk (.struct _ [] [(_,some v)] none) _ =>
    return (← Assumptions.bindingSites cs cx (tailFuel - 4) v).2
  | _ => none

-- Extend the local scalar walk only for receiver fields. A derived
-- method enters inlineFn directly and finishes in an empty trBlock.
private def operand (cs : List Constants.Binding) (cx : Cx) (k : Nat) (e : SExpr) :
    Option (List Constants.Site) := do
  let .mk (.field base id) _ := e | Assumptions.expressionSites cs cx k e
  match base with
  | .mk .selfValue _ => pure ()
  | .mk (.path p) _ =>
    let some (.local_ _) := cx.resAtRec cx.unit p.span | none
    pure ()
  | _ => failure
  let ty ← cx.tyAtRec cx.unit base.sp
  let some key := cx.derivedKey ty id.text | return []
  let (f,u) ← cx.st.fnDefs.get? key
  let .mk [] body _ := f.body | none
  Assumptions.expressionSites cs (Constants.callee cx key u) (k - 4) body

private def predicate (cs : List Constants.Binding) (st : Check.St) (ref : SExpr) :
    Option (List Constants.Site) := do
  let (f,u,key) ← (refFn st ref).toOption
  let cx : Cx := { st, unit := u, key, fn := f.name.text }
  match f.body with
  | .mk [] (.mk (.binary .eq l r) _) _ =>
    return (← operand cs cx 996 l) ++ (← operand cs cx 995 r)
  | .mk [] e _ => operand cs cx 998 e
  | .mk [.let_ (.mk (.path ⟨[x],_⟩) _) none e _] tail _ =>
    return (← operand cs cx 997 e) ++ (← operand cs (cx.bind x.text) 997 tail)
  | _ => none

-- Temporal.FormulaTree.one invokes trAt 1000. A predicate reference
-- instead enters statePredFn with a fresh block budget.
private def formula (cs : List Constants.Binding) (cx : Cx) : Nat → SExpr → Option (List Constants.Site)
  | 0,_ => none
  | n+1,e => do
    match e with
    | .mk (.path _) _ => predicate cs cx.st e
    | .mk (.closure [.mk x _ _] body) _ =>
      let inner := cx.bindVar x.text "self"
      -- A typed fn has an explicit block. The direct trProp controls
      -- also exercise the same expression without that block.
      let (fuel,term) : Nat × SExpr := match body with
        | .mk (.block (.mk [] tail _)) _ => (997,tail)
        | _ => (999,body)
      match term with
      | .mk (.binary .in_ lhs (.mk (.range lo hi _) _)) _ =>
        -- trBinary checks all three arguments directly with trAt.
        return (← operand cs inner (fuel - 3) lhs) ++ (← operand cs inner (fuel - 3) lo) ++
          (← operand cs inner (fuel - 3) hi)
      | .mk (.method (.mk (.map [(.mk (.int _) _,.mk (.int _) _)]) _) m [.mk _ v]) _ =>
        guard (m.text == "contains_key")
        Assumptions.expressionSites cs inner (fuel - 3) v
      | _ => Assumptions.expressionSites cs inner fuel term
    | .mk (.call (.mk (.path ⟨[op],_⟩) _) args) _ =>
      guard (["always","eventually","leads_to"].contains op.text)
      return (← args.mapM fun (.mk _ a) => formula cs cx n a).flatten
    | _ => none

private def localSites (cs : List Constants.Binding) (st : Check.St) (k : String) (e : SExpr) :
    Option (List Constants.Site) := do
  match k with
  | "deadlock" => return []
  | "init" | "next" => action cs st e 998 -- Constants.Action
  | "assumptions" =>
    let .mk (.path ⟨[id],loc⟩) sp := e | none
    let (f,_,_) ← (refFn st e).toOption
    Assumptions.sourceSites cs st ⟨id,loc,sp,f⟩
  | "properties" =>
    let (f,u,key) ← (refFn st e).toOption
    let .mk [] body _ := f.body | none
    formula cs { st, unit := u, key, fn := f.name.text } 400 body
  | "fairness" =>
    let .mk (.call _ [.mk none a]) _ := e | none
    -- Clause.path starts inlineA 1000, then bindParamsA 999,
    -- trBlockA 998, trA 997 and tr 996.
    action cs st a 996
  | "constraints" | "invariants" | "step_constraints" | "step_properties" | "terminal" =>
    predicate cs st e
  | _ => none

private structure ReadAt where
  group : String
  entry : Nat
  item : Nat
  unit : Nat
  span : Span
  caller : String
  key : String
  slot : Option Nat
  fuel : Nat
  deriving BEq, Repr

private def expected (g : Graph) (st : Check.St) : Except String (List ReadAt) := do
  let some cs := bindings g st | throw "binding inventory"
  unless st.boundExprs.isEmpty do throw "unhandled fixture bounds"
  let mut out := []
  for b in cs do
    let cx : Cx := { st, unit := 0, fn := "", consts := [b.key] }
    let some (_,sites) := Assumptions.bindingSites cs cx 1000 b.value | throw "binding sites"
    for s in sites do
      out := out ++ [ReadAt.mk "binding" b.pos 0 s.cx.unit s.sp s.cx.key s.binding.key
        (some s.binding.pos) (s.fuel + 2)]
  let es := st.model.entries.zipIdx
  let actions := ["init","next"]
  let first := actions.flatMap fun k => es.filter fun x => Requests.named k x.1
  let others := es.filter fun x => !(actions.any fun k => Requests.named k x.1)
  for (entry,i) in first ++ others do
    let .set k v _ := entry | continue
    for (e,j) in (listOf v).zipIdx do
      let some sites := localSites cs st k.text e |
        throw s!"{st.model.name.text}: no local rule for {k.text}[{j}]"
      for s in sites do
        out := out ++ [ReadAt.mk k.text i j s.cx.unit s.sp s.cx.key s.binding.key
          (some s.binding.pos) (s.fuel + 2)]
  return out

private def actual (xs : List Use) : List ReadAt := xs.filterMap fun u =>
  match u.payload with
  | .constant k slot _ => some ⟨u.pos.group,u.pos.entry,u.pos.item,u.unit,u.span,u.caller,k,slot,u.fuel⟩
  | _ => none

/-- The checker accepts contains_key but does not expose Set.contains.
Exercise that translator arm separately on the same recorded argument and
closure. Change only the receiver, its type, and the method name. -/
private def setContains (g : Graph) (st : Check.St) : Except String Unit := do
  let key := "Cell::member"
  let some (f,u) := st.fnDefs.get? key | throw "missing method fixture"
  let .mk [] (.mk (.call op [.mk none (.mk (.closure ps
      (.mk (.method (.mk (.map [(one,_)]) recv) m args) body)) clo)]) outer) loc :=
    f.body | throw "method fixture shape"
  let call := _root_.Surface.Expr.mk (.method (.mk (.set [one]) recv) { m with text := "contains" } args) body
  let tail := _root_.Surface.Expr.mk (.call op [.mk none (.mk (.closure ps call) clo)]) outer
  let changed := { f with body := .mk [] tail loc }
  let probe := { st with
    fnDefs := st.fnDefs.insert key (changed,u)
    tyAt := st.tyAt.insert (u,recv.lo,recv.hi) (.set .int)
    monoTy := st.monoTy.insert (key,u,recv.lo,recv.hi) (.set .int) }
  let some (.mk (.seq [_,_,ref]) _) := settingIn st.model.entries "properties" |
    throw "missing method request"
  let (_,S) ← stateOf probe
  discard (trProp probe S ref)
  let xs ← (trace g probe 20000).mapError (fun why => reprStr why)
  let [read] := (modelReads "properties" xs).filter (·.pos.item == 2) |
    throw "missing contains read"
  unless read.fuel == 996 do throw "contains argument budget"
  let some q := read.lookupKey | throw "missing argument key"
  -- A different request must not borrow this observation.
  if Budget.confirms probe { read.pos with item := 1 } read.caller q read.fuel then
    throw "accepted a read from a different item"
  for wrong in [read.fuel - 1,read.fuel + 1] do
    if Budget.confirms probe read.pos read.caller q wrong then
      throw s!"accepted wrong candidate {wrong}"
  -- Reuse one recorded site as both operands of equality. trBinary
  -- charges different budgets on the two sides. Replaying the first
  -- hit for both positions would silently give the wrong second answer.
  let [.mk _ arg] := args | throw "missing constant argument"
  let eq : SExpr := .mk (.binary .eq arg arg) body
  let both : SExpr := .mk (.call op [.mk none (.mk (.closure ps eq) clo)]) outer
  let repeated := { f with body := .mk [] both loc }
  let alias := { st with fnDefs := st.fnDefs.insert key (repeated,u) }
  discard (trProp alias S ref)
  let .error (.ambiguous p) := trace g alias 20000 | throw "aliased lookup escaped"
  unless p.group == "properties" && p.item == 2 do throw "wrong ambiguous read"

/-- The current parser wraps the body of fn(s: Cell) in a block.
Exercise the expression-only translator inputs as well, keeping the
same recorded names, types, arguments and request positions. -/
private def directClosures (g : Graph) (st : Check.St) : Except String Unit := do
  let mut defs := st.fnDefs
  for key in ["Cell::captured","Cell::ranged","Cell::member"] do
    let some (f,u) := defs.get? key | throw s!"missing {key}"
    let .mk [] (.mk (.call op [.mk none (.mk (.closure ps
        (.mk (.block (.mk [] term _)) _)) clo)]) outer) loc :=
      f.body | throw s!"expected typed closure with block in {key}"
    let tail : SExpr := .mk (.call op [.mk none (.mk (.closure ps term) clo)]) outer
    defs := defs.insert key ({ f with body := .mk [] tail loc },u)
  let direct := { st with fnDefs := defs }
  let some (.mk (.seq refs) _) := settingIn st.model.entries "properties" |
    throw "missing direct properties"
  let (_,S) ← stateOf direct
  for ref in refs do
    discard (trProp direct S ref)
  let xs ← (trace g direct 20000).mapError (fun why => reprStr why)
  unless actual xs == (← expected g direct) &&
      (modelReads "properties" xs).map Use.fuel == [997,996,996] do
    throw "direct closure budgets"
  setContains g direct

def differential (g : Graph) : Except String Unit := do
  unless g.models.length == 10 do throw "joint fixture model count"
  let mut count := 0
  for m in g.models do
    let st ← (Front.run g m).mapError (fun why => s!"{m}: {why}")
    let want ← expected g st
    let xs ← (trace g st 20000).mapError (fun why => s!"{m}: {repr why}")
    let got := actual xs
    unless got == want do throw s!"{m}: local reads {repr want}, joint reads {repr got}"
    count := count + want.length
    if m == "shadow" then
      directClosures g st
      let group := fun k => (want.filter (·.group == k)).map ReadAt.fuel
      unless group "assumptions" == [993,997] && group "properties" == [995,994,994] &&
          group "next" == [996] &&
          group "fairness" == [992] do throw "missing budget reproducers"
  unless count == 60 do throw s!"expected 60 source reads, found {count}"

end Budgets

/-- These are translatable models. Refusing the source or silently
omitting a read would mask the error in the trace. -/
private def result (g : Graph) (name : String) : Except String (Except Problem (List Use)) := do
  let st ← Front.run g name
  discard (trFull st)
  return trace g st 20000

def inconclusive (g : Graph) : Except String Unit := do
  for (name,group) in [("constructors","invariants"),("choices","next"),("nested","invariants")] do
    match ← result g name with
    | .error (.inconclusive p) =>
      unless p.group == group && p.item == 0 && !p.path.isEmpty do
        throw s!"{name}: wrong refusal site {repr p}"
    | .error why => throw s!"{name}: wrong refusal {repr why}"
    | .ok xs => throw s!"{name}: unexpected budgets {repr ((modelReads group xs).map Use.fuel)}"
  -- The same graph also has a direct read and unreachable retrying declarations.
  let .ok direct ← result g "direct" | throw "unreachable declarations blocked a direct read"
  unless (modelReads "invariants" direct).map Use.fuel == [998] do
    throw "wrong direct sibling budget"

def exercise (g : Graph) : Except String Unit := do
  Budgets.differential g
  let xs ← checkMixed g "joint" 1 0
  temporalLookup g xs
  let plain ← checkMixed g "plain" 2 2
  if (modelReads "assumptions" xs).map Use.payload ==
      (modelReads "assumptions" plain).map Use.payload then throw "sibling binding"
  discard (checkMixed g "permuted" 1 0)
  for (m,why) in [("free","free init"),("named","step header"),
      ("bad_constraint","signature constraints 1"),("bad_invariant","signature invariants 1"),
      ("bad_edge","signature step_properties 1")] do
    let st ← Front.run g m
    requireError (inspect g st) why
  collisions g
  mutations g xs
  gates g

end Pipeline.Surface.Tr.Fragment.Whole.Records.Joint.Controls

def main : List String → IO Unit
  | [path,extra] => do
    let g ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path) >>= Surface.decodeGraph)
    IO.ofExcept (Pipeline.Surface.Tr.Fragment.Whole.Records.Joint.Controls.exercise g)
    let v ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile extra) >>= Surface.decodeGraph)
    IO.ofExcept (Pipeline.Surface.Tr.Fragment.Whole.Records.Joint.Controls.inconclusive v)
    IO.println "Checked 3 inconclusive visit traces and 1 direct sibling"
    IO.println "Matched 60 constant read budgets against local rules across 10 models"
    IO.println "Checked joint split, clash priority, occurrence traces and retention controls on 10 models"
  | _ => throw <| IO.userError "expected both exported joint fixtures"
