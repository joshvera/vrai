import Pipeline.Surface.Tr.Whole.Records.TemporalSyntax

/-! F0019 / #449. Source edges shared by conflict discovery and occurrence
tracing. In particular discovering a declaration does not test its signature,
and walking a quantifier does not enumerate its domain. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Joint
open _root_.Surface

abbrev Key := Option String × Nat × Nat × Nat

/-- Same key as Cx.resAtRec. A missing instance entry uses ordinary
history even when the current declaration is an instance. -/
def effective (st : Check.St) (inst : Option String) (u : Nat) (s : Span) : Key :=
  let owner := inst.filter fun k => (st.monoRes.get? (k,u,s.lo,s.hi)).isSome
  (owner,u,s.lo,s.hi)

def recorded (st : Check.St) : Key → Option Check.Res
  | (none,u,l,h) => st.resAt.get? (u,l,h)
  | (some k,u,l,h) => st.monoRes.get? (k,u,l,h)

theorem recorded_effective (cx : Cx) (u : Nat) (s : Span) :
    recorded cx.st (effective cx.st (some cx.key) u s) = cx.resAtRec u s := by
  unfold Cx.resAtRec effective
  cases h : cx.st.monoRes.get? (cx.key,u,s.lo,s.hi) <;>
    simp only [Option.filter,h,Option.isSome,Bool.false_eq_true,↓reduceIte,recorded,Option.orElse]

inductive Part where
  | expr (e : SExpr)
  | block (b : SBlock)
  | ty (t : _root_.Surface.TypeExpr)
  | pat (p : _root_.Surface.Pattern)
  | domain (b : SBinder)
  | entry (e : _root_.Surface.ModelEntry)
  | clause (e : SExpr)

structure Position where
  group : String
  entry : Nat
  item : Nat
  path : List Nat := []
  deriving BEq, Repr

/-- The entry point determines the remaining budget. In particular an
action can delegate to tr, whereas an inline action first binds parameters. -/
inductive Mode where
  | behavior | predicate | property | trTemp | trFairIn
  | tr | trAt | trDest | trLetValue | trBlock | trBlockAt
  | trA | inlineA | trBlockA | inlineFn | choice
  deriving BEq, Hashable

abbrev Stamp := String × Nat × Nat × Nat × Option String × Mode

structure Work where
  part : Part
  pos : Position
  unit : Nat := 0
  inst : Option String := none
  mode : Mode := .tr
  scope : List Span := []
  active : List String := []
  fuel : Nat := 1000
  stamp : Option Stamp := none
  /-- A named temporal predicate starts a fresh trBlockAt. Distinguish
  its internal path from the path of the formula referring to it. -/
  restart : Option (String × Nat) := none

def Work.temporal (w : Work) := w.mode == .property || w.mode == .trTemp

def Work.cx (w : Work) (st : Check.St) : Cx :=
  { st, unit := w.unit, fn := "", key := w.inst.getD "" }

def Work.enter (w : Work) (mode : Mode) (fuel : Nat) (part : Part) : Work :=
  { w with part, mode, fuel, stamp := none }

def Work.child (w : Work) (p : Part) := w.enter w.mode (w.fuel - 1) p

/-- Normalize wrappers without manufacturing additional source sites.
The stored fuel is the argument of the function visiting the expression. -/
def Work.expression (w : Work) (st : Check.St) (mode : Mode) (fuel : Nat) (e : SExpr) : Work :=
  let value := fun k => w.enter .tr k (.expr e)
  match mode with
  | .trAt | .trLetValue => value (fuel - 1)
  | .trDest => value (fuel - 2) -- trDest → trAt → tr
  | .trA =>
    match e with
    | .mk (.any ..) _ | .mk (.if_ ..) _ | .mk (.block ..) _
    | .mk (.match_ ..) _ | .mk (.random ..) _ => w.enter .trA fuel (.expr e)
    | _ =>
      if (calledAction (w.cx st) e).isSome then w.enter .inlineA (fuel - 1) (.expr e)
      else value (fuel - 1)
  | _ => w.enter mode fuel (.expr e)

/-- inlineA / inlineFn consume one unit, then bindParams[A] consumes
one for each argument and one more on the empty list. -/
def Work.body (w : Work) (mode : Mode) (fuel : Nat) (f : SFn) : Work :=
  match mode with
  | .trBlockAt => w.enter .trBlock (fuel - 1) (.block f.body)
  | .inlineA => w.enter .trBlockA (fuel - 1 - (f.params.length + 1)) (.block f.body)
  | .inlineFn => w.enter .trBlock (fuel - 1 - (f.params.length + 1)) (.block f.body)
  | _ => w.enter mode fuel (.block f.body)

def Work.number (w : Work) (xs : List Work) : List Work :=
  xs.zipIdx.map fun (x,i) => { x with pos := { w.pos with path := w.pos.path ++ [i] } }

private def argExpr : SArg → SExpr
  | .mk _ x => x

private def blockKids (st : Check.St) (w : Work) : SBlock → List Work
  | .mk [] x _ =>
    match w.mode with
    | .trBlockA => [w.expression st .trA (w.fuel - 1) x]
    | .trTemp | .trFairIn => [w.expression st w.mode w.fuel x]
    | _ => [w.expression st .tr (w.fuel - 1) x]
  | .mk (s::ss) x sp =>
    let fuel := w.fuel - 1
    let tail := Part.block (.mk ss x sp)
    let rest := w.enter w.mode fuel tail
    match s with
    | .require e _ => [w.expression st .trAt fuel e,rest]
    | .let_ p t e loc =>
      let action := w.mode == .trBlockA
      -- trBlockA enters the set and the continuation directly for one_of.
      let choice := action && (match p,e with
        | .mk (.path ⟨[_],_⟩) _,.mk (.call (.mk (.path ⟨[op],_⟩) _) [_]) _ =>
          op.text == "one_of"
        | _,_ => false)
      let k := if action && !choice then fuel - 1 else fuel -- trLet
      let value := if choice then w.enter .choice k (.expr e)
        else if action && (calledAction (w.cx st) e).isSome then
          w.expression st .inlineA k e
        else
          let dest := t.any fun ty => match (w.cx st).letAnnotation ty e.sp with
            | .ok c => natNested c || c == .nat
            | .error _ => false
          if dest then w.expression st .trDest (k - 1) e
          else w.expression st .trLetValue k e
      let after := match p with
        | .mk (.path ⟨[_],_⟩) _ => k
        | _ => if action then k else k - 1
      (t.toList.map fun a => w.child (.ty a)) ++
        [value,w.child (.pat p),{ rest with fuel := after, scope := loc::w.scope }]
    | .requireLet p e loc =>
      [w.expression st .tr fuel e,w.child (.pat p),{ rest with scope := loc::w.scope }]

private def scopedKids (w : Work) (bs : List SBinder) (inside : List Work) : List Work :=
  let step := fun (acc : List Span × List Work) (b : SBinder) =>
    let .mk _ _ loc := b
    let fuel := if w.mode == .trTemp || w.mode == .trFairIn then 1000
                else w.fuel - acc.2.length - 2
    (loc::acc.1,{ (w.enter .tr fuel (.domain b)) with scope := acc.1 }::acc.2)
  let (ctx,ds) := bs.foldl step (w.scope,[])
  ds.reverse ++ inside.map fun a => { a with scope := ctx }

private def exprKids (st : Check.St) (w : Work) (e : SExpr) : List Work :=
  let fuel := w.fuel - 1
  let formula := w.mode == .trTemp || w.mode == .trFairIn
  let action := w.mode == .trA
  let atMode := w.expression st
  let ex := atMode (if formula then w.mode else .tr) fuel
  let typed := atMode .trAt fuel
  let ty := fun t => w.child (.ty t)
  let bl := fun b => w.enter (if action then .trBlockA else if formula then w.mode else .trBlock)
      fuel (.block b)
  let pat := fun p => w.child (.pat p)
  let argsAt := fun (args : List SArg) =>
    args.zipIdx.map fun (a,i) =>
      if formula then ex (argExpr a)
      else if w.mode == .choice then atMode .tr w.fuel (argExpr a)
      else
        let bind := if w.mode == .inlineA then fuel else fuel - 2
        atMode .trDest (bind - i - 1) (argExpr a)
  let .mk kind sp := e
  match kind with
  | .genericPath _ ts _ => ts.map ty
  | .tuple xs => xs.zipIdx.map fun (x,i) => atMode .tr (fuel - i - 1) x
  | .set xs | .seq xs => xs.zipIdx.map fun (x,i) => atMode .trAt (fuel - i - 1) x
  | .setOf x bs f | .seqOf x bs f => scopedKids w bs (ex x :: f.toList.map typed)
  | .map xs => xs.zipIdx.flatMap fun ((a,b),i) =>
    let item := atMode .trAt (fuel - i - 1)
    [item a,item b]
  | .mapOf k v bs => scopedKids w bs [ex k,ex v]
  | .struct _ ts fs base =>
    ts.map ty ++ (fs.map fun (n,x) =>
      atMode .trDest (fuel - 1) (x.getD (.mk (.path ⟨[n],n.span⟩) n.span))) ++ base.toList.map typed
  | .call c args =>
    let before := match c with
      | .mk (.path _) _ => []
      | .mk (.genericPath _ ts _) _ => ts.map ty
      | _ => [ex c]
    before ++ argsAt args
  | .method recv m args =>
    let k := if w.mode == .inlineA then fuel else fuel - 1
    let actuals := match (w.cx st).resAtRec w.unit m.span with
      | some (.fn _) => argsAt args
      | _ => args.map fun a => atMode .trAt k (argExpr a)
    atMode .tr k recv :: actuals
  | .field x f =>
    let key := ((w.cx st).tyAtRec w.unit x.sp).bind fun t => (w.cx st).derivedKey t f.text
    [if key.isSome then ex x else typed x]
  | .unary _ x => [if formula then ex x else typed x]
  | .component x _ _ => [typed x]
  | .try_ x => [ex x]
  | .index a b => [ex a,typed b]
  | .range a b _ => [typed a,typed b]
  | .binary op a b =>
    if formula then [ex a,ex b] else
    let infer := atMode .tr (fuel - 1)
    let check := atMode .trAt (fuel - 1)
    match op with
    | .eq | .ne | .sub | .union | .intersect | .concat => [infer a,check b]
    | .in_ => match b with
      -- trBinary checks the endpoints without entering tr on the range.
      | .mk (.range ..) _ => [check a,atMode .tr fuel b]
      | _ => [check a,infer b]
    | _ => [check a,check b]
  | .if_ c t o =>
    let yes := if action then bl t else w.enter .trBlock (fuel - 1) (.block t)
    [typed c,yes] ++ o.toList.map (atMode (if action then .trA else .trAt) fuel)
  | .match_ x arms => ex x :: arms.flatMap fun (.mk p a loc) =>
      [pat p,{ (atMode (if action then .trA else .trAt) fuel a) with scope := loc::w.scope }]
  | .guardedMatch x arms => ex x :: arms.flatMap fun (.mk p a loc,g) =>
      let arm := fun e => { (typed e) with scope := loc::w.scope }
      [pat p] ++ g.toList.map arm ++ [arm a]
  | .block b | .within _ b => [bl b]
  | .quant _ bs b =>
    let k := fuel - bs.length
    let body := if formula then w.enter w.mode k (.block b)
      else w.enter .trBlock (k - 2) (.block b)
    scopedKids w bs [body]
  | .any bs (.arms xs) => scopedKids w bs (xs.map (atMode .trA (fuel - bs.length - 1)))
  | .any bs (.block b) => scopedKids w bs [w.enter .trBlockA (fuel - bs.length - 1) (.block b)]
  | .random _ s b => [ex s,w.enter .trBlock fuel (.block b)]
  | .closure ps a =>
    let body := if w.mode == .trFairIn then atMode .trA 1000 a else atMode .trAt 1000 a
    (ps.map fun (.mk _ t _) => ty t) ++ [{ body with scope := sp::w.scope }]
  | .lambda _ ps ret a =>
    (ps.flatMap fun (.mk p t _) => pat p :: t.toList.map ty) ++ ret.toList.map ty ++
      [{ (ex a) with scope := sp::w.scope }]
  | .int _ | .bool _ | .charLit _ | .floatLit _ | .strLit _ | .bitVec _
  | .hole | .path _ | .selfValue => []

def syntaxKids (st : Check.St) (w : Work) : List Work :=
  let ty := fun t => w.child (.ty t)
  let pat := fun p => w.child (.pat p)
  match w.part with
  | .entry (.const n e _) =>
      [{ (w.enter .tr w.fuel (.expr e)) with active := [n.text], inst := some "" }]
  | .entry _ => []
  | .expr e => exprKids st w e
  | .clause e => [w.enter .trFairIn w.fuel (.expr e)]
  | .block b => blockKids st w b
  | .ty (.mk k _) => match k with
    | .path _ xs | .anyTrait _ xs | .tuple xs => xs.map ty
    | .fnType xs r => xs.map ty ++ [ty r]
    | .range a b _ => [w.expression st .trAt 999 a,w.expression st .trAt 999 b]
  | .pat (.mk k _) => match k with
    | .positional _ ps | .tuple ps | .or ps => ps.map pat
    | .named _ fs _ => fs.flatMap fun x => x.2.toList.map pat
    | _ => []
  | .domain (.mk p d _) =>
    [(match d with | .in_ e => w.expression st .tr (w.fuel - 1) e | .type t => ty t), pat p]

/-- A stored field only evaluates its receiver. A derived field has a
resolution site at the field name and enters the receiver method selected
by the checked base type (the same dispatch as tr's field case). -/
def derived (st : Check.St) (w : Work) : Option (Ident × String) := do
  let .expr (.mk (.field base f) _) := w.part | none
  let cx := w.cx st
  let ty ← cx.tyAtRec w.unit base.sp
  let key ← cx.derivedKey ty f.text
  return (f,key)

def queryPath (st : Check.St) (w : Work) : Option _root_.Surface.Path :=
  match w.part with
  | .expr (.mk (.path p) _) | .expr (.mk (.genericPath p _ _) _)
  | .expr (.mk (.call (.mk (.path p) _) _) _)
  | .expr (.mk (.call (.mk (.genericPath p _ _) _) _) _) => some p
  | .expr (.mk (.method _ m _) _) => some ⟨[m],m.span⟩
  | .expr (.mk (.field ..) _) => (derived st w).map fun (f,_) => ⟨[f],f.span⟩
  | _ => none

def query (st : Check.St) (w : Work) :=
  -- trTemp dispatches predicate references through refFn (ordinary
  -- resolution). A closure re-enters expression mode with its own key.
  (queryPath st w).map fun p =>
    effective st (if w.temporal then none else w.inst) w.unit p.span

def resolve (st : Check.St) (w : Work) : Option Check.Res := do
  if let some (_,k) := derived st w then return .fn k
  let p ← queryPath st w
  let key ← query st w
  if let some r := recorded st key then return r
  guard (w.temporal && w.unit == 0)
  let [o,n] := p.segments | none
  let .ok (k,_) := (Check.qualify p).run { st with cur := 0 } | none
  guard (k == o.text ++ "::" ++ n.text && st.fnDefs.contains k)
  return .fn k

structure Target where
  name : String
  decl : Span
  work : Work
  pureFn : Bool

def target (st : Check.St) (w : Work) : Option Target := do
  match ← resolve st w with
  | .fn k =>
    let (f,u) ← st.fnDefs.get? k
    let body := match w.mode with
      | .behavior => w.body .trBlockA 1000 f
      | .predicate | .trTemp => w.body .trBlockAt 1000 f
      | .property => w.body .trTemp 400 f
      | .trFairIn => w.body .inlineA 1000 f
      | .inlineA => w.body .inlineA w.fuel f
      | _ =>
        let fuel := match w.part with
          | .expr (.mk (.field ..) _) => w.fuel - 1
          | _ => w.fuel - 2
        w.body .inlineFn fuel f
    let child := { body with
      unit := u, inst := some k, active := k::w.active
      restart := if w.mode == .trTemp then some (k,w.pos.path.length) else w.restart
      stamp := some (k,u,f.span.lo,f.span.hi,some k,body.mode) }
    return ⟨k,f.span,child,f.kind == .fn⟩
  | .const k =>
    let d ← st.consts.get? k
    let e ← d.value
    let loc := d.item.span
    let value := w.expression st .trDest (w.fuel - 2) e
    let child := { value with
      unit := d.valueUnit, scope := [], active := k::w.active,
      stamp := some (k,d.valueUnit,loc.lo,loc.hi,w.inst,value.mode) }
    return ⟨k,loc,child,false⟩
  | _ => none

def clashing (st : Check.St) (w : Work) :=
  (query st w).any st.resClash.contains

/-- Inspect the site even on a collision. Only the declaration edge is cut.
Syntactic children (for example arguments of a call) remain discoverable. -/
def children (st : Check.St) (w : Work) : List Work :=
  let more := if clashing st w then [] else
    (target st w).toList.map Target.work
  w.number (syntaxKids st w ++ more)

end Pipeline.Surface.Tr.Fragment.Whole.Records.Joint
