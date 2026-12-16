import Pipeline.Surface.Tr.Whole.Records.JointSplit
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
    simp [h,Option.filter,recorded,Option.orElse]

inductive Part where
  | expr (e : SExpr)
  | block (b : SBlock)
  | ty (t : TypeExpr)
  | pat (p : _root_.Surface.Pattern)
  | domain (b : SBinder)
  | entry (e : ModelEntry)
  | clause (e : SExpr)

structure Position where
  group : String
  entry : Nat
  item : Nat
  path : List Nat := []
  deriving BEq, Repr

/-- A declaration stamp is only for the breadth-first walk. Reads at
two calls to the very same declaration must remain separate. -/
abbrev Stamp := String × Nat × Nat × Nat × Option String × Bool

structure Work where
  part : Part
  pos : Position
  unit : Nat := 0
  inst : Option String := none
  temporal : Bool := false
  scope : List Span := []
  active : List String := []
  fuel : Nat := 1000
  stamp : Option Stamp := none

def Work.child (w : Work) (p : Part) (cost : Nat := 1) : Work :=
  { w with part := p, fuel := w.fuel - cost, stamp := none }

def Work.expr (w : Work) (e : SExpr) := w.child (.expr e)

def Work.number (w : Work) (xs : List Work) : List Work :=
  xs.zipIdx.map fun (x,i) => { x with pos := { w.pos with path := w.pos.path ++ [i] } }

private def argExpr : SArg → SExpr
  | .mk _ x => x

private def blockKids (w : Work) : SBlock → List Work
  | .mk [] x _ => [w.expr x]
  | .mk (s::ss) x sp =>
    let rest := w.child (.block (.mk ss x sp))
    match s with
    | .require e _ => [w.expr e,rest]
    | .let_ p t e loc =>
      (t.toList.map fun a => w.child (.ty a)) ++
        [w.expr e,w.child (.pat p),{ rest with scope := loc::w.scope }]
    | .requireLet p e loc =>
      [w.expr e,w.child (.pat p),{ rest with scope := loc::w.scope }]

private def scopedKids (w : Work) (bs : List SBinder) (inside : List Work) : List Work :=
  let step := fun (acc : List Span × List Work) (b : SBinder) =>
    let .mk _ _ loc := b
    (loc::acc.1,{ (w.child (.domain b)) with scope := acc.1 }::acc.2)
  let (ctx,ds) := bs.foldl step (w.scope,[])
  ds.reverse ++ inside.map fun a => { a with scope := ctx }

private def exprKids (w : Work) (e : SExpr) : List Work :=
  let ex := w.expr
  let ty := fun t => w.child (.ty t)
  let bl := fun b => w.child (.block b)
  let pat := fun p => w.child (.pat p)
  let .mk kind sp := e
  match kind with
  | .genericPath _ ts _ => ts.map ty
  | .tuple xs | .set xs | .seq xs => xs.map ex
  | .setOf x bs f | .seqOf x bs f => scopedKids w bs (ex x :: f.toList.map ex)
  | .map xs => xs.flatMap fun (a,b) => [ex a,ex b]
  | .mapOf k v bs => scopedKids w bs [ex k,ex v]
  | .struct _ ts fs base =>
    ts.map ty ++ (fs.map fun (n,x) =>
      w.child (.expr (x.getD (.mk (.path ⟨[n],n.span⟩) n.span))) 4) ++ base.toList.map ex
  | .call c args =>
    let before := match c with
      | .mk (.path _) _ => []
      | .mk (.genericPath _ ts _) _ => ts.map ty
      | _ => [ex c]
    before ++ args.map (fun a => ex (argExpr a))
  | .method recv _ args => ex recv :: args.map (fun a => ex (argExpr a))
  | .field x _ | .component x _ _ | .unary _ x | .try_ x => [ex x]
  | .index a b | .range a b _ => [ex a,ex b]
  | .binary .eq a b => [w.child (.expr a) 2,w.child (.expr b) 3]
  | .binary .div a b => [w.child (.expr a) 3,w.child (.expr b) 3]
  | .binary _ a b => [ex a,ex b]
  | .if_ c t o => [ex c,bl t] ++ o.toList.map ex
  | .match_ x arms => ex x :: arms.flatMap fun (.mk p a loc) =>
      [pat p,{ (ex a) with scope := loc::w.scope }]
  | .guardedMatch x arms => ex x :: arms.flatMap fun (.mk p a loc,g) =>
      let arm := fun e => { (ex e) with scope := loc::w.scope }
      [pat p] ++ g.toList.map arm ++ [arm a]
  | .block b | .within _ b => [bl b]
  | .quant _ bs b => scopedKids w bs [bl b]
  | .any bs (.arms xs) => scopedKids w bs (xs.map ex)
  | .any bs (.block b) => scopedKids w bs [bl b]
  | .random _ s b => [ex s,bl b]
  | .closure ps a =>
    (ps.map fun (.mk _ t _) => ty t) ++
      [{ (ex a) with scope := sp::w.scope, temporal := false, fuel := 1000 }]
  | .lambda _ ps ret a =>
    (ps.flatMap fun (.mk p t _) => pat p :: t.toList.map ty) ++ ret.toList.map ty ++
      [{ (ex a) with scope := sp::w.scope }]
  | .int _ | .bool _ | .charLit _ | .floatLit _ | .strLit _ | .bitVec _
  | .hole | .path _ | .selfValue => []

def syntaxKids (w : Work) : List Work :=
  let ty := fun t => w.child (.ty t)
  let pat := fun p => w.child (.pat p)
  match w.part with
  | .entry (.const n e _) =>
      [{ (w.child (.expr e) 0) with active := [n.text], inst := some "" }]
  | .entry _ => []
  | .expr e => exprKids w e
  | .clause e => [w.child (.expr e) 0]
  | .block b => blockKids w b
  | .ty (.mk k _) => match k with
    | .path _ xs | .anyTrait _ xs | .tuple xs => xs.map ty
    | .fnType xs r => xs.map ty ++ [ty r]
    | .range a b _ => [w.expr a,w.expr b]
  | .pat (.mk k _) => match k with
    | .positional _ ps | .tuple ps | .or ps => ps.map pat
    | .named _ fs _ => fs.flatMap fun x => x.2.toList.map pat
    | _ => []
  | .domain (.mk p d _) =>
    [(match d with | .in_ e => w.expr e | .type t => ty t), pat p]

/-- A stored field only evaluates its receiver. A derived field has a
resolution site at the field name and enters the receiver method selected
by the checked base type (the same dispatch as tr's field case). -/
def derived (st : Check.St) (w : Work) : Option (Ident × String) := do
  let .expr (.mk (.field base f) _) := w.part | none
  let cx : Cx := { st, unit := w.unit, fn := "", key := w.inst.getD "" }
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
    let isFormula := w.temporal && w.pos.path.isEmpty
    let top := w.pos.path.isEmpty || w.temporal || w.pos.group == "fairness"
    -- Field dispatch goes straight to inlineFn, skipping trCall.
    let cost := match w.part with | .expr (.mk (.field ..) _) => 3 | _ => 4
    let child := { w with part := .block f.body, unit := u, inst := some k,
                   temporal := isFormula, active := k::w.active,
                   fuel := if isFormula then 401 else if top then 999 else w.fuel - cost,
                   stamp := some (k,u,f.span.lo,f.span.hi,some k,isFormula) }
    return ⟨k,f.span,child,f.kind == .fn⟩
  | .const k =>
    let d ← st.consts.get? k
    let e ← d.value
    let loc := d.item.span
    let child := { w with part := .expr e, unit := d.valueUnit, scope := [],
                   temporal := false, active := k::w.active, fuel := w.fuel - 4,
                   stamp := some (k,d.valueUnit,loc.lo,loc.hi,w.inst,false) }
    return ⟨k,loc,child,false⟩
  | _ => none

def clashing (st : Check.St) (w : Work) :=
  (query st w).any st.resClash.contains

/-- Inspect the site even on a collision. Only the declaration edge is cut.
Syntactic children (for example arguments of a call) remain discoverable. -/
def children (st : Check.St) (w : Work) : List Work :=
  let more := if clashing st w then [] else
    (target st w).toList.map Target.work
  w.number (syntaxKids w ++ more)

end Pipeline.Surface.Tr.Fragment.Whole.Records.Joint
