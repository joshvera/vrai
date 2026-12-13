import Pipeline.Surface.Tr.Fragment

/-!
# Experimental F0019 / #249, raw source observations

Use #248's parsed expressions, lexical name rules and depth budget. The domain
is Fragment.Valid. This evaluator is neither a second validity test nor a
definition via a translation. It does not read the front end's tables.
An expression error is none. A disabled action has no results and no error.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation
open _root_.Surface

inductive Scalar where
  | bool (b : Bool)
  | int (n : Int)
  | tag (owner name : String)
  deriving DecidableEq, Repr

abbrev Record := List (String × Scalar)

inductive Value where
  | scalar (v : Scalar)
  | state (r : Record)
  deriving DecidableEq, Repr

def Value.sort : Value → SortTy
  | .scalar (.bool _) => .bool
  | .scalar (.int _) => .int
  | .scalar (.tag owner _) => .tag owner
  | .state _ => .state

abbrev Locals := List (String × Value)
abbrev Raw := List Record × Bool

def checked (n : Int) : Option Value :=
  if i64 n then some (.scalar (.int n)) else none

def lookup (s : Schema) (ρ : Locals) (p : Path) (want : Option SortTy) : Option Value := do
  if let [x] := p.segments then
    if let some v := ρ.lookup x.text then return v
  let .tag owner ← constructor s p want | none
  let x ← p.segments.getLast?
  return .scalar (.tag owner x.text)

abbrev Eval := Locals → Option SortTy → Expr → Option Value

def bindLocal (s : Schema) (method : Bool) (ev : Eval) (ρ : Locals)
    (pat : Pattern) (ann : Option TypeExpr) (e : Expr) : Option Locals := do
  let .mk (.path p) _ := pat | none
  let name ← one p
  let want ← ann.mapM (s.resolve method)
  let v ← ev ρ want e
  return (name, v) :: ρ

def pureBlock (s : Schema) (method : Bool) (ev : Eval) (ρ : Locals)
    (want : Option SortTy) : Block → Option Value
  | .mk ss tail _ => do
    let locals ← ss.foldlM (fun env stmt => match stmt with
      | .let_ pat ann e _ => bindLocal s method ev env pat ann e
      | _ => none) ρ
    ev locals want tail

/-- Evaluate entries in written order, then store them in declaration order. -/
def buildRecord (s : Schema) (ev : Eval) (ρ : Locals)
    (fs : List (Ident × Option Expr)) : Option Value := do
  let entries ← fs.mapM fun (x, e) => do
    let t ← s.fields.lookup x.text
    let .scalar v ← (match e with
      | some e => ev ρ (some t) e
      | none => lookup s ρ ⟨[x], x.span⟩ (some t)) | none
    return (x.text, v)
  return .state (← s.fields.mapM fun (x, _) => do return (x, ← entries.lookup x))

def applyBinary : BinaryOp → Scalar → Scalar → Option Value
  | .eq, a, b => some (.scalar (.bool (decide (a = b))))
  | .lt, .int a, .int b => some (.scalar (.bool (decide (a < b))))
  | .add, .int a, .int b => checked (a + b)
  | .sub, .int a, .int b => checked (a - b)
  | .and, .bool true, .bool b => some (.scalar (.bool b))
  | _, _, _ => none

def value (s : Schema) (method : Bool) : Nat → Eval
  | 0 => fun _ _ _ => none
  | d+1 => fun ρ want (.mk k _) => do
    let ev := value s method d
    match k with
    | .bool b => return .scalar (.bool b)
    | .int n => checked n
    | .selfValue => ρ.lookup "self"
    | .path p => lookup s ρ p want
    | .field e x =>
      let .state r ← ev ρ (some .state) e | none
      return .scalar (← r.lookup x.text)
    | .unary .not e =>
      let .scalar (.bool b) ← ev ρ (some .bool) e | none
      return .scalar (.bool (!b))
    | .unary .neg e =>
      let .scalar (.int n) ← ev ρ (some .int) e | none
      checked (-n)
    | .binary op l r =>
      -- Only bare None on the left can need a static hint from the
      -- right. Infer that hint with #248, without evaluating the right.
      let hint := if op == .eq && needsContext d l && !needsContext d r then
          (expr s method d (ρ.map fun (x,v) => (x,v.sort)) false none r).map Typed.ty
        else none
      let .scalar a ← ev ρ hint l | none
      if op == .and && a == .bool false then return .scalar (.bool false)
      let .scalar b ← ev ρ (some (Value.scalar a).sort) r | none
      applyBinary op a b
    | .struct _ [] fs none => buildRecord s ev ρ fs
    | .block b => pureBlock s method ev ρ want b
    | _ => none

def statements (s : Schema) (method : Bool) (ev : Eval) (tail : Locals → Raw)
    (ρ : Locals) : List Stmt → Raw
  | [] => tail ρ
  | .let_ pat ann e _ :: rest =>
    match bindLocal s method ev ρ pat ann e with
    | some locals => statements s method ev tail locals rest
    | none => ([], true)
  | .require c _ :: rest =>
    match ev ρ (some .bool) c with
    | some (.scalar (.bool true)) => statements s method ev tail ρ rest
    | some (.scalar (.bool false)) => ([], false)
    | _ => ([], true)
  | _ => ([], true)

def combine (a b : Raw) : Raw := (a.1 ++ b.1, a.2 || b.2)

/-- Select syntax before running the body. An empty expansion cannot cause retry. -/
def selectArm (s : Schema) (owner tag : String) (arms : List Arm) : Option Expr :=
  arms.findSome? fun (.mk pat e _) => match pat with
    | .mk .wild _ => some e
    | .mk (.path p) _ => do
      guard (constructor s p (some (.tag owner)) == some (.tag owner))
      guard ((← p.segments.getLast?).text == tag)
      return e
    | _ => none

def action (s : Schema) (method : Bool) : Nat → Locals → Expr → Raw
  | 0, _, _ => ([], true)
  | d+1, ρ, e =>
    let child := action s method d
    match e with
    | .mk (.block (.mk ss tail _)) _ =>
      statements s method (value s method d) (fun locals => child locals tail) ρ ss
    | .mk (.any [] (.arms alts)) _ =>
      alts.foldr (fun alt acc => combine (child ρ alt) acc) ([], false)
    | .mk (.match_ scrut arms) _ =>
      match value s method d ρ none scrut with
      | some (.scalar (.tag owner tag)) =>
        match selectArm s owner tag arms with
        | some body => child ρ body
        | none => ([], true)
      | _ => ([], true)
    | _ =>
      match value s method (d+1) ρ (some .state) e with
      | some (.state r) => ([r], false)
      | _ => ([], true)

def entry (f : FnItem) (r : Record) : Locals :=
  match f.params with
  | [.mk x _ _] => [(x.text, .state r)]
  | _ => [("self", .state r)]

def run (s : Schema) (f : Binding) (ρ : Locals) : Raw :=
  let method := f.path.length == 2
  let .mk ss tail _ := f.decl.body
  statements s method (value s method 16) (fun env => action s method 16 env tail) ρ ss

def initial (src : Source) := run src.layout src.init []
def successors (src : Source) (r : Record) := run src.layout src.next (entry src.next.decl r)

def predicate (s : Schema) (f : Binding) (r : Record) : Option Bool := do
  let method := f.path.length == 2
  let .scalar (.bool b) ← pureBlock s method (value s method 16)
    (entry f.decl r) (some .bool) f.decl.body | none
  return b

/-- Raw candidates remain observable on error, but none can be explored. -/
def expansion (raw : Raw) : Option (List Record) :=
  if raw.2 then none else some raw.1

end Pipeline.Surface.Tr.Fragment.Preservation
