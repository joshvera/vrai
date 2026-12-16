import SpockIR.Eval
import SpockIR.SymEval
import SpockIR.ValueJson
import Std.Data.HashSet

/-!
# The Lean side of the walk diff

`walks` answers, for every state of every walk the engine took (`tools/spock/walk_dump.rs`),
what the Lean evaluator says there; `ci/walkdiff.py` compares the two. The values are written
as the evaluator holds them: nothing here sorts a set or a map, so a value that is not in
canonical form (`Val.canonical`) reaches the comparison as it is, and is also counted here.

`scramble` and `norm` are for the test of what the evaluator does with a value that is not
canonical, which the decoders never give it (`decodeVal` sorts).

Not imported by `SpockIR`: a tool, not part of what the certificates' theorems are about.
-/

namespace SpockIR

open Lean (Json toJson)

/-- Structural equality, by the encoding (`BEq Val` is by `cmp`). -/
def Val.same (a b : Val) : Bool := (encodeVal a).compress == (encodeVal b).compress

/-- Adjacent elements strictly increase in spock's order. -/
def strictlyUp : List Val → Bool
  | a :: b :: rest => Val.cmp a b == .lt && strictlyUp (b :: rest)
  | _ => true

/-- Canonical form, all the way down: every set a strictly increasing list, every map's keys
strictly increasing. -/
partial def Val.canonical : Val → Bool
  | .bool _ | .int _ | .atom .. => true
  | .struct _ fs | .ctor _ _ fs | .tuple fs | .seq fs => fs.all canonical
  | .set es => es.all canonical && strictlyUp es
  | .map es => es.all (fun (k, v) => canonical k && canonical v) && strictlyUp (es.map (·.1))

/-- The same value with every set and map reversed: not canonical wherever one has two
elements. -/
partial def Val.scramble : Val → Val
  | .struct t fs => .struct t (fs.map scramble)
  | .ctor t i fs => .ctor t i (fs.map scramble)
  | .tuple fs => .tuple (fs.map scramble)
  | .seq fs => .seq (fs.map scramble)
  | .set es => .set (es.map scramble).reverse
  | .map es => .map (es.map fun (k, v) => (scramble k, scramble v)).reverse
  | v => v

/-- The canonical form of a value, all the way down. -/
partial def Val.norm : Val → Val
  | .struct t fs => .struct t (fs.map norm)
  | .ctor t i fs => .ctor t i (fs.map norm)
  | .tuple fs => .tuple (fs.map norm)
  | .seq fs => .seq (fs.map norm)
  | .set es => Val.mkSet (es.map norm)
  | .map es => .map (es.foldl (fun acc (k, v) => Val.put (norm k) (norm v) acc) [])
  | v => v

def readJson (path : String) : IO Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok j => pure j
  | .error e => throw (IO.userError s!"{path}: {e}")

def orThrow {α : Type} (what : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{what}: {e}")

def errJson (e : Err) : Json := Json.mkObj [("kind", Json.str e.kind), ("msg", Json.str e.msg)]

/-- An answer, or the error. -/
def orErr {α : Type} (r : M α) (ok : α → Json) : Json :=
  match r with
  | .ok a => ok a
  | .error e => Json.mkObj [("error", errJson e)]

/-- Lean's answer at one state: its successors, or the error. -/
def answer (r : M (List Val)) : Json :=
  match r with
  | .ok succs => Json.mkObj [("succs", jarr (succs.map encodeVal))]
  | .error e => Json.mkObj [("error", errJson e)]

/-- How an answer from a value that is not canonical compares with the answer from its
canonical form, once normalized: `same`, `order` (the same values in another order),
`differs`, `refuses` (an error where the canonical form has an answer), or `accepts`. -/
def versus (canon other : M (List Val)) : String :=
  match canon, other with
  | .error _, .error _ => "same"
  | .ok _, .error _ => "refuses"
  | .error _, .ok _ => "accepts"
  | .ok a, .ok b =>
    let a := a.map fun v => (encodeVal v).compress
    let b := b.map fun v => (encodeVal v.norm).compress
    if a == b then "same"
    else if a.all b.contains && b.all a.contains then "order"
    else "differs"

/-- What a caller adds to the answers (`formal/Cert/WalkMain.lean` adds what a certificate
reads): fields of the first line, fields at each state given its successors (`[]` when they
are an error), fields for a state and its scrambled form, and the values among them to test
for canonical form. -/
structure WalkProbe where
  head : List (String × Json) := []
  atState : Val → List Val → List (String × Json) × List Val := fun _ _ => ([], [])
  scrambled : Val → Val → List (String × Json) := fun _ _ => []

/-- Only a well-formed 0.18 scalar at the first failed type can explain a load
refusal. Malformed widths and unknown constructors must still fail the diff. -/
private def unsupportedScalar (j : Json) : Bool :=
  match j with
  | .str "Rational" | .str "String" | .str "Char" => true
  | _ => match variant j with
    | .ok ("Float", .str width) => ["F8", "F16", "F32", "F64"].contains width
    | _ => false

#guard unsupportedScalar (tag "Float" (.str "F32"))
#guard !(unsupportedScalar (tag "Float" (.str "F24")))
#guard !(unsupportedScalar (.str "Unknown"))

/-- `walks IR WALKS OUT`: how many initial states Lean has (or the error), then for every
state of every walk the engine took: the state as Lean holds it (`state`), for a walk's
first state whether it is one of Lean's initial states as written (`init`; `init_cmp` when
it is one only up to `cmp`), its successors or the error (`answer`),
the invariants, the positions of the successors that are not the state itself (`nonself`,
as `World.succL` filters them), how many of the values written are not canonical
(`noncanon`), and, when the state has a set or map of two elements, what the evaluator
answers from its scrambled form (`scramble`). -/
def walks (irPath walksPath outPath : String)
    (probe : Program → Ctx → WalkProbe := fun _ _ => {}) : IO UInt32 := do
  let ir ← readJson irPath
  let decoded := decodeProgram ir
  -- Surface can type these 0.18 scalars, but the walk evaluator has no semantics
  -- for them. Report a load refusal (zero credit). Other decode failures stay fatal.
  if let .error reason := decoded then
    let tys ← orThrow irPath (field ir "tys" >>= arr)
    let first := tys.find? fun t => (decodeTy t).toOption.isNone
    if first.any unsupportedScalar then
      let refusal := Json.mkObj [("kind", Json.str "unsupported"), ("msg", Json.str reason)]
      IO.FS.writeFile outPath ((Json.mkObj [("load", refusal)]).compress ++ "\n")
      return 0
  let prog ← orThrow irPath decoded
  let doc ← readJson walksPath
  let out ← IO.FS.Handle.mk outPath .write
  match Ctx.load prog with
  | .error e =>
    out.putStrLn (Json.mkObj [("load", errJson e)]).compress
    return 0
  | .ok c =>
    let p := probe prog c
    let inits := c.initStates
    let initL := match inits with | .ok xs => xs | .error _ => []
    let bad := initL.countP (fun (v : Val) => !v.canonical)
    -- The initial states can be many (a model whose `init` chooses freely): the answer is
    -- their number, and membership of each walk's first state, not the list.
    let initSet : Std.HashSet String := initL.foldl (fun t v => t.insert (encodeVal v).compress) {}
    out.putStrLn (Json.mkObj ([("init", orErr inits fun xs => Json.mkObj [("count", jnat xs.length)]),
      ("noncanon", jnat bad)] ++ p.head)).compress
    let ws ← orThrow "walks" (do arr (← field doc "walks"))
    for (w, wi) in ws.zipIdx do
      let states ← orThrow "states" (do arr (← field w "states"))
      for (st, si) in states.zipIdx do
        let fields ← orThrow "fields" (do (← arr (← field st "fields")).mapM decodeVal)
        let s := Val.struct prog.state fields
        let invs := c.prog.model.invariants.map fun f => match c.predicate f s with
          | .ok b => toJson b
          | .error e => errJson e
        let succs := c.successors s
        let ys := match succs with | .ok ys => ys | .error _ => []
        let nonself := ys.zipIdx.filterMap fun (y, i) => if y.same s then none else some i
        let (more, vals) := p.atState s ys
        let bad := (s :: ys ++ vals).countP (fun (v : Val) => !v.canonical)
        let s' := s.scramble
        let scr := if s'.same s then [] else
          [("scramble", Json.mkObj ([
            ("succs", Json.str (versus succs (c.successors s'))),
            ("invariants", toJson (c.prog.model.invariants.all fun f =>
              (match c.predicate f s, c.predicate f s' with
               | .ok a, .ok b => a == b
               | .error _, .error _ => true
               | _, _ => false)))] ++ p.scrambled s s'))]
        let isInit := if si != 0 then [] else
          let mem := initSet.contains (encodeVal s).compress
          [("init", toJson mem)] ++ (if mem then [] else [("init_cmp", toJson (initL.any (· == s)))])
        out.putStrLn (Json.mkObj ([("walk", jnat wi), ("i", jnat si),
          ("state", encodeVal s)] ++ isInit ++ [ ("answer", answer succs), ("invariants", jarr invs),
          ("nonself", jnats nonself), ("noncanon", jnat bad)] ++ more ++ scr)).compress
    return 0

/-- Whether two answers agree where both answer: the same values in the same order, or one
of them an error. -/
def sameAnswer {α : Type} (eq : α → α → Bool) : M α → M α → Bool
  | .ok a, .ok b => eq a b
  | _, _ => true

/-- `symwalks IR WALKS OUT`: the walk diff under the model's symmetry (`ci/symdiff.py`). The
first line has Lean's initial states under the symmetry (`initStatesS`: their number, or the
error), the invariants under the symmetry on all of them (`initFalse`: the first error, else
whether one is false), and the plain evaluator's error or `null` (`plainInit`). Then, for every state of every
walk the engine took with its symmetric evaluator: for a walk's first state whether it is
one of those initial states (`init`), the successors under the symmetry or the error
(`answer`), the invariants under the symmetry (`invariants`), and the plain evaluator's
errors beside them (`plainInvariants`: `null` where it answers; `plain`: its successors
where the evaluator under the symmetry errs, else its error or `null`) with whether the two
agree where both answer (`plainSame`), so that a refusal the symmetry adds is told from one
the plain evaluator makes too, and the engine's step there can still be checked. -/
def symWalks (irPath walksPath outPath : String) : IO UInt32 := do
  let prog ← orThrow irPath (decodeProgram (← readJson irPath))
  let doc ← readJson walksPath
  let out ← IO.FS.Handle.mk outPath .write
  match Ctx.load prog with
  | .error e =>
    out.putStrLn (Json.mkObj [("load", errJson e)]).compress
    return 0
  | .ok c =>
    let errOnly {α : Type} (r : M α) : Json := match r with
      | .ok _ => Json.null
      | .error e => errJson e
    let sameVals (a b : List Val) : Bool := a.length == b.length && (a.zip b).all fun (x, y) => x.same y
    let inits := c.initStatesS
    let initL := match inits with | .ok xs => xs | .error _ => []
    let initSet : Std.HashSet String := initL.foldl (fun t v => t.insert (encodeVal v).compress) {}
    -- The invariants under the symmetry on every initial state: the first error, else
    -- whether one is false. A model whose walks the engine could not start is compared on it.
    let initInv : Json := Id.run do
      let mut anyFalse := false
      for v in initL do
        for f in c.prog.model.invariants do
          match c.predicateS f v with
          | .error e => return errJson e
          | .ok b => anyFalse := anyFalse || !b
      return toJson anyFalse
    out.putStrLn (Json.mkObj [("init", orErr inits fun xs => Json.mkObj [("count", jnat xs.length)]),
      ("initFalse", initInv), ("plainInit", errOnly c.initStates),
      ("plainSame", toJson (sameAnswer sameVals inits c.initStates))]).compress
    let ws ← orThrow "walks" (do arr (← field doc "walks"))
    for (w, wi) in ws.zipIdx do
      let states ← orThrow "states" (do arr (← field w "states"))
      for (st, si) in states.zipIdx do
        let fields ← orThrow "fields" (do (← arr (← field st "fields")).mapM decodeVal)
        let s := Val.struct prog.state fields
        let succs := c.successorsS s
        let plain := c.successors s
        let fs := c.prog.model.invariants
        let invs := fs.map fun f => match c.predicateS f s with
          | .ok b => toJson b
          | .error e => errJson e
        let isInit := if si != 0 then [] else [("init", toJson (initSet.contains (encodeVal s).compress))]
        out.putStrLn (Json.mkObj ([("walk", jnat wi), ("i", jnat si)] ++ isInit ++
          [("answer", answer succs), ("invariants", jarr invs),
           ("plain", if succs matches .error _ then answer plain else errOnly plain), ("plainInvariants", jarr (fs.map fun f => errOnly (c.predicate f s))),
           ("plainSame", toJson (sameAnswer sameVals succs plain &&
              fs.all fun f => sameAnswer (· == ·) (c.predicateS f s) (c.predicate f s)))])).compress
    return 0

end SpockIR
