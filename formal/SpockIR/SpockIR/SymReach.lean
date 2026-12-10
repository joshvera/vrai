import SpockIR.Eval
import SpockIR.SymEval
import SpockIR.Group
import SpockIR.ValueJson
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Exhaustive symmetry oracle

`symreach IR [CAP]` answers, for a model that declares a symmetry, what a reduction by that
symmetry should find, from the Lean evaluators alone:

* `plain`: the states the plain evaluator (`Ctx.successors`) reaches, breadth first, and the
  first invariant that is false on one of them (its depth).
* `orbits`: how many classes those states fall into under the group of the model's symmetry
  (every permutation of each permuted type's atoms; the constants must be fixed,
  `Ctx.renamingOk`).
* `closure`: how many reachable states have a renaming that is not reachable. A model whose
  reachable states are closed under the group has `0`; one that is not is not symmetric, and
  a reduction by its symmetry may answer otherwise than the plain search.
* `reduced_plain_steps`: the same reduction with the plain evaluator's steps, as an engine
  without the symmetric evaluator's refusals runs it, and how many reachable states lie in
  orbits it never reaches (`plain_states_missed`, with one of them).
* `reduced`: the search a checker with this symmetry runs, as the engine runs it with one
  worker (RFD0007): breadth first, each key (the least renaming in `Val.cmp`) kept once, the
  first state found for it explored, successors from the evaluator under the symmetry
  (`Ctx.successorsS`), invariants by `Ctx.predicateS`. Its `states` is the count the engine
  reports; it equals `orbits` when the model is symmetric (`Ctx.Reps.reach`). Its `error` is
  the evaluator's refusal, if any.

A tool, not part of what the theorems are about: nothing here is proved.
-/

namespace SpockIR

open Lean (Json toJson)

private def jn (n : Nat) : Json := toJson n

/-- Every permutation of `xs`. -/
partial def perms : List Nat → List (List Nat)
  | [] => [[]]
  | xs => xs.flatMap fun x => (perms (xs.erase x)).map (x :: ·)

/-- The tables of the whole group: one image list per permuted type, every combination. -/
def groupTables (c : Ctx) : List (List (TypeId × List Nat)) :=
  c.prog.model.symmetry.foldl (fun acc t =>
    let ps := perms (List.range (c.atomCount t))
    acc.flatMap fun tbl => ps.map fun p => tbl ++ [(t, p)]) [[]]

def keyOf (v : Val) : String := (encodeVal v).compress

/-- The least renaming of `s` under the group, in `Val.cmp`. -/
def canonOf (gs : List Renaming) (s : Val) : Val :=
  gs.foldl (fun best g => let r := s.rename g; if Val.cmp r best == .lt then r else best) s

def firstFalse (c : Ctx) (pred : FnId → Val → M Bool) (s : Val) : Option (Except String FnId) :=
  c.prog.model.invariants.findSome? fun f => match pred f s with
    | .ok true => none
    | .ok false => some (.ok f)
    | .error e => some (.error e.msg)

def errOf : Err → Json := fun e => Json.mkObj [("kind", Json.str e.kind), ("msg", Json.str e.msg)]

/-- Breadth-first search, keeping the first state of each key. Returns the states kept in the
order found, their depths, the first invariant failure `(depth, fn or error)`, and the first
evaluator error. -/
def bfs (c : Ctx) (cap : Nat) (inits : M (List Val)) (succ : Val → M (List Val))
    (pred : FnId → Val → M Bool) (key : Val → String) :
    Array Val × Option (Nat × Json) × Option Json × Bool := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut kept : Array Val := #[]
  let mut bad : Option (Nat × Json) := none
  let mut err : Option Json := none
  let mut capped := false
  let l0 := match inits with | .ok l => l | .error _ => []
  if let .error e := inits then err := some (errOf e)
  let mut frontier : Array Val := #[]
  for s in l0 do
    let k := key s
    if !seen.contains k then
      seen := seen.insert k; kept := kept.push s; frontier := frontier.push s
  let mut depth := 0
  while !frontier.isEmpty && err.isNone && !capped do
    for s in frontier do
      if bad.isNone then
        match firstFalse c pred s with
        | some (.ok f) => bad := some (depth, Json.mkObj [("fn", jn f)])
        | some (.error m) => bad := some (depth, Json.mkObj [("error", Json.str m)])
        | none => pure ()
    let mut next : Array Val := #[]
    for s in frontier do
      if err.isNone && !capped then
        match succ s with
        | .error e => err := some (errOf e)
        | .ok ys =>
          for y in ys do
            let k := key y
            if !seen.contains k then
              seen := seen.insert k; kept := kept.push y; next := next.push y
              if kept.size ≥ cap then capped := true
    frontier := next
    depth := depth + 1
  return (kept, bad, err, capped)

def badJson : Option (Nat × Json) → Json
  | none => Json.null
  | some (d, j) => Json.mkObj [("depth", jn d), ("what", j)]

/-- `symreach IR [CAP]`: one JSON line (see the module doc). -/
def symReach (irPath : String) (cap : Nat) : IO UInt32 := do
  let txt ← IO.FS.readFile irPath
  let prog ← match Json.parse txt >>= decodeProgram with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"{irPath}: {e}")
  match Ctx.load prog with
  | .error e =>
    IO.println (Json.mkObj [("load", errOf e)]).compress
    return 0
  | .ok c =>
    let tbls := groupTables c
    let okT := tbls.all c.renamingOk
    let gs := tbls.map Renaming.ofTable
    let (plain, pbad, perr, pcap) := bfs c cap c.initStates c.successors c.predicate keyOf
    if pcap then
      -- Too many states to compare: say so and stop before renaming every one of them.
      IO.println (Json.mkObj [("group", jn gs.length),
        ("plain", Json.mkObj [("states", jn plain.size), ("capped", toJson true)])]).compress
      return 0
    let set : Std.HashSet String := plain.foldl (fun t s => t.insert (keyOf s)) {}
    let orbits : Std.HashSet String := plain.foldl (fun t s => t.insert (keyOf (canonOf gs s))) {}
    let mut open_ := 0
    let mut example_ : Json := Json.null
    for s in plain do
      if gs.any (fun g => !set.contains (keyOf (s.rename g))) then
        open_ := open_ + 1
        if example_.isNull then example_ := encodeVal s
    let (red, rbad, rerr, rcap) :=
      bfs c cap c.initStatesS c.successorsS c.predicateS (fun s => keyOf (canonOf gs s))
    -- The same reduction with the plain evaluator's steps: what an engine without the
    -- symmetric evaluator's refusals answers.
    let (eng, ebad, eerr, ecap) :=
      bfs c cap c.initStates c.successors c.predicate (fun s => keyOf (canonOf gs s))
    let engOrbits : Std.HashSet String := eng.foldl (fun t s => t.insert (keyOf (canonOf gs s))) {}
    let mut emissed := 0
    let mut emissedEx : Json := Json.null
    for s in plain do
      if !engOrbits.contains (keyOf (canonOf gs s)) then
        emissed := emissed + 1
        if emissedEx.isNull then emissedEx := encodeVal s
    -- Orbits the reduced search reached that the plain search did not, and the converse.
    let redOrbits : Std.HashSet String := red.foldl (fun t s => t.insert (keyOf (canonOf gs s))) {}
    let missed := orbits.fold (fun n k => if redOrbits.contains k then n else n + 1) 0
    let extra := redOrbits.fold (fun n k => if orbits.contains k then n else n + 1) 0
    IO.println (Json.mkObj [
      ("group", jn gs.length), ("constants_fixed", toJson okT),
      ("plain", Json.mkObj [("states", jn plain.size), ("capped", toJson pcap),
        ("invariant", badJson pbad), ("error", perr.getD Json.null)]),
      ("orbits", jn orbits.size),
      ("closure", Json.mkObj [("open", jn open_), ("example", example_)]),
      ("reduced", Json.mkObj [("states", jn red.size), ("capped", toJson rcap),
        ("invariant", badJson rbad), ("error", rerr.getD Json.null),
        ("orbits_missed", jn missed), ("orbits_extra", jn extra)]),
      ("reduced_plain_steps", Json.mkObj [("states", jn eng.size), ("capped", toJson ecap),
        ("invariant", badJson ebad), ("error", eerr.getD Json.null),
        ("plain_states_missed", jn emissed), ("missed_example", emissedEx)])]).compress
    return 0

end SpockIR
