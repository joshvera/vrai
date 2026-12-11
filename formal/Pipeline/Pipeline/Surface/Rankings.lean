import Pipeline.Surface.Elab

/-!
# The rankings of a model (F0017 ML-S, read in Lean for M2b S4)

`rankings = [ranking(target, case, ..), ..]` (F0017 §7) names, for a spec the model refines
or a property it has, the levels that a liveness proof descends: a case is `when(guard,
[level, ..])` or, last, `[level, ..]`; a level is `(rank, helper)`, with `rank` a function of
the state to `Int` or an integer literal, and `helper` an action of the model's fairness or
`none`. `elab` does not read them: they do not change the model's meaning. A proof generator
reads them here.
-/

namespace Pipeline.Surface

open TypedTLA

/-- A level's rank. -/
inductive RankD where
  | fn (e : TExpr)
  | lit (n : Int)

/-- A level: its rank, and its helper as an index into the model's fairness (`none` for
`none`). -/
structure LevelD where
  rank : RankD
  helper : Option Nat

/-- A case: its guard (`none` for the last, unguarded case) and its levels. -/
structure CaseD where
  guard : Option TExpr
  levels : List LevelD

/-- A ranking: what it is for (`spec` path or property name, as written) and its cases. -/
structure RankingD where
  target : String
  cases : List CaseD

private def argVal : Arg → Expr
  | .mk _ e => e

/-- The model's fairness entries, as the paths of their actions: `none` for one that is not
`weakly_fair(Owner::f)` or `strongly_fair(Owner::f)`. -/
private def fairPaths : Option Expr → List (Option (List String))
  | some (.seq es) => es.map fun
    | .call (.path [_]) [.mk none (.path p)] => some p
    | _ => none
  | _ => []

/-- **The rankings of model `name`**, read and elaborated, with the files the model's file uses
in `deps`. -/
def elabRankings (file : File) (name : String) (fuel : Nat := defaultFuel)
    (deps : List (String × File) := []) : E (List RankingD) := do
  let entries ← entriesOf file.items fuel name
  let d ← elabEntries file.items entries deps fuel
  let setting (k : String) : Option Expr := entries.findSome? fun
    | .set key v => if key == k then some v else none
    | _ => none
  let fair := fairPaths (setting "fairness")
  unless fair.length == d.model.fairness.length do
    throw "rankings: the fairness is not a list of weakly_fair/strongly_fair of actions"
  let some rs := setting "rankings" | return []
  let .seq rs := rs | throw "rankings: not a list"
  let level : Expr → E LevelD
    | .tuple [r, h] => do
      let rank ← match r with
        | .int n => pure (.lit n)
        | ref => .fn <$> elabStateFn d.sig fuel .int ref
      let helper ← match h with
        | .path ["none"] => pure none
        | .path p => match fair.findIdx? (· == some p) with
          | some k => pure (some k)
          | none => throw s!"rankings: {"::".intercalate p} is not in the fairness"
        | _ => throw "rankings: a helper is an action or none"
      return { rank, helper }
    | _ => throw "rankings: a level is (rank, helper)"
  let levels : Expr → E (List LevelD)
    | .seq ls => ls.mapM level
    | _ => throw "rankings: levels are a list"
  rs.mapM fun
    | .call (.path ["ranking"]) (t :: cs) => do
      let target ← match argVal t with
        | .path p => pure ("::".intercalate p)
        | _ => throw "rankings: a target is a path"
      let cases ← cs.mapM fun c => match argVal c with
        | .call (.path ["when"]) [g, ls] => do
          return { guard := some (← elabPred d.sig fuel (argVal g)), levels := ← levels (argVal ls) }
        | ls => do return { guard := none, levels := ← levels ls }
      return { target, cases }
    | _ => throw "rankings: an entry is ranking(target, case, ..)"

end Pipeline.Surface
