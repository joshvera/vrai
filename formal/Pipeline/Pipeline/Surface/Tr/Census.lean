import Pipeline.Surface.Tr.Diff

/-!
# `pipeline trcensus`: the models the translator accepts (F0019 S4d)

One line per model of the corpus that spock lowers: whether the translator gives it a model
(`trFull`, typed by construction), the translator's reason where it does not, the settings no
verdict speaks about, and whether `elab` accepts it. The summary counts the refusals by reason,
most frequent first. A model spock refuses (the exporter's `lowered`) must be refused: the
command fails if the translator accepts more than `MAX_WIDER` of them (default 0), or refuses
one `elab` accepts. `check` does not mirror the effect checks (`Surface/Check/Base.lean`); the
translator runs the effect form's handle discipline on the steps (`trGraph`, `disciplineOf`), so
it accepts a model with effects that spock refuses only where that discipline does not reach: the
commit rule, a handler per key, two handler fields, a state the effect form does not lay out.
A model the translator accepts and `elab` refuses is not covered by
`pipeline trdiff`; `pipeline trirdiff` compares it with spock's IR.
-/

namespace Pipeline.Surface.Tr

open Lean

/-- A refusal without its position: what the summary counts. -/
def reasonOf (err : String) : String := (err.splitOn " at ").head!

def trcensus (graphs : String) (maxWider : Nat := 0) : IO UInt32 := do
  let mut refused : Std.HashMap String Nat := {}
  let mut models : Nat := 0
  let mut accepted : Nat := 0
  let mut beyond : Nat := 0
  let mut behind : Nat := 0
  let mut refusedBySpock : Nat := 0
  let mut invalid : Nat := 0
  for line in (← IO.FS.readFile graphs).splitOn "\n" do
    if line.all Char.isWhitespace then continue
    if (Json.parse line >>= (·.getObjVal? "error")).toOption.isSome then continue
    let g ← match Json.parse line >>= _root_.Surface.decodeGraph with
      | .ok g => pure g
      | .error e => throw (IO.userError s!"{graphs}: {e}")
    let some entry := g.files.head? | continue
    let erased := (SurfaceErase.file entry.ast).toOption
    let deps := g.files.tail.filterMap fun sf => match SurfaceErase.file sf.ast with
      | .ok a => some ((sf.module.getD "").replace "/" "::", a)
      | .error _ => none
    for (m, rust) in g.lowered do
      if let some why := rust then
        -- A model spock refuses: `check` refuses it before the translator sees it.
        refusedBySpock := refusedBySpock + 1
        if (trGraph g m).toOption.isSome then
          invalid := invalid + 1
          IO.println s!"accepted, and spock refuses it: {entry.path} {m}: {why}"
        continue
      models := models + 1
      let elabOk := match erased with
        | some f => (elabFull f m defaultFuel deps).toOption.isSome
        | none => false
      let res := trGraph g m
      let fields := [("spec", toJson entry.path), ("model", toJson m), ("elab", toJson elabOk)]
      match res with
      | .ok t =>
        accepted := accepted + 1
        if !elabOk then beyond := beyond + 1
        IO.println (Json.mkObj (fields ++ [("ok", toJson true), ("ignored", toJson t.ignored)])).compress
      | .error err =>
        if elabOk then behind := behind + 1
        refused := refused.insert (reasonOf err) (refused.getD (reasonOf err) 0 + 1)
        IO.println (Json.mkObj (fields ++ [("ok", toJson false), ("error", toJson err)])).compress
  IO.println (Json.mkObj [("models", toJson models), ("accepted", toJson accepted),
    ("accepted_elab_refuses", toJson beyond), ("refused_elab_accepts", toJson behind),
    ("spock_refuses", toJson refusedBySpock), ("accepted_spock_refuses", toJson invalid)]).compress
  for (reason, n) in refused.toList.mergeSort (fun a b => a.2 ≥ b.2) do
    IO.println s!"  {n} {reason}"
  -- The translator accepts every model `elab` does, and none that spock refuses (beyond
  -- `maxWider`, for a corpus of cases of the checks `check` does not mirror).
  return if behind == 0 && invalid ≤ maxWider && models > 0 then 0 else 1

end Pipeline.Surface.Tr
