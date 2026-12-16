import Surface

open Surface

/-- Check the identities the typed translator actually receives, in source order. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected raw AST dump")
  let mut seen := []
  for line in ← IO.FS.lines path do
    let g ← IO.ofExcept (decodeGraph (← IO.ofExcept (Lean.Json.parse line)))
    let (expected, inherent) : List String × List String := match g.entry with
      | "tools/surface/opt_in/inherent.spock" =>
        (["<Bit as Cell>::new", "<Bit as Cell>::new", "<Bit as Cell>::put",
          "<Bit as Cell>::put", "<Bit as Cell>::put", "<Bit as Cell>::read", "<Bit as Cell>::pair",
          "<Bit as Cell>::put", "<Bit as Cell>::put"], ["Bit::new", "Bit::put"])
      | "tools/surface/opt_in/pair_bool.spock" | "tools/surface/opt_in/pair_int.spock" =>
        -- pair.1 is opaque from the impl's fn result. The first put returns
        -- another opaque receiver from the trait's action signature.
        (["<Bit as Cell>::new", "<Bit as Cell>::pair",
          "<Bit as Cell>::put", "<Bit as Cell>::put"], ["Bit::put"])
      | "tools/surface/opt_in/shared.spock" =>
        (["<Bit as First>::new", "<Bit as Second>::new", "<Bit as First>::put",
          "<Bit as Second>::put", "<Bit as First>::put", "<Bit as Second>::put",
          "<Bit as First>::put", "<Bit as Second>::put", "<Bit as First>::put",
          "<Bit as Second>::put", "<Bit as Second>::pair", "<Bit as First>::put",
          "<Bit as Second>::put"], [])
      | _ => ([], [])
    if expected.isEmpty then continue
    let .ok st := Check.checkModel g "m" true | throw (IO.userError s!"{g.entry}: refused")
    let calls := st.resAt.toList.filterMap fun
      | ((0, lo, _), .fn key) => some (lo, key)
      | _ => none
    let keys := (calls.mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd
    unless keys == expected ++ ["S::init", "S::next"] && keys.all st.fnDefs.contains && st.effects.isEmpty &&
        ["Bit::new", "Bit::put"].filter st.fnDefs.contains == inherent do
      throw (IO.userError s!"{g.entry}: incorrect callable identities {keys}")
    if seen.contains g.entry then throw (IO.userError "duplicate callable control")
    seen := g.entry :: seen
    IO.println s!"{g.entry}: {keys}"
  unless seen.length == 4 do throw (IO.userError "missing callable control")
