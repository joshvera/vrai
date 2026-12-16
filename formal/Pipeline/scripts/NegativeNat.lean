import Pipeline.Surface.Tr.Model

-- The sampler only makes well-typed Nat values. Apply the translator's
-- declared-type predicate directly, without putting -1 into a model run.
#eval show IO Unit from do
  let .ok (some p) := Pipeline.Surface.Tr.typeOkOf
      { units := #[], model := default } .nat .int 0
    | throw (IO.userError "missing Nat predicate")
  for n in [(-2 : Int), -1, 0] do
    let .ok (.bool b) := TypedTLA.evalM Pipeline.Surface.elabCfg .empty
        (Pipeline.Model.env (.int n)) p.e
      | throw (IO.userError s!"Nat predicate failed at {n}")
    IO.println s!"Nat({n}) = {b}"
