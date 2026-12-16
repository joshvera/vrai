import Pipeline.Surface.Tr.TideFerry.Census

def main : List String → IO Unit
  | [graphs] => Pipeline.Surface.Tr.TideFerry.census graphs
  | _ => throw <| IO.userError "expected inventory-filtered parser graphs"
