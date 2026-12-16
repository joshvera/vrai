import Pipeline.Surface.Tr.LiveClock.Census

def main : List String → IO Unit
  | [graphs] => Pipeline.Surface.Tr.LiveClock.census graphs
  | _ => throw <| IO.userError "expected inventory-filtered parser graphs"
