import Pipeline.Surface.Tr.RangeState.Census

def main : List String → IO Unit
  | [graphs,inventory] => Pipeline.Surface.Tr.RangeState.Clock.census graphs inventory
  | _ => throw <| IO.userError "expected parser graphs and translation-gaps inventory"
