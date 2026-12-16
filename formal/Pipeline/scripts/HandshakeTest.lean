import Pipeline.Surface.Tr.Handshake.Census

def main : List String → IO Unit
  | [graphs] => Pipeline.Surface.Tr.Handshake.census graphs
  | _ => throw <| IO.userError "expected inventory-filtered parser graphs"
