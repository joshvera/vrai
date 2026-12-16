import CertifiedRun.Driver

def main : IO UInt32 := do
  match ← CertifiedRun.check (← (← IO.getStdin).readToEnd) with
  | .ok () => IO.println "certified"; return 0
  | .error why => IO.println s!"uncertified: {why}"; return 1
