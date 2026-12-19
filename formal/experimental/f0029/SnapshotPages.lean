import Stores

/- Untrusted, opt-in storage experiment. One file page in, one page out.
No part of this codec or work queue participates in a safety proof. -/
namespace F0029.Stores.Pages
open Pipeline TypedTLA

-- Lossless prefix keys for the small snapshot model. No fingerprints,
-- reordering of maps or sets, unsupported values, or clipped lengths.
private def digit (n : Nat) : Option Char :=
  if n < 10 then some (Char.ofNat ('0'.toNat + n)) else none

partial def pack (v : Val) (s := "") : Option String := do
  match v with
  | .bool b => return s.push (if b then 't' else 'f')
  | .atom n => return s.push (← digit n)
  | .pair a b => pack b (← pack a (s.push 'p'))
  | .inl a => pack a (s.push 'l')
  | .inr a => pack a (s.push 'r')
  | .map xs =>
    let mut out := (s.push 'm').push (← digit xs.length)
    for (k,v) in xs do out ← pack v (← pack k out)
    return out
  | .set xs =>
    let mut out := (s.push 's').push (← digit xs.length)
    for a in xs do out ← pack a out
    return out
  | _ => none

private partial def readKey (xs : List Char) : Option (Val × List Char) := do
  let c :: tail := xs | none
  match c with
  | 't' => return (.bool true,tail)
  | 'f' => return (.bool false,tail)
  | 'p' =>
    let (a,rest) ← readKey tail
    let (b,rest) ← readKey rest
    return (.pair a b,rest)
  | 'l' | 'r' =>
    let (a,rest) ← readKey tail
    return (if c == 'l' then .inl a else .inr a,rest)
  | 's' | 'm' =>
    let n :: more := tail | none
    guard n.isDigit
    let mut rest := more
    let mut vs := []
    let mut kvs := []
    for _ in [0:n.toNat - '0'.toNat] do
      let (a,after) ← readKey rest
      if c == 's' then
        vs := a :: vs
        rest := after
      else
        let (b,after) ← readKey after
        kvs := (a,b) :: kvs
        rest := after
    return (if c == 's' then .set vs.reverse else .map kvs.reverse,rest)
  | _ =>
    guard c.isDigit
    return (.atom (c.toNat - '0'.toNat),tail)

def unpack (s : String) : Option Val := do
  let (v,[]) ← readKey s.toList | none
  return v

-- Round-trip every generated key against its original structured value.
def checkedKey (v : Val) : Option String := do
  let k ← pack v
  guard (decide (unpack k = some v))
  return k

def expand (m : Model) (k : String) : Option (List String) := do
  let vs ← if k == "-" then do
      let r := m.evA (fun _ => none) m.init
      guard (!r.2 && !r.1.isEmpty && m.assumes.all (fun e => isTrue (m.ev (fun _ => none) e)))
      pure r.1
    else do
      let v ← unpack k
      guard (pack v == some k)
      let r := m.evA (Model.env v) m.next
      guard (!r.2 && (!m.deadlock || !r.1.isEmpty) &&
        m.invs.all (fun e => isTrue (m.ev (Model.env v) e)))
      pure r.1
  vs.mapM checkedKey

def page : IO Unit := do
  let m := transactions.model
  IO.FS.withFile "queue" .read fun input =>
    IO.FS.withFile "edges" .write fun output => do
      repeat
        let line ← input.getLine
        if line.isEmpty then break
        let k := line.trimAscii.toString
        let some ks := expand m k | throw (IO.userError "bad key, property or action")
        output.putStrLn (String.intercalate " " (k :: ks))

#guard (expand transactions.model "-").any fun ks =>
  !ks.isEmpty && ks.all fun k => (expand transactions.model k).any (!·.isEmpty)
#guard ["","m1f","l","0t","sX","pa"].all fun k => (unpack k).isNone
#guard (pack (.atom 10)).isNone && (pack (.set (List.replicate 10 (.atom 1)))).isNone &&
  (pack (.int 0)).isNone

end F0029.Stores.Pages
