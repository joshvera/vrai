import SpockIR

/-!
Reading a binary certificate (`spock check --certificate FILE.bin`, F0014 §2, binary
certificates). Untrusted like the JSON reader: a wrong decoding can only make `certify` fail,
since the checker recomputes every state's successors and compares values.

Layout, all integers little-endian (`spock_engine::cert::Certificate::write_binary`):

```text
"SPOCKCRT"  u32 version  u32 0
u64 h  header: h bytes of JSON (spec, model, program, version, refinement, init, fairness, helpers, depth)
u64 t  u64 entry_end[t]  entry bytes   value table: entry i = bytes[end[i-1]..end[i]]
u64 n  u32 node[n]                     node i is entry node[i]
u64 edge_end[n]  u64 m  u32 target[m]  node i's successors = target[edge_end[i-1]..edge_end[i]]
```

A table entry is a value (`spock_ir::value_bytes`): a tag byte, then LEB128 varints (zigzag
for `Int`); tag 11 and an index is an earlier entry.
-/

namespace SpockCert.Bin

open Lean (Json)
open SpockIR

def magic : ByteArray := "SPOCKCRT".toUTF8

/-- A cursor over the file's bytes. -/
abbrev R := StateT Nat (Except String)

def need (b : ByteArray) (n : Nat) : R Unit := do
  unless (← get) + n ≤ b.size do throw s!"the file ends early (at byte {← get}, need {n})"

def u8 (b : ByteArray) : R UInt8 := do
  need b 1
  let p ← get
  set (p + 1)
  return b.get! p

def le (b : ByteArray) (width : Nat) : R Nat := do
  need b width
  let p ← get
  set (p + width)
  return (List.range width).foldr (fun i acc => acc * 256 + (b.get! (p + i)).toNat) 0

def u32 (b : ByteArray) : R Nat := le b 4
def u64 (b : ByteArray) : R Nat := le b 8

def uvarint (b : ByteArray) : R Nat := do
  let mut n := 0
  let mut shift := 0
  for _ in [0:10] do
    let x ← u8 b
    n := n + (x.toNat % 128) * 2 ^ shift
    if x < 128 then return n
    shift := shift + 7
  throw "a varint is longer than 64 bits"

/-- One value at the cursor; `table` holds the entries before this one. -/
partial def value (b : ByteArray) (table : Array Val) : R Val := do
  let many : R (List Val) := do
    let n ← uvarint b
    let mut xs := #[]
    for _ in [0:n] do
      xs := xs.push (← value b table)
    return xs.toList
  match (← u8 b).toNat with
  | 0 => return .bool false
  | 1 => return .bool true
  | 2 => do
    let z ← uvarint b
    return .int (if z % 2 == 0 then Int.ofNat (z / 2) else -Int.ofNat (z / 2) - 1)
  | 3 => return .atom (← uvarint b) (← uvarint b)
  | 4 => return .struct (← uvarint b) (← many)
  | 5 => return .ctor (← uvarint b) (← uvarint b) (← many)
  | 6 => return .tuple (← many)
  | 7 => return Val.mkSet (← many)
  | 8 => return .seq (← many)
  | 9 => do
    let n ← uvarint b
    let mut es := #[]
    for _ in [0:n] do
      es := es.push (← value b table, ← value b table)
    return .map (es.foldl (fun acc (k, v) => Val.put k v acc) [])
  | 11 => do
    let i ← uvarint b
    match table[i]? with
    | some v => return v
    | none => throw s!"value table entry {i} is not before this one"
  | tag => throw s!"unsupported value tag {tag}"

/-- What both certificate formats give the loader. -/
structure Doc where
  /-- The JSON object with `program` and the certificate's fields but `nodes` and `edges`. -/
  head : Json
  nodes : Array Val
  edges : Array (Array Nat)

def isBinary (bytes : ByteArray) : Bool :=
  bytes.size ≥ 8 && bytes.extract 0 8 == magic

def read (bytes : ByteArray) : Except String Doc := (go.run' 8) where
  go : R Doc := do
    let version ← u32 bytes
    unless version == 3 do throw s!"binary certificate version {version}; this checker reads 3"
    let _ ← u32 bytes
    let h ← u64 bytes
    need bytes h
    let p ← get
    let text ← match String.fromUTF8? (bytes.extract p (p + h)) with
      | some s => pure s
      | none => throw "the header is not UTF-8"
    let head ← match Json.parse text with
      | .ok j => pure j
      | .error e => throw s!"header: {e}"
    set (p + h)
    -- The value table, entry by entry, each read from where the last ended.
    let t ← u64 bytes
    let mut ends := #[]
    for _ in [0:t] do
      ends := ends.push (← u64 bytes)
    let base ← get
    let mut table : Array Val := #[]
    let mut start := 0
    for e in ends do
      set (base + start)
      table := table.push (← value bytes table)
      unless (← get) == base + e do throw s!"value table entry {table.size - 1} has trailing bytes"
      start := e
    set (base + start)
    let n ← u64 bytes
    let mut nodes := #[]
    for _ in [0:n] do
      let i ← u32 bytes
      match table[i]? with
      | some v => nodes := nodes.push v
      | none => throw s!"node {nodes.size} names table entry {i}, which is not there"
    let mut edgeEnds := #[]
    for _ in [0:n] do
      edgeEnds := edgeEnds.push (← u64 bytes)
    let m ← u64 bytes
    let mut targets := #[]
    for _ in [0:m] do
      targets := targets.push (← u32 bytes)
    unless (← get) == bytes.size do throw "trailing bytes after the edges"
    let mut edges := #[]
    let mut from_ := 0
    for e in edgeEnds do
      unless from_ ≤ e && e ≤ m do throw "edge ends out of order"
      edges := edges.push (targets.extract from_ e)
      from_ := e
    return { head, nodes, edges }

end SpockCert.Bin
