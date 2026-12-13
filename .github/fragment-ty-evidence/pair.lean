import Surface.Check.Base
open Surface.Check

def types : List Ty := [
  .bool, .int, .nat, .range "0" "1", .range "0" "2", .range "00" "1", .range "-1" "1",
  .range "" "a", .range "β" "δ", .range "β" "ε",
  .def_ 0, .def_ 1, .def_ 2, .def_ 18446744073709551616, .def_ 18446744073709551617,
  .option .nat, .option .int, .option (.option .nat), .option (.def_ 1),
  .set .nat, .set .int, .seq .nat, .seq .int, .seq (.option (.def_ 2)),
  .map .nat .bool, .map .int .bool, .map .nat .int, .map .bool .nat,
  .tuple [], .tuple [.int], .tuple [.int, .bool], .tuple [.bool, .int], .tuple [.int, .nat],
  .tuple [.tuple []], .tuple [.tuple [], .tuple []], .tuple [.tuple [.nat]],
  .tuple [.option (.seq .nat), .map .int (.set (.tuple [.def_ 3]))],
  .tuple [.option (.seq .nat), .map .int (.set (.tuple [.def_ 4]))],
  .map (.seq .bool) .nat, .map (.set .bool) .nat,
  .bv false 0, .bv false 8, .bv true 8, .bv false 16, .bv true 64, .bv true 65,
  .tuple (List.replicate 32 .nat), .tuple (List.replicate 31 .nat ++ [.int]),
  Nat.repeat Ty.option 32 .bool, Nat.repeat Ty.option 32 .nat
]

def main : IO Unit := do
  for (x, i) in types.zipIdx do
    for (y, j) in types.zipIdx do
      let same := x == y
      unless same == (i == j) do throw (IO.userError s!"unexpected equality at {i},{j}")
      IO.println s!"{i},{j} eq={same} compatible={compatible x y} needsCoerce={needsCoerce x y} coerceTy={reprStr (coerceTy x y)}"
