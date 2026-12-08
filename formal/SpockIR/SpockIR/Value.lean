import SpockIR.Syntax

/-!
# Values, and spock's order on them

`Val` mirrors `spock_ir::value::Value`. A set is a list without duplicates in spock's order, a
map a list of pairs sorted by key: the forms the engine makes, so that equal values are equal
lists. Spock's order (`spock_engine/src/order.rs`, RFD0001): `false < true`; integers by number;
atoms and constructors by index, then a constructor's fields in order; structs and tuples field
by field; sets, maps and sequences shorter first, then element by element, a map as its sorted
`(key, value)` pairs.
-/

namespace SpockIR

inductive Val where
  | bool (b : Bool)
  | int (n : Int)
  | atom (t : TypeId) (i : Nat)
  | struct (t : TypeId) (fields : List Val)
  | ctor (t : TypeId) (i : Nat) (fields : List Val)
  | tuple (elems : List Val)
  | set (elems : List Val)
  | seq (elems : List Val)
  | map (entries : List (Val × Val))
  deriving Inhabited, Repr

namespace Val

def tagRank : Val → Nat
  | .bool _ => 0 | .int _ => 1 | .atom .. => 2 | .struct .. => 3 | .ctor .. => 4
  | .tuple _ => 5 | .set _ => 6 | .seq _ => 7 | .map _ => 8

mutual
/-- Spock's order. Values of one type compare as the engine does; values of different shapes
(never compared by a well-typed program) are ordered by shape. Structural, so the kernel can
evaluate it. -/
def cmp : Val → Val → Ordering
  | .bool a, .bool b => compare a b
  | .int a, .int b => compare a b
  | .atom _ i, .atom _ j => compare i j
  | .ctor _ i xs, .ctor _ j ys => match compare i j with
    | .eq => cmpL xs ys
    | o => o
  | .struct _ xs, .struct _ ys => cmpL xs ys
  | .tuple xs, .tuple ys => cmpL xs ys
  | .set xs, .set ys => match compare xs.length ys.length with
    | .eq => cmpL xs ys
    | o => o
  | .seq xs, .seq ys => match compare xs.length ys.length with
    | .eq => cmpL xs ys
    | o => o
  | .map xs, .map ys => match compare xs.length ys.length with
    | .eq => cmpP xs ys
    | o => o
  | a, b => compare a.tagRank b.tagRank

/-- Lists, element by element; a proper prefix first. -/
def cmpL : List Val → List Val → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => match cmp a b with
    | .eq => cmpL as bs
    | o => o

/-- A map's entries, key then value. -/
def cmpP : List (Val × Val) → List (Val × Val) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | (a, x) :: as, (b, y) :: bs => match cmp a b with
    | .eq => match cmp x y with
      | .eq => cmpP as bs
      | o => o
    | o => o
end

instance : Ord Val := ⟨cmp⟩
instance : BEq Val := ⟨fun a b => cmp a b == .eq⟩

/-- Insert into a sorted, duplicate-free list. -/
def insertSorted (x : Val) : List Val → List Val
  | [] => [x]
  | y :: ys => match cmp x y with
    | .lt => x :: y :: ys
    | .eq => y :: ys
    | .gt => y :: insertSorted x ys

/-- A set's canonical form: sorted, without duplicates. -/
def normSet (xs : List Val) : List Val := xs.foldl (fun acc x => insertSorted x acc) []

def mkSet (xs : List Val) : Val := .set (normSet xs)

def memSorted (x : Val) (xs : List Val) : Bool := xs.any (fun y => cmp x y == .eq)

/-- Look a key up in a map's entries. -/
def lookup (k : Val) : List (Val × Val) → Option Val
  | [] => none
  | (k', v) :: rest => if cmp k k' == .eq then some v else lookup k rest

/-- Put a key's value, keeping the entries sorted by key. -/
def put (k v : Val) : List (Val × Val) → List (Val × Val)
  | [] => [(k, v)]
  | (k', v') :: rest => match cmp k k' with
    | .lt => (k, v) :: (k', v') :: rest
    | .eq => (k, v) :: rest
    | .gt => (k', v') :: put k v rest

def erase (k : Val) (es : List (Val × Val)) : List (Val × Val) :=
  es.filter (fun (k', _) => cmp k k' != .eq)

end Val

end SpockIR
