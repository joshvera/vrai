import Pipeline.Model

/-!
# A lost update (`spock/specs/lost_update.spock`, `two_procs`), in Typed TLA

Two processes read a shared counter into a register and write the register plus one. spock
finds the invariant `no_lost_update` violated at depth 5. State: `(x, (pc, reg))`; processes are
atoms `0..n`; `pc` values `Read`, `Write`, `Done` are `0`, `1`, `2`; `self.pc.len()` is the
number of processes, written as the literal `n` (Typed TLA has no map size). `deadlock = false`.
-/

namespace Pipeline.LostUpdate

open TypedTLA

def int (k : Int) : Expr := .intLit k
def self : Expr := .var "self"
def x (s : Expr) : Expr := .fst s
def pc (s : Expr) : Expr := .fst (.snd s)
def reg (s : Expr) : Expr := .snd (.snd s)
def mk (x pc reg : Expr) : Expr := .pair x (.pair pc reg)

def procs (n : Nat) : Expr :=
  (List.range n).foldr (fun a acc => .setInsert (.atomLit a) acc) .setEmpty
def mapAll (n : Nat) (e : Expr) : Expr :=
  (List.range n).foldl (fun m a => .mapUpdate m (.atomLit a) e) .mapEmpty

def init (n : Nat) : Action := .ret (mk (int 0) (mapAll n (int 0)) (mapAll n (int 0)))

def read : Action :=
  .req (.eq (.mapIdx (pc self) (.var "p")) (int 0))
    (.ret (mk (x self) (.mapUpdate (pc self) (.var "p") (int 1))
      (.mapUpdate (reg self) (.var "p") (x self))))

def write : Action :=
  .req (.eq (.mapIdx (pc self) (.var "p")) (int 1))
    (.ret (mk (.add (.mapIdx (reg self) (.var "p")) (int 1))
      (.mapUpdate (pc self) (.var "p") (int 2)) (reg self)))

def next (n : Nat) : Action := .oneOf "p" (procs n) (.any [read, write])

/-- `all p: Proc { pc[p] == Done } ==> x == pc.len()`. -/
def noLostUpdate (n : Nat) : Expr :=
  .imp (.forallIn "p" (procs n) (.eq (.mapIdx (pc self) (.var "p")) (int 2))) (.eq (x self) (int n))

def model (n : Nat) : Model where
  deadlock := false
  init := init n
  next := next n
  invs := [noLostUpdate n]

end Pipeline.LostUpdate
