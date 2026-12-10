import Pipeline.SymModel

/-!
# A lost update (`spock/specs/lost_update.spock`, `two_procs`), in Typed TLA

Two processes read a shared counter into a register and write the register plus one. spock
finds the invariant `no_lost_update` violated at depth 5. State: `(x, (pc, reg))`; processes are
atoms `0..n`; `pc` values `Read`, `Write`, `Done` are `0`, `1`, `2`; `self.pc.len()` is the
number of processes, written as the literal `n` (Typed TLA has no map size). `deadlock = false`.

`symModel n` is the model under the symmetry of its processes: `Proc` is a constant, not a
literal set, since a symmetry forbids naming a permuted atom.
-/

namespace Pipeline.LostUpdate

open TypedTLA

def int (k : Int) : Expr := .intLit k
def self : Expr := .var "self"
def x (s : Expr) : Expr := .fst s
def pc (s : Expr) : Expr := .fst (.snd s)
def reg (s : Expr) : Expr := .snd (.snd s)
def mk (x pc reg : Expr) : Expr := .pair x (.pair pc reg)

/-- `Proc`, as a literal. -/
def procLit (n : Nat) : Expr :=
  (List.range n).foldr (fun a acc => .setInsert (.atomLit a) acc) .setEmpty

/-- `Proc`: the literal, or the constant when `named`. -/
def procs (n : Nat) (named : Bool) : Expr := if named then .var "Proc" else procLit n
def mapAll (n : Nat) (named : Bool) (e : Expr) : Expr :=
  if named then .mapOf "ma.p" (procs n named) e
  else (List.range n).foldl (fun m a => .mapUpdate m (.atomLit a) e) .mapEmpty

def init (n : Nat) (named : Bool) : Action :=
  .ret (mk (int 0) (mapAll n named (int 0)) (mapAll n named (int 0)))

def read : Action :=
  .req (.eq (.mapIdx (pc self) (.var "p")) (int 0))
    (.ret (mk (x self) (.mapUpdate (pc self) (.var "p") (int 1))
      (.mapUpdate (reg self) (.var "p") (x self))))

def write : Action :=
  .req (.eq (.mapIdx (pc self) (.var "p")) (int 1))
    (.ret (mk (.add (.mapIdx (reg self) (.var "p")) (int 1))
      (.mapUpdate (pc self) (.var "p") (int 2)) (reg self)))

def next (n : Nat) (named : Bool) : Action := .oneOf "p" (procs n named) (.any [read, write])

/-- `all p: Proc { pc[p] == Done } ==> x == pc.len()`. -/
def noLostUpdate (n : Nat) (named : Bool) : Expr :=
  .imp (.forallIn "p" (procs n named) (.eq (.mapIdx (pc self) (.var "p")) (int 2)))
    (.eq (x self) (int n))

def model (n : Nat) (named : Bool := false) : Model where
  deadlock := false
  init := init n named
  next := next n named
  invs := [noLostUpdate n named]

/-- **The model under the symmetry of its processes.** -/
def symModel (n : Nat) : SymModel where
  model := model n true
  consts := [("Proc", procLit n)]
  sym := [(0, n)]

end Pipeline.LostUpdate
