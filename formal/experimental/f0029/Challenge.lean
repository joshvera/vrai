import Boundary

namespace F0029.Challenge
open Surface Surface.Check Slice Boundary

def start : St :=
  { model := default, units := #[default], record := true,
    body := { (default : Body) with scopes := [[("n", .nat, .none), ("x", .int, .none),
      ("p", .bool, .none), ("q", .bool, .none)]] } }

def chain (a b c : Expr) : Expr :=
  let second := Expr.mk (.if_ (localExpr "q" ⟨22,23⟩) (.mk [] b ⟨25,30⟩)
    (some c)) ⟨18,40⟩
  .mk (.if_ (localExpr "p" ⟨3,4⟩) (.mk [] a ⟨6,15⟩) (some second)) ⟨0,40⟩

def mixed := chain (localExpr "n" ⟨8,9⟩) (localExpr "x" ⟨27,28⟩) (localExpr "n" ⟨37,38⟩)
def emptySeq (i : Nat) : Expr := .mk (.seq []) ⟨i,i+2⟩
def single (i : Nat) : Expr := .mk (.seq [.mk (.int 7) ⟨i+1,i+2⟩]) ⟨i,i+3⟩
def later := chain (emptySeq 8) (single 26) (emptySeq 37)
def last := chain (emptySeq 8) (emptySeq 26) (single 36)

def checked (e : Expr) (w : Option Ty) (s := start) :=
  ((expr e w).run s).toOption

def ref (k : Kind) (x : String) : Input (.scalar k) := .base k (.name x)
def source (narrow : Bool) : Input (.scalar .int) :=
  let n := ref .int "n"
  let x := ref .int "x"
  .branch (ref .bool "p") n (.branch (ref .bool "q") (if narrow then .asNat x else x) n)

def sequence (final : Bool) : Input .seqInt :=
  let a := Input.one (.base .int (.num 7))
  .branch (ref .bool "p") .nil
    (.branch (ref .bool "q") (if final then .nil else a) (if final then a else .nil))

def environment (p q : Bool) : Scope Value :=
  put (put (put (put empty "x" (.int (-1))) "n" (.int 5)) "p" (.bool p)) "q" (.bool q)

def execute (e : Expr) (w : Option Ty) (src : Input t) (p q : Bool) :
    Option TypedTLA.EvalRes := do
  let code ← Boundary.compareSource e w start src
  return TypedTLA.evalM cfg TypedTLA.FnEnv.empty (liftScope encode (environment p q)) code

-- Dropping the check or inserting it at an unmarked visit both fail.
#guard execute mixed none (source false) false true == some (.ok (.int (-1)))
#guard execute mixed (some .nat) (source true) false true == some .err
#guard execute mixed (some .nat) (source true) false false == some (.ok (.int 5))
#guard (execute mixed none (source true) true false).isNone
#guard (execute mixed (some .nat) (source false) false false).isNone

def joins (want : Option Ty) (out : Ty) (conversion : Conversion) (atX : Option Ty) : Bool :=
  match checked mixed want with
  | none => false
  | some (v, s) =>
    v.ty == out && s.tyAt.get? (0,0,40) == some out && s.tyAt.get? (0,18,40) == some out &&
    s.wantAt.get? (0,27,28) == atX && s.wantAt.get? (0,8,9) == none &&
    s.wantAt.get? (0,37,38) == none && s.wantAt.get? (0,18,40) == none &&
    s.visits.map (·.conversion) == #[.absent,.absent,.absent,conversion,.absent,.absent]

#guard joins none .int .absent none
#guard joins (some .nat) .nat .narrow (some .nat)

-- Seed checked first and exactly once, emitted at its source position.
def seeded (e : Expr) (i : Nat) (positions : Array Nat) : Bool :=
  match checked e none with
  | none => false
  | some (v, s) =>
    v.ty == .seq .int && v.seed == some i && (s.visits.map (·.span.lo)) == positions &&
    s.visits.all (·.conversion == .absent) && s.wantAt.isEmpty

#guard seeded later 1 #[27,26,3,8,22,37,0]
#guard seeded last 2 #[37,36,3,8,22,26,0]
#guard execute later none (sequence false) false true == some (.ok (.seq [.int 7]))
#guard execute later none (sequence false) true true == some (.ok (.seq []))
#guard execute last none (sequence true) false false == some (.ok (.seq [.int 7]))
#guard (execute later none (sequence true) false false).isNone

-- The inner x shadows an Int with a Bool. The fallback must
-- resolve the original Int after the guard block closes.
def shadow : Expr :=
  let x : Path := ⟨[⟨"x", ⟨6,7⟩⟩], ⟨6,7⟩⟩
  let stmt := Stmt.let_ (.mk (.path x) x.span) none (.mk (.bool false) ⟨10,11⟩) ⟨5,12⟩
  let test := Expr.mk (.block (.mk [stmt] (localExpr "x" ⟨13,14⟩) ⟨4,15⟩)) ⟨4,15⟩
  .mk (.if_ test (.mk [] (.mk (.int 0) ⟨19,20⟩) ⟨18,21⟩)
    (some (localExpr "x" ⟨28,29⟩))) ⟨0,29⟩

def shadowSource : Input (.scalar .int) :=
  .branch (.bind "x" (.base .bool (.flag false)) (ref .bool "x"))
    (.base .int (.num 0)) (ref .int "x")

#guard execute shadow none shadowSource true true == some (.ok (.int (-1)))

def neg : Expr := .mk (.unary .neg (.mk (.int 1) ⟨1,2⟩)) ⟨0,2⟩
#guard (checked neg (some .nat)).isNone
#guard (checked (chain (.mk (.int 4) ⟨7,8⟩) neg (.mk (.int 0) ⟨37,38⟩)) (some .nat)).isNone
#guard execute neg none (.base .int (.num (-1))) false true == some (.ok (.int (-1)))
#guard match checked (.mk (.int 0) ⟨1,2⟩) (some .nat) with
  | some (v, s) => v.ty == .nat && s.tyAt.get? (0,1,2) == some .nat && s.wantAt.isEmpty &&
    s.visits.back?.map (·.conversion) == some .retype
  | none => false

-- Reuse one byte range in two distinct instance contexts.
#guard match checked (localExpr "x" ⟨7,8⟩) (some .nat) { start with inMono := true, within := some "A" } with
  | some (_, s) =>
    match checked (localExpr "x" ⟨7,8⟩) (some .int) { s with within := some "B" } with
    | some (_, z) => z.monoWant.get? ("A",0,7,8) == some .nat &&
      z.monoWant.get? ("B",0,7,8) == none && z.wantAt.isEmpty &&
      z.visits.map (·.owner) == #[some "A", some "B"] &&
      z.visits.map (·.conversion) == #[.narrow, .absent]
    | none => false
  | none => false

end F0029.Challenge
