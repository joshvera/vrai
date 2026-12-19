import InductionColumns
import Lean.Elab.Command

namespace F0029.Induction.Columns
open TypedTLA Machine
abbrev Code := List String

def andAll (ps : List String) := ps.foldr (fun p q => prop p "∧" q) "True"
def carrier (n : Nat) := list ((List.range n).map atom)

partial def bounds : Cell → List String
  | .pair a b => bounds a ++ bounds b
  | .table vs => vs.flatMap fun (_,v) => match v with
    | .tag x ts => [prop x "∈" (list ts)]
    | .number x => [app "fits" x]
    | _ => []
  | .number x => [app "fits" x]
  | .set v n => ["(∀ i ∈ " ++ v ++ ", i ∈ (" ++ carrier n ++ " : List Val))"]
  | _ => []

partial def literal : Val → Build String
  | .bool b => return app "Val.bool" (toString b)
  | .int i => return app "Val.int" ("(" ++ toString i ++ ")")
  | .atom i => return atom i
  | .inl v => return app "Val.inl" (← literal v)
  | .inr v => return app "Val.inr" (← literal v)
  | _ => throw "unsupported initial data"

/-- Project payloads only at columns whose encoding restores the same tag.
The kernel checks the reconstructed list against all source starts. -/
partial def unpack : Cell → Val → Build (List String)
  | .pair a b, .pair l r => return (← unpack a l) ++ (← unpack b r)
  | .table xs, .map kvs => do
    unless xs.length == kvs.length do throw "inconsistent initial table width"
    return (← (xs.zip kvs).mapM fun ((k,a),(j,v)) => do
      unless k.val == j do throw "inconsistent initial table key"
      unpack a v).flatten
  | .number _, .int i => return ["(" ++ toString i ++ ")"]
  | .number _, _ => throw "expected integer initial field"
  | .flag _, .bool b => return [toString b]
  | .flag _, _ => throw "expected Boolean initial field"
  | .set .., .set xs | .symbolicSet _, .set xs => return [list (← xs.mapM literal)]
  | _, v => return [← literal v]

-- Corrupt initial tags cannot be projected into a seemingly valid row.
#guard (unpack (.number "") (.bool false)).toOption.isNone
#guard (unpack (.flag "") (.int 0)).toOption.isNone

def signature (row : Cell) : Code :=
  ["abbrev Row := " ++ String.intercalate " × " (types row),
   "def encode (x : Row) : Val := " ++ row.raw,
   "def dom (x : Row) : Prop := " ++ andAll (bounds row)]

structure Condition where
  raw : String
  claim : String
  lemmas : Code := []
  rules : List String := []

def parts :=
  "bothOk, Bool.and_eq_true, decide_eq_true_eq, both_true, and_true, _root_.and_true, true_and, " ++
  "or_left, imp_left, test_true, test_not, test_and, empty_card, List.forall_mem_cons, " ++
  "List.not_mem_nil, false_implies, implies_true, forall_const, negateOk, andOk, orOk, Bool.or_eq_true, " ++
  "Bool.not_eq_true', Bool.eq_false_iff, ne_eq, every_iff, mem_sortVals"

def suffixId (base : String) (path : List Bool) :=
  base ++ String.join (path.map fun b => if b then "R" else "L")

def domainProof (row : Cell) (v : String) (n : Nat) : String :=
  let pos := (bounds row).idxOf ((bounds (.set v n)).headD "")
  "h" ++ String.join (List.replicate pos ".2") ++ ".1"

partial def condition (n : Nat) (row : Cell) (i : Nat) (path : List Bool)
    (e : Machine.Term) : Build Condition := do
  let ρ := [("self",row)]
  if let .conj a b := e then
    if let .ok (.bool false) := fixed n ρ a then
      return ⟨"(.ok (.bool false))", "False", [], []⟩
    let l ← condition n row i (path ++ [false]) a
    let r ← condition n row i (path ++ [true]) b
    return ⟨app "andR" l.raw r.raw, prop l.claim "∧" r.claim,l.lemmas ++ r.lemmas,l.rules ++ r.rules⟩
  if let .all x d body := e then
    if let .set s m ← symbolic n ρ d then
      let key := suffixId ("test" ++ toString i) path
      let defn := "def " ++ key ++ " (x : Row) := instanceAt checked " ++ toString i ++
        " " ++ toString path ++ " (encode x)"
      let raw := app "every" (app key "x") (app "sortVals" s)
      let mut ps := []
      let mut es := []
      let mut names := []
      for j in List.range m do
        let (r,p) ← (← symbolic n ((x,.elt (.atom j))::ρ) body).test
        ps := ps ++ [prop (prop (atom j) "∈" s) "→" p]
        let name := "e" ++ toString j
        es := es ++ ["  have " ++ name ++ " : " ++ key ++ " x " ++ atom j ++
            " = " ++ r ++ " := by kernel_rfl"]
        names := names ++ [name]
      let eq := "theorem " ++ key ++ "_spec (x : Row) (h : dom x) : " ++ raw ++
        " = .ok (.bool true) ↔ " ++ andAll ps ++ " := by\n" ++
        String.intercalate "\n" es ++ "\n  rw [boundedEvery " ++ domainProof row s m ++
        "]\n  simp only [" ++ parts ++ ", " ++ String.intercalate ", " names ++ "]"
      return ⟨raw,andAll ps,[defn,eq],[key ++ "_spec x h"]⟩
  let (r,p) ← (← symbolic n ρ e).test
  return ⟨r,p,[],[]⟩

def claims (c : Checked g name) (row : Cell) : Build Code := do
  let rows ← c.source.initial.1.mapM fun v => do return tuple (← unpack row v)
  let cs ← c.source.checks.zipIdx.mapM fun (e,i) => do
    match condition c.source.size row i [] e with
    | .ok claim => return claim
    | .error why =>
      let offset := c.source.index 0
      if i < offset then throw s!"generated check {i}: {why}"
      let j := i - offset
      let some ref := c.source.frame.header.invs[j]? | throw s!"check {i}: {why}"
      throw s!"invariant {j} ({ref.key.1}::{ref.key.2}): {why}"
  let rules := cs.flatMap (·.rules)
  let simplifiers := String.intercalate ", " (rules ++ ["observed", "eqn", "inv", "List.all_cons",
      "List.all_nil", "Bool.and_eq_true", "isTrue_iff", parts])
  let eqn := "  have eqn : checked.source.observations (encode x) = " ++
    list (cs.map (·.raw)) ++ " := by kernel_rfl"
  return signature row ++ cs.flatMap (·.lemmas) ++
    ["def inv (x : Row) : Prop := " ++ andAll (cs.map (·.claim)),
     "theorem reads (x : Row) (h : dom x) : observed checked (encode x) = true ↔ inv x := by\n" ++
       eqn ++ "\n  simp only [" ++ simplifiers ++ "]",
     "def cols : Columns checked Row := ⟨encode, dom, inv, reads⟩",
     "def startRows : List Row := " ++ list rows,
     "theorem base : Initialization checked cols.rep := by\n" ++
       "  apply cols.initialization startRows initialized (by kernel_rfl)\n" ++
       "  change ∀ x ∈ startRows, dom x\n  simp [dom, fits, startRows]"]

open Lean Elab Command in
def elaborate (code : Code) : CommandElabM Unit := do
  for line in code do
    if line.contains "missingColumn" then throwError "incomplete symbolic row"
    let stx ← ofExcept (Parser.runParserCategory (← getEnv) `command line)
    elabCommand stx

end F0029.Induction.Columns
