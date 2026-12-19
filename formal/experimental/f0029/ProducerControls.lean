import Production
import Surface.Check.Expr

namespace F0029.Raw.Controls
open Surface Slice

-- The independent declaration at the raw boundary is enough to rule out
-- a plan that silently drops the check, even for identical source spans.
theorem cannotDrop {Γ : Env} {x : Ident} {p s : Span} (hit : Γ x.text = some .int)
    (c : Checked Γ (some (.scalar .nat)) (path x p s) (.scalar .nat)) :
    c.plan.source ≠ .base .int (.name x.text) := by
  have eq := (Sigma.mk.inj (c.origin.unique (.narrow hit))).2
  rw [eq_of_heq eq]
  intro bad
  cases bad

theorem cannotInsert {Γ : Env} {x : Ident} {p s : Span} (hit : Γ x.text = some .nat)
    (fits : Fits (.scalar .nat) w) (c : Checked Γ w (path x p s) (.scalar .nat)) :
    c.plan.source ≠ .asNat (.base .int (.name x.text)) := by
  have eq := (Sigma.mk.inj (c.origin.unique (.localVar hit fits))).2
  rw [eq_of_heq eq]
  intro bad
  cases bad

-- Deliberately identical byte ranges. Scopes and occurrence order must
-- still distinguish all reads and preserve both unchosen branches.
def env : Env := put (put (put (put empty "x" .int) "n" .nat) "p" .bool) "q" .bool
def values (p q : Bool) : Scope Value :=
  put (put (put (put empty "x" (.int (-1))) "n" (.int 5)) "p" (.bool p)) "q" (.bool q)
def int (z : Int) : Expr := .mk (.int z) default
def neg (z : Int) : Expr := .mk (.unary .neg (int z)) default
def flag (b : Bool) : Expr := .mk (.bool b) default
def var (x : String) := path ⟨x, default⟩ default default
def letIn (x : String) (a b : Expr) :=
  binding ⟨x, default⟩ default default default a b default default
def fork (g a b : Expr) := branch g a b default default
def rows (a b c : Expr) := fork (var "p") a (fork (var "q") b c)
def nil : Expr := .mk (.seq []) default
def one : Expr := .mk (.seq [int 7]) default
def wrap (a : Expr) : Expr := .mk (.block (.mk [] a default)) default
def wrapped := rows (wrap nil) one nil
def nested := rows (fork (flag true) nil nil) one nil
def mixed := rows (var "n") (var "x") (var "n")
def later := rows nil one nil
def last := rows nil nil one
def shadow := fork (letIn "x" (flag false) (var "x")) (int 9) (var "x")
def before := letIn "x" (var "x") (letIn "x" (flag true) (var "x"))
def leak := fork (letIn "y" (flag false) (var "y")) (int 9) (var "y")
def missing : Expr := .mk (.if_ (flag true) (.mk [] (int 0) default) none) default
def nat : Option Ty := some (.scalar .nat)
def integer : Option Ty := some (.scalar .int)
def boolean : Option Ty := some (.scalar .bool)

def run (e : Expr) (w : Option Ty) (p q : Bool) : Option TypedTLA.EvalRes := do
  let (_, code) ← compile env w e
  return TypedTLA.evalM cfg TypedTLA.FnEnv.empty (liftScope encode (values p q)) code

#guard run mixed none false true == some (.ok (.int (-1)))
#guard run mixed nat false true == some .err
#guard run mixed nat false false == some (.ok (.int 5))
#guard run mixed nat true true == some (.ok (.int 5))
#guard run later none true true == some (.ok (.seq []))
#guard run later none false true == some (.ok (.seq [.int 7]))
#guard run wrapped none false true == some (.ok (.seq [.int 7]))
#guard run nested none true true == some (.ok (.seq []))
#guard run last none false false == some (.ok (.seq [.int 7]))
#guard run shadow none false false == some (.ok (.int (-1)))
#guard run before none false false == some (.ok (.bool true))
#guard run (letIn "x" (var "x") (var "x")) none false true == some (.ok (.int (-1)))
#guard run (letIn "x" (int (2^63)) (flag true)) none false false == some .err
#guard run (fork (flag true) (int 1) (int (2^63))) none true true == some (.ok (.int 1))

#guard depth shadow == 3
#guard (produce 2 env none shadow).isNone
#guard (produce 3 env none shadow).isSome
#guard (compile empty none (letIn "x" (var "x") (int 0))).isNone
#guard (compile env none (.mk (.path ⟨[⟨"x", default⟩, ⟨"x", default⟩], default⟩) default)).isNone
#guard (compile env none (neg (2^63))).isNone

-- This comparison is test-only. Neither checker supplies the other's
-- premises, and only the original unpatched checker is imported here.
def referenceTy : Ty → Check.Ty
  | .scalar .int => .int
  | .scalar .nat => .nat
  | .scalar .bool => .bool
  | .seqInt => .seq .int

def initial : Check.St :=
  { model := default, units := #[default],
    body := { (default : Check.Body) with scopes := [[("n", .nat, .none), ("x", .int, .none),
      ("p", .bool, .none), ("q", .bool, .none)]] } }

def trials : List (Expr × Option Ty × Option Ty) :=
  [(int (-1), nat, none), (neg 1, nat, none), (neg 1, none, integer),
   (int 0, nat, nat), (neg 0, nat, nat), (var "n", integer, nat), (var "x", nat, nat),
   (flag true, integer, none), (var "missing", none, none), (missing, none, none),
   (fork (int 1) (int 1) (int 2), none, none),
   (fork (flag true) (int 1) (flag false), none, none),
   (fork (flag true) (int 1) (var "bad"), none, none),
   (fork (flag true) (int 1) (neg 1), nat, none),
   (fork (flag true) (int 1) (int (-1)), nat, none),
   (mixed, none, integer), (mixed, nat, nat), (shadow, none, integer),
   (before, none, boolean), (leak, none, none),
   (letIn "x" (var "x") (var "x"), none, integer),
   (.mk (.block (.mk [] (var "x") default)) default, nat, nat),
   (later, none, some .seqInt), (last, none, some .seqInt),
   (rows nil nil nil, none, none), (rows nil nil nil, some .seqInt, some .seqInt),
   (wrapped, none, some .seqInt), (nested, none, some .seqInt)]

-- Give every expression a separate recording key, without changing names,
-- node order, expected types or literal values. No parser claim is made.
def separated (i : Nat) : Expr → Expr
  | .mk (.unary op a) _ => .mk (.unary op (separated (4*i+1) a)) ⟨i,i+1⟩
  | .mk (.seq [a]) _ => .mk (.seq [separated (4*i+1) a]) ⟨i,i+1⟩
  | .mk (.block (.mk [] a p)) _ => .mk (.block (.mk [] (separated (4*i+1) a) p)) ⟨i,i+1⟩
  | .mk (.block (.mk [.let_ pat ty a r] b p)) _ =>
    .mk (.block (.mk [.let_ pat ty (separated (4*i+1) a) r] (separated (4*i+2) b) p)) ⟨i,i+1⟩
  | .mk (.if_ g (.mk [] a p) (some b)) _ =>
    branch (separated (4*i+1) g) (separated (4*i+2) a) (separated (4*i+3) b) p ⟨i,i+1⟩
  | .mk (.if_ g (.mk [] a p) none) _ =>
    .mk (.if_ (separated (4*i+1) g) (.mk [] (separated (4*i+2) a) p) none) ⟨i,i+1⟩
  | .mk k _ => .mk k ⟨i,i+1⟩

def reference (e : Expr) (w : Option Ty) (record : Bool) :=
  (Check.expr e (w.map referenceTy)).run {initial with record}

def agrees (e : Expr) (w expected : Option Ty) (record : Bool) : Bool :=
  (compile env w e).map Prod.fst == expected &&
  (reference e w record).toOption.map (·.1.ty) == expected.map referenceTy

#guard trials.length == 28
#guard (trials.filter fun (_,_,t) => t.isSome).length == 16
#guard trials.all fun (e, w, expected) => agrees e w expected false
#guard trials.all fun (e, w, expected) =>
  [false, true].all (agrees (separated 1 e) w expected)

-- Preserve the exact mismatches with recording, including the reason.
-- This is not the independent model-level SiteConflict classifier.
def conflicts := [15, 16, 17, 18, 21, 22, 23, 25, 26, 27]
#guard trials.zipIdx.all fun ((e,w,expected),i) =>
  if conflicts.contains i then
    expected.isSome && match reference e w true with
    | .error d => d.msg == "check: two expressions at this span have different types"
    | .ok _ => false
  else agrees e w expected true

-- Explicit reference successes outside this fragment. Never count a
-- rejection here as evidence of production rejection or a source limit.
#guard (reference nil boolean false).toOption.map (·.1.ty) == some .bool
#guard (compile env boolean nil).isNone
#guard (reference (neg (2^63)) none false).toOption.map (·.1.ty) == some .int

#print axioms needs_iff
#print axioms delayed_iff
#print axioms Order.hints
#print axioms Checked.origin
#print axioms locals_put
#print axioms Checked.scoped
#print axioms arms_exact
#print axioms Checked.reproduce
#print axioms Hints.order
#print axioms Reads.witness
#print axioms arms_complete
#print axioms Reads.complete
#print axioms produce_iff
#print axioms Reads.unique
#print axioms compile_iff
#print axioms compiled
#print axioms cannotDrop
#print axioms cannotInsert
end F0029.Raw.Controls
