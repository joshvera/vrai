import RowAccount
import Pipeline.Surface.Tr.Expr
import ConstantControls
import Surface.Check.Expr

/-! M2 comparisons use the unmodified checker. Keep expression keys,
path resolution keys and binding keys separate except in the alias mutant. -/
namespace F0029.Raw.Provider.Controls
open Surface

def atPos (i : Nat) : Span := ⟨i,i+1⟩

def refAt (x : String) (i : Nat) (aliasPath := false) : Expr :=
  path ⟨x, atPos (i+200)⟩ (atPos (if aliasPath then 99 else i+100)) (atPos i)

def chain (a b c : Expr) : Expr :=
  branch (refAt "p" 2) a (branch (refAt "q" 5) b c (atPos 15) (atPos 4)) (atPos 12) (atPos 1)

def reversed (aliasPath := false) :=
  chain (refAt "x" 3 aliasPath) (refAt "n" 6 aliasPath) (refAt "n" 7)

def laterSeed := chain (.mk (.seq []) (atPos 3))
  (.mk (.seq [.mk (.int 7) (atPos 8)]) (atPos 6)) (.mk (.seq []) (atPos 7))

def letAt (i : Nat) (x : String) (k : ExprKind) (b : Expr) : Expr :=
  binding ⟨x, atPos (i+200)⟩ (atPos (i+100)) (atPos (i+50)) (atPos (i+60))
    (.mk k (atPos (i+10))) b (atPos (i+70)) (atPos i)

def closedRows :=
  letAt 20 "p" (.bool false) (letAt 21 "q" (.bool true)
    (letAt 22 "n" (.int 5) (letAt 23 "x" (.int (-1)) (reversed false))))

def forFn : Check.St :=
  { model := default, units := #[default], record := true, within := some "A::choose",
    body := { ctx := .fn, scopes := [[("n", .nat, .none), ("x", .int, .none),
      ("p", .bool, .none), ("q", .bool, .none)]] } }

def forConst : Check.St :=
  { model := default, units := #[default], record := true, body := Check.freshBody (.const false) }

def fnCheck (n : Nat) (e : Expr) (t : Check.Ty) :=
  (Check.blockAt n (.mk [] e default) (some t)).run forFn

def constCheck (n : Nat) :=
  (Check.exprAt n closedRows (some .nat)).run forConst

def visits (s : Check.St) := s.typed.map (·.2.1.lo)
def early (r : Except Check.Diag (Check.V × Check.St)) : Bool :=
  match r with
  | .error d => d.msg == "check: recursion deeper than checkDepth"
  | .ok _ => false

open Pipeline.Surface.Tr Account

def fnEnv : TypedTLA.TyEnv
  | "p" | "q" => some .bool
  | "x" | "n" => some .int
  | _ => none

def caller (s : Check.St) : Cx :=
  { st := s, unit := 0, key := "A::choose", fn := "choose",
    locals := [("p","p"),("q","q"),("x","x"),("n","n")] }

def fnTr (s : Check.St) (e : Expr) (n : Nat) :=
  trBlockAt n .empty fnEnv (caller s) .int [] e

def constTr (s : Check.St) (n : Nat) :=
  trDest n .empty (fun _ => none) { st := s, unit := 0, fn := "limit" } .nat .int closedRows

def seedTr (s : Check.St) (n : Nat) :=
  tr n .empty fnEnv (caller s) laterSeed

def measured (Γ : Env) (w : Option Ty) (e : Expr) : Option (Σ t, Summary t) := do
  let ⟨t, c⟩ ← produce (depth e) Γ w e
  return ⟨t, account c⟩

def declaration (s : Select K) (q : K) : Option (Σ t, Summary t) := do
  let c ← prepare s q
  measured c.env (some (.scalar c.dst)) c.body.value

def function (dst : String) (e : Expr) :=
  callable (library { choose with ret := ty dst, body := .mk [] e default })

def observed (a : Summary t) (s : Check.St) : Bool :=
  visits s == (a.check.order.map (·.lo)).toArray && s.resClash.isEmpty &&
  s.wantAt.size == a.conversions.length &&
  (a.conversions.all fun sp => s.wantAt.get? (0,sp.lo,sp.hi) == some .nat) &&
  (stamps a).all fun (sp, _, ty) =>
    let recorded := s.tyAt.get? (0,sp.lo,sp.hi)
    match ty with
    | .scalar .int => recorded == some .int
    | .scalar .nat => recorded == some .nat
    | .scalar .bool => recorded == some .bool
    | .seqInt => recorded == some (.seq .int)

-- Distinguish the exact error one step below the predicted minimum.
def boundary (a : Summary t) (checkExtra trExtra : Nat)
    (check : Nat → Except Check.Diag (Check.V × Check.St))
    (run : Check.St → Nat → Except String α) : Bool :=
  let d := a.check.depth + checkExtra
  let f := a.tr + trExtra
  early (check (d-1)) && match check d with
  | .error _ => false
  | .ok (_, s) =>
    observed a s && (run s f).isOk && (run s 1000).isOk &&
      match run s (f-1) with
      | .error msg => msg == exhausted
      | .ok _ => false

def reversedFn := function "Int" (reversed false)

-- Intrinsic suffix Nat, flattened stamp Int, no conversions at any site.
#guard match declaration reversedFn key, fnCheck 10 (reversed false) .int with
  | some ⟨t, a⟩, .ok (v,s) =>
    t == .scalar .int && v.ty == .int && s.wantAt.isEmpty &&
    stamps a == [(atPos 1, .scalar .int, .scalar .int), (atPos 4, .scalar .nat, .scalar .int)] &&
    (a.check.depth, a.tr) == (9, 7) && visits s == #[2,3,5,6,7,1] &&
    boundary a 1 2 (fun n => fnCheck n (reversed false) .int) (fun st => fnTr st (reversed false))
  | _, _ => false

#guard execute reversedFn key (args true true) == some (.scalar .int, .ok (.int (-1)))
#guard execute reversedFn key (args false true) == some (.scalar .int, .ok (.int 5))
#guard execute reversedFn key (args false false) == some (.scalar .int, .ok (.int 5))

-- Force the extra narrowing charge onto the deepest then path.
def deep := chain (refAt "n" 3) (refAt "x" 6) (refAt "n" 7)
#guard match declaration (function "Nat" deep) key, fnCheck 10 deep .nat with
  | some ⟨_, a⟩, .ok (_,s) =>
    (a.check.depth, a.tr) == (9,8) && s.wantAt.size == 1 &&
    s.wantAt.get? (0,6,7) == some .nat &&
    boundary a 1 2 (fun n => fnCheck n deep .nat) (fun st => fnTr st deep)
  | _, _ => false

#guard match declaration (values "Nat" (some closedRows)) target, constCheck 25 with
  | some ⟨_, a⟩, .ok (_,s) =>
    (a.check.depth, a.tr) == (25,20) && s.wantAt.size == 3 &&
    s.tyAt.get? (0,1,2) == some .nat && s.tyAt.get? (0,4,5) == some .nat &&
    [3,6,7].all (fun i => s.wantAt.get? (0,i,i+1) == some .nat) &&
    boundary a 0 2 constCheck constTr
  | _, _ => false

-- A later singleton is checked once before p.
def seedCheck (n : Nat) := (Check.exprAt n laterSeed none).run forFn
#guard match scope choose.params with
  | some Γ =>
    match measured Γ none laterSeed with
    | some ⟨_, a⟩ =>
      (a.check.depth, a.tr) == (12,9) && a.check.order.map (·.lo) == [8,6,2,3,5,7,1] &&
      boundary a 0 0 seedCheck seedTr
    | none => false
  | none => false

-- Distinct expression keys do not prevent a conflict between path keys.
-- Plain structural checking can succeed. This is a recording refusal
-- witness, never a basis to trust the last writer for both occurrences.
#guard match fnCheck 10 (reversed true) .int with
  | .ok (_,s) =>
    s.resClash.size == 1 && s.resClash.contains (none,0,99,100) &&
    s.tyAt.get? (0,3,4) == some .int && s.tyAt.get? (0,6,7) == some .nat &&
    (provide (function "Int" (reversed true)) key).isSome
  | .error _ => false

#print axioms seeded_perm
#print axioms Chain.order_perm
#print axioms stamp_layout
end F0029.Raw.Provider.Controls
