import Pipeline.Surface.Tr.Preservation.ChoiceBridge

/-! # Experimental F0019 / #249, positional integer arguments of helper actions

After dispatch, inlineA sends ordinary parameters and arguments to bindParamsA.
The receiver is already in the callee context. The caller supplies the literal
type slots. Preserve errors of translating the body and of evaluating arguments.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.HelperArgs
open _root_.Surface TypedTLA

/-- One formal paired with the caller's literal at the same position. -/
structure Argument where
  formal : Ident
  typePos : Nat
  paramSpan : Span
  value : Int
  site : Span

def Argument.param (a : Argument) : _root_.Surface.Param :=
  .mk a.formal (Witness.ty "Int" a.typePos) a.paramSpan

def Argument.actual (a : Argument) : SArg := .mk none (ChoiceBridge.lit a.value a.site)

def bindings (key : String) (xs : List Argument) : List (String × Int) :=
  xs.map fun a => (key ++ "." ++ a.formal.text,a.value)

def scope (callee : Cx) : List Argument → Cx
  | [] => callee
  | a :: xs => scope (callee.bind a.formal.text) xs

def types (Γ : TyEnv) (callee : Cx) : List Argument → TyEnv
  | [] => Γ
  | a :: xs => types (Γ.extend (callee.name a.formal.text) .int) (callee.bind a.formal.text) xs

theorem scope_self (callee : Cx) (xs : List Argument) :
    (scope callee xs).self = callee.self := by
  induction xs generalizing callee with
  | nil => rfl
  | cons a xs ih => exact ih (callee.bind a.formal.text)

/-- One unit per parameter and one for the final empty list. This leaves
at least three units for trDest even at the last literal. -/
def call (k : Nat) (S : TypedTLA.Ty) (Γ : TyEnv) (caller callee : Cx)
    (xs : List Argument) (ss : List SStmt) (tail : SExpr) : E (Ta .empty Γ S) :=
  bindParamsA (k + xs.length + 4) .empty Γ caller callee _ (Alg.act .empty S)
    (xs.map Argument.param) (xs.map fun _ => .int) (xs.map fun _ => .int)
    (xs.map Argument.actual) (Out.top S) ss tail

def body (k : Nat) (S : TypedTLA.Ty) (Γ : TyEnv) (callee : Cx)
    (xs : List Argument) (ss : List SStmt) (tail : SExpr) :
    E (Ta .empty (types Γ callee xs) S) :=
  trBlockA (k+3) .empty (types Γ callee xs) (scope callee xs) _
    (Alg.act .empty S) (Out.top S) ss tail

def observe {Γ S} : E (Ta .empty Γ S) → E Action
  | .ok a => .ok a.a
  | .error err => .error err

def wrap : List (String × Int) → Action → Action
  | [], a => a
  | (x,i) :: xs, a => .letAct x (.intLit i) (wrap xs a)

def surround (xs : List (String × Int)) : E Action → E Action
  | .ok a => .ok (wrap xs a)
  | .error err => .error err

private theorem prepend {Γ : TyEnv} {S : TypedTLA.Ty} (x : String) (i : Int)
    (rest : E (Ta .empty (Γ.extend x .int) S)) :
    observe (Γ := Γ) (S := S) (do return Ta.letAct x (Tm.intLit i) (← rest)) =
      surround [(x,i)] (observe rest) := by
  cases rest <;> rfl

private theorem bind_one (k : Nat) (S : TypedTLA.Ty) (Γ : TyEnv) (caller callee : Cx)
    (a : Argument) (xs : List Argument) (ss : List SStmt) (tail : SExpr)
    (plain : NamedLt.Plain caller.st) (slot : ChoiceBridge.NumberAt caller a.site) :
    observe (call k S Γ caller callee (a :: xs) ss tail) =
      surround [(callee.name a.formal.text,a.value)]
        (observe (call k S (Γ.extend (callee.name a.formal.text) .int)
          caller (callee.bind a.formal.text) xs ss tail)) := by
  have hit : trDest (k + xs.length + 4) .empty Γ caller .int .int
      (ChoiceBridge.lit a.value a.site) = .ok (Tm.intLit a.value) :=
    Capture.field_value (k + xs.length + 2)
      (Witness.Action.literal (k + xs.length + 1) a.value plain slot)
  change observe (bindParamsA (k + xs.length + 4 + 1) .empty Γ caller callee _ (Alg.act .empty S)
    (a.param :: xs.map Argument.param) (.int :: xs.map fun _ => .int)
    (.int :: xs.map fun _ => .int) (a.actual :: xs.map Argument.actual) (Out.top S) ss tail) = _
  rw [bindParamsA.eq_def]
  change observe (Γ := Γ) (S := S) (do
    let v ← trDest (k + xs.length + 4) .empty Γ caller .int .int (ChoiceBridge.lit a.value a.site)
    return Ta.letAct (callee.name a.formal.text) v
      (← call k S (Γ.extend (callee.name a.formal.text) .int) caller
        (callee.bind a.formal.text) xs ss tail)) = _
  rw [hit]
  exact prepend (Γ := Γ) (S := S) (callee.name a.formal.text) a.value
    (call k S (Γ.extend (callee.name a.formal.text) .int) caller
      (callee.bind a.formal.text) xs ss tail)

private theorem surround_cons (key : String) (a : Argument) (xs : List Argument) (r : E Action) :
    surround [(key ++ "." ++ a.formal.text,a.value)] (surround (bindings key xs) r) =
      surround (bindings key (a :: xs)) r := by
  cases r <;> rfl

/-- The same helper body is translated once under the extended context.
No hypothesis about the result of translating that body is required. -/
theorem bind_literals (k : Nat) (S : TypedTLA.Ty) (Γ : TyEnv) (caller callee : Cx)
    (xs : List Argument) (ss : List SStmt) (tail : SExpr)
    (plain : NamedLt.Plain caller.st)
    (slots : ∀ a ∈ xs, ChoiceBridge.NumberAt caller a.site) :
    observe (call k S Γ caller callee xs ss tail) =
      surround (bindings callee.fn xs) (observe (body k S Γ callee xs ss tail)) := by
  induction xs generalizing Γ callee with
  | nil =>
    have empty (r : E Action) : r = surround [] r := by cases r <;> rfl
    change observe (bindParamsA (k+3+1) .empty Γ caller callee _ (Alg.act .empty S)
      [] [] [] [] (Out.top S) ss tail) = _
    rw [bindParamsA.eq_def]
    exact empty (observe (body k S Γ callee [] ss tail))
  | cons a xs ih =>
    rw [bind_one k S Γ caller callee a xs ss tail plain (slots a (.head _))]
    rw [ih _ _ (fun b h => slots b (.tail _ h))]
    exact surround_cons callee.fn a xs (observe (body k S Γ callee (a :: xs) ss tail))

/-- Bind in source order under checked arithmetic. An out-of-range argument
prevents even an argument-independent body from running. -/
def enter (ρ : ValEnv) : List (String × Int) → Option ValEnv
  | [] => some ρ
  | (x,i) :: xs => if inI64b i then enter (ρ.extend x (.int i)) xs else none

theorem evaluate (cfg : Cfg) (mode : cfg.ints = .checked64) (ρ : ValEnv)
    (xs : List (String × Int)) (a : Action) :
    evalActionM cfg ρ (wrap xs a) =
      match enter ρ xs with
      | none => ([],true)
      | some bound => evalActionM cfg bound a := by
  induction xs generalizing ρ with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨x,i⟩ := p
    rw [wrap,evalActionM,evalM,mode,IntMode.chk,enter]
    by_cases fit : inI64b i = true
    · rw [if_pos fit,if_pos fit]
      exact ih (ρ.extend x (.int i))
    · rw [if_neg fit,if_neg fit] <;> rfl

def execute (cfg : Cfg) (ρ : ValEnv) : E Action → E (List Val × Bool)
  | .ok a => .ok (evalActionM cfg ρ a)
  | .error err => .error err

/-- Translation failures stay distinct from runtime overflow. Successful
arguments preserve the entire ordered result and error bit of the helper. -/
theorem bind_evaluates (k : Nat) (S : TypedTLA.Ty) (Γ : TyEnv) (caller callee : Cx)
    (xs : List Argument) (ss : List SStmt) (tail : SExpr)
    (plain : NamedLt.Plain caller.st)
    (slots : ∀ a ∈ xs, ChoiceBridge.NumberAt caller a.site)
    (cfg : Cfg) (mode : cfg.ints = .checked64) (ρ : ValEnv) :
    execute cfg ρ (observe (call k S Γ caller callee xs ss tail)) =
      match observe (body k S Γ callee xs ss tail) with
      | .error err => .error err
      | .ok a => .ok (match enter ρ (bindings callee.fn xs) with
        | none => ([],true)
        | some bound => evalActionM cfg bound a) := by
  rw [bind_literals k S Γ caller callee xs ss tail plain slots]
  cases observe (body k S Γ callee xs ss tail) with
  | error err => rfl
  | ok a =>
    exact congrArg (fun r => (Except.ok r : E (List Val × Bool)))
      (evaluate cfg mode ρ (bindings callee.fn xs) a)

theorem missing_actual (k : Nat) (S : TypedTLA.Ty) (Γ : TyEnv) (caller callee : Cx)
    (a : Argument) (ss : List SStmt) (tail : SExpr) :
    bindParamsA (k+1) .empty Γ caller callee _ (Alg.act .empty S)
      [a.param] [.int] [.int] [] (Out.top S) ss tail =
      .error "translator: wrong number of arguments" := by
  rw [bindParamsA.eq_def] <;> rfl

private def sample : Action :=
  .any [.ret (.var "h.x"),.ret (.var "self"),.ret (.var "h.x"),.ret (.var "h.y"),
    .ret (.intLit 9223372036854775808)]

private def arg (name : String) (i : Int) (p : Nat) : Argument :=
  ⟨Witness.ident name p,p+2,⟨p,p+5⟩,i,⟨p+20,p+21⟩⟩

theorem argument_control :
    let run := fun xs => evalActionM elabCfg (Model.env (.int 9)) (wrap (bindings "h" xs) sample)
    run [arg "x" 2 0,arg "y" 5 6] = ([.int 2,.int 9,.int 2,.int 5],true) ∧
    run [arg "x" 5 0,arg "y" 2 6] = ([.int 5,.int 9,.int 5,.int 2],true) ∧
    run [arg "x" 2 0,arg "y" 5 6,arg "z" 9223372036854775808 12] = ([],true) := by
  exact ⟨rfl,rfl,rfl⟩

end Pipeline.Surface.Tr.Fragment.Preservation.HelperArgs
