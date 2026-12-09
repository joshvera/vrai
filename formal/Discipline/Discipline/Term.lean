import SpockIR
import Composed.EffectSourceCommit

/-!
# Spock IR action bodies as terms of the linear source calculus

`Composed.Source` (`EffectSource.lean`, `EffectSourceCommit.lean`) states opacity and linearity
as a type system `WT` on a calculus `Tm` with handles as values, and the commit rule as
`SCommitted`. This file fixes the instance of that calculus that Spock models translate into,
and a first-order syntax `ITm` for the terms the translation builds, so that a checker can
decide `WT` and `SCommitted` of them (`Discipline.Check`).

The instance:

* data `D := SpockIR.Val`; failures `ε := SpockIR.Err`; the workload state `ρ := Unit` (an IR
  action yields its successor as a value and changes no state on the way);
* the signature `OpE`: `call n key args` is the interface operation `n = (interface, op)`,
  named as the interface declares it and not by the handler action that implements it, so two
  models that bind the interface to different handlers translate an action to the same term.
  `key` is `none` on a model whose carrier field holds one handler, and `some k` on a model
  whose carrier field is a map from keys to handlers (`Map<K, H>`, a per-key carrier): there
  the handle is the whole map and the operation runs on the instance at `k`;
* the handler `hd K`: an operation runs the program of the handler action that implements it
  (`SpockIR.actionProg`, the IR denotation; `K.impl n`) with the handle's state as `self`, and
  splits what it yields into the next handle state and the result (`opProg`); at a key, it does
  so on the map's entry at the key and puts the entry back (`opAt`), reading and updating the
  map with the IR's own index and update (`idxV`, `SpockIR.updatePath`).

A translated term carries the IR environment of each action frame as one datum, `encEnv env`.
That environment is the **placeholder environment**: every value that would hold the handler
(the state's carrier field, a local holding a handler, the handler half of an operation's
result) holds `P` instead. Handles live only in the calculus's environment, so the data of a
term never contains a handler state, whatever the handler (`Discipline.Translate`).
-/

namespace Discipline

open SpockIR
open Composed

/-! ## The signature, the placeholder, the handler -/

/-- An interface operation's name: the interface and the operation, as declared. -/
abbrev OpName := String × String

/-- The operations: `call n key args` performs the interface operation `n` on the live handle,
at the key `key` of a per-key carrier, with the arguments `args` after the receiver. Its result
is a value. -/
inductive OpE : Type → Type where
  | call (n : OpName) (key : Option Val) (args : List Val) : OpE Val
  /-- On a per-key carrier, in `init`: make the map `m`'s keys each hold the handle's instance
  (the IR's `{ k -> h for k: K }` on the constructor's handler `h`). -/
  | fill (m : Val) : OpE Val

/-- What a data position holds where the IR holds a handler. -/
def P : Val := .tuple []

/-- An IR environment as a datum. -/
def encEnv (env : SpockIR.Env) : Val := .seq env.toList

/-- A datum as an IR environment. -/
def decEnv : Val → SpockIR.Env
  | .seq xs => xs.toArray
  | _ => #[]

@[simp] theorem decEnv_encEnv (env : SpockIR.Env) : decEnv (encEnv env) = env := by
  simp [decEnv, encEnv]

/-- What the translation needs to know of a model besides its IR: the evaluator context, the
recursion fuel, which handler action implements each operation, and which operations give a
result besides the handler. -/
structure Den where
  c : Ctx
  fuel : Nat
  /-- `impl n`: the handler action that implements the operation `n` in this model. -/
  impl : OpName → Option ActionId
  /-- `res o`: the operation `o` yields `(handler, result)`; otherwise it yields the handler. -/
  res : ActionId → Bool

/-- A step program over no state: the instance's `Act`. -/
abbrev A := Act Unit Err Val

/-- A result of the evaluator as a step: the value, or a failure. -/
def liftM (m : M Val) : A :=
  match m with
  | .ok v => Act.pure v
  | .error e => Act.fail e

/-- Split what an operation yields into the next handler state and the result. -/
def splitOut (hasRes : Bool) (y : Val) : Act Val Err Val :=
  if hasRes then
    match y with
    | .tuple [t', r] => Act.bind (Act.set t') fun _ => Act.pure r
    | _ => Act.fail (.unsupported "an operation that yields no (handler, result) pair")
  else Act.bind (Act.set y) fun _ => Act.pure P

/-- The handler action `o`'s program, run on the handler state: from `t`, run `o(t, args)`
(the IR denotation; its own state is the value it yields), then keep the handler half of what it
yields as the next state and return the result half. -/
def opProg (K : Den) (o : ActionId) (args : List Val) : Act Val Err Val :=
  Act.bind Act.get fun t =>
  Act.bind (actionProg K.c K.fuel o (t :: args)) fun _ =>
  Act.bind Act.get fun y => splitOut (K.res o) y

/-- A map's (or a sequence's) entry at a key, as the IR's `.index` reads it. -/
def idxV (m k : Val) : M Val :=
  match m with
  | .map es => match Val.lookup k es with
    | some v => pure v
    | none => throw (.undefined "the key isn't in the map")
  | .seq xs => do let i ← seqPos xs k; pure (xs[i]?.getD default)
  | _ => throw (.unsupported "an index into a value that isn't a map or a sequence")

/-- The handler action `o`'s program on the entry at `k` of the handle's map: read the entry
(`idxV`), run `opProg` on it, put the entry it ends in back at `k` (`updatePath`, as the IR's
`m.update(k, h)`), and return the result. -/
def opAt (K : Den) (o : ActionId) (k : Val) (args : List Val) : Act Val Err Val :=
  Act.bind Act.get fun m =>
  match idxV m k with
  | .error e => Act.fail e
  | .ok t =>
    Act.bind (Act.set t) fun _ =>
    Act.bind (opProg K o args) fun r =>
    Act.bind Act.get fun t' =>
    match updatePath [.index k] m t' with
    | .error e => Act.fail e
    | .ok m' => Act.bind (Act.set m') fun _ => Act.pure r

/-- The map with the keys of `es`, each holding `t`. -/
def fillMap (es : List (Val × Val)) (t : Val) : Val := .map (es.map fun kv => (kv.1, t))

/-- The model's handler: each operation is the handler action that implements it, at a key on a
per-key carrier; `fill` puts the handle's instance at every key. -/
def hd (K : Den) : Handler OpE Val Err := fun _ c =>
  match c with
  | .call n key args => match K.impl n with
    | none => Act.fail (.unsupported "an operation no handler action implements")
    | some o => match key with
      | none => opProg K o args
      | some k => opAt K o k args
  | .fill m => Act.bind Act.get fun t => match m with
    | .map es => Act.bind (Act.set (fillMap es t)) fun _ => Act.pure P
    | _ => Act.fail (.unsupported "a per-key carrier filled from a value that isn't a map")

/-! ## What a step of a translated term computes -/

/-- How a value is stored in the placeholder environment. -/
inductive Wrap where
  /-- A datum: as it is. -/
  | data
  /-- A handler: `P`. -/
  | hnd
  /-- An operation's `(handler, result)`: `(P, result)`. -/
  | pair
  deriving DecidableEq, Repr

def Wrap.apply : Wrap → Val → Val
  | .data, v => v
  | .hnd, _ => P
  | .pair, v => .tuple [P, v]

/-- The first matching arm's index and environment, as a datum. -/
def armIdx (v : Val) (env : SpockIR.Env) : Nat → List Pattern → M Val
  | _, [] => throw (.undefined "no arm of the match matches")
  | i, p :: ps => match matchPat p v env with
    | some env' => pure (.tuple [.int i, encEnv env'])
    | none => armIdx v env (i + 1) ps

/-- The argument check and fresh frame of `actionD`. -/
def frameOf (c : Ctx) (a : ActionId) (vals : List Val) : M Val :=
  match c.prog.actions[a]? with
  | none => throw (.unsupported s!"no action {a}")
  | some act =>
    if vals.length != act.params || act.params > act.locals.length then
      throw (.unsupported s!"action {a} takes {act.params} arguments, given {vals.length}")
    else pure (encEnv (Env.ofArgs vals act.locals.length))

/-- What one `act` of a translated term computes from the data it reads. Each reads the frame
datum first where it reads one. -/
inductive ADesc where
  /-- `[env] ↦ env[l := e]`. -/
  | letE (l : LocalId) (e : Expr)
  /-- `[env] ↦ e`: the datum of a yield. -/
  | val (e : Expr)
  /-- `[env] ↦ [es]`, a sequence. -/
  | args (es : List Expr)
  /-- `[env, k :: _] ↦ [k, es]`: the key of an earlier operation's arguments, then `es` (an
  operation on the instance that operation returned). -/
  | argsK (es : List Expr)
  /-- `[[vals]] ↦` the callee `a`'s fresh frame. -/
  | frame (a : ActionId)
  /-- `[env, v] ↦ env[l := w v]`. -/
  | put (l : LocalId) (w : Wrap)
  /-- `[env] ↦` the Boolean `e`. -/
  | cond (e : Expr)
  /-- `[env] ↦` any `env[l := x]`, `x` in `d`: a guard where `d` may be empty. -/
  | oneOf (l : LocalId) (d : Domain)
  /-- `[] ↦` any of `0, …, n-1`: a guard iff `n = 0`. -/
  | choice (n : Nat)
  /-- `[env] ↦ (i, env')`: the first arm of `pats` that matches `e`. -/
  | arms (e : Expr) (pats : List Pattern)
  /-- `[(i, env')] ↦ env'`. -/
  | second
  deriving Repr

/-- The IR meaning of expressions that translated terms use: the top-level semantics. -/
abbrev Den.sem (K : Den) : Sem := SpockIR.sem K.c K.fuel

/-- The first datum read, or a placeholder. -/
def arg0 (ds : List Val) : Val := ds.headD default
def arg1 (ds : List Val) : Val := (ds.drop 1).headD default

/-- An operation's arguments, from the sequence the term computed. -/
def opArgs (ds : List Val) : List Val :=
  match arg0 ds with
  | .seq vs => vs
  | _ => []

def ADesc.run (K : Den) : ADesc → List Val → A
  | .letE l e, ds => liftM do
      let env := decEnv (arg0 ds)
      return encEnv (env.put l (← K.sem.eval env e))
  | .val e, ds => liftM (K.sem.eval (decEnv (arg0 ds)) e)
  | .args es, ds => liftM do return .seq (← K.sem.evals (decEnv (arg0 ds)) es)
  | .argsK es, ds => liftM do
      return .seq ((opArgs [arg1 ds]).headD default :: (← K.sem.evals (decEnv (arg0 ds)) es))
  | .frame a, ds => liftM (match arg0 ds with
      | .seq vals => frameOf K.c a vals
      | _ => throw (.unsupported "a frame from no argument list"))
  | .put l w, ds => Act.pure (encEnv ((decEnv (arg0 ds)).put l (w.apply (arg1 ds))))
  | .cond e, ds => liftM do
      return .bool (← (← K.sem.eval (decEnv (arg0 ds)) e).asBool)
  | .oneOf l d, ds =>
      let env := decEnv (arg0 ds)
      match K.sem.domain env d with
      | .ok xs => Act.pick (.list (xs.map fun x => encEnv (env.put l x)))
      | .error e => Act.fail e
  | .choice n, _ => Act.pick (.list ((List.range n).map fun (i : Nat) => Val.int (Int.ofNat i)))
  | .arms e pats, ds => liftM do
      let env := decEnv (arg0 ds)
      armIdx (← K.sem.eval env e) env 0 pats
  | .second, ds => match arg0 ds with
      | .tuple [_, env'] => Act.pure env'
      | _ => Act.fail (.unsupported "no arm environment")

/-- Which steps are never guards: every one but a choice over a domain or over nothing. -/
def ADesc.noGuardB : ADesc → Bool
  | .oneOf _ _ => false
  | .choice n => n != 0
  | _ => true

/-- A test a branch makes of one datum. -/
inductive PDesc where
  /-- `x = true`. -/
  | isTrue
  /-- `x` is `i`, or a pair whose first half is `i`. -/
  | idx (i : Nat)
  deriving DecidableEq, Repr

def PDesc.run : PDesc → Val → Bool
  | .isTrue, .bool b => b
  | .isTrue, _ => false
  | .idx i, .int j => j == i
  | .idx i, .tuple (.int j :: _) => j == i
  | .idx _, _ => false

/-! ## Translated terms -/

open Composed.Source (Var)

/-- The terms the translation builds: the fragment of `Source.Tm` it needs, with every step and
test described first-order, so that `WT` and `SCommitted` of them are decidable. -/
inductive ITm where
  | ret (x h : Var)
  | act (x : Var) (d : ADesc) (ys : List Var) (k : ITm)
  /-- `let (h', x) = h.n(args)`, `ys = [args]` a sequence; on a per-key carrier (`keyed`) the
  sequence is `key :: args`. -/
  | op (h' x : Var) (n : OpName) (keyed : Bool) (h : Var) (ys : List Var) (k : ITm)
  | ite (p : PDesc) (x : Var) (e₁ e₂ : ITm)
  | bnd (h' x : Var) (e₁ e₂ : ITm)
  /-- `let (h', x) = h.fill(m)`, `ys = [m]`: a per-key carrier filled with the instance `h`. -/
  | fill (h' x : Var) (h : Var) (ys : List Var) (k : ITm)
  deriving Repr

/-- The operation a term performs, from the data it read. -/
def opCmd (n : OpName) (keyed : Bool) (ds : List Val) : OpE Val :=
  if keyed then OpE.call n (some ((opArgs ds).headD default)) (opArgs ds).tail
  else OpE.call n none (opArgs ds)

/-- The term of the calculus. -/
def ITm.toTm (K : Den) : ITm → Source.Tm OpE Unit Err Val
  | .ret x h => .ret x h
  | .act x d ys k => .act x (d.run K) ys (k.toTm K)
  | .op h' x n b h ys k => .op h' x (opCmd n b) id h ys (k.toTm K)
  | .ite p x e₁ e₂ => .ite p.run x (e₁.toTm K) (e₂.toTm K)
  | .bnd h' x e₁ e₂ => .bnd h' x (e₁.toTm K) (e₂.toTm K)
  | .fill h' x h ys k => .op h' x (fun ds => OpE.fill (arg0 ds)) id h ys (k.toTm K)

/-- The size of a term, for reports. -/
def ITm.size : ITm → Nat
  | .ret _ _ => 1
  | .act _ _ _ k => k.size + 1
  | .op _ _ _ _ _ _ k => k.size + 1
  | .ite _ _ e₁ e₂ => e₁.size + e₂.size + 1
  | .bnd _ _ e₁ e₂ => e₁.size + e₂.size + 1
  | .fill _ _ _ _ k => k.size + 1

/-- The number of operations a term contains. -/
def ITm.ops : ITm → Nat
  | .ret _ _ => 0
  | .act _ _ _ k => k.ops
  | .op _ _ _ _ _ _ k => k.ops + 1
  | .ite _ _ e₁ e₂ => e₁.ops + e₂.ops
  | .bnd _ _ e₁ e₂ => e₁.ops + e₂.ops
  | .fill _ _ _ _ k => k.ops + 1

end Discipline
