import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import Pipeline.Surface.Tr.Preservation.RecordReordered
import Pipeline.Surface.Tr.Preservation.MixedExamples
import Pipeline.Surface.Tr.Preservation.Match
import Pipeline.Surface.Tr.Preservation.MultiLet
import Pipeline.Surface.Tr.Preservation.NestedExample
import Pipeline.Surface.Tr.Preservation.SequenceControl
import Pipeline.Surface.Tr.Preservation.ReplayControl
import Pipeline.Surface.Tr.Preservation.OrderedControl
import Pipeline.Surface.Tr.Preservation.GuardControl
import Pipeline.Surface.Tr.Preservation.OrderLocalControl
import Pipeline.Surface.Tr.Preservation.OrderFieldControl
import Pipeline.Surface.Tr.Preservation.ReceiverControl
import Pipeline.Surface.Tr.Preservation.ScalarReplay
import Pipeline.Surface.Tr.Preservation.ScalarTransport
import Pipeline.Surface.Tr.Preservation.ScalarVerdict
import Pipeline.Surface.Tr.Preservation.ScalarInvariance
import Pipeline.Surface.Tr.Preservation.MethodMove
import Pipeline.Surface.Tr.Preservation.ScalarFiniteReplay
import Pipeline.Surface.Tr.Preservation.NamedReflection
import Pipeline.Surface.Tr.Preservation.NamedForward
import Pipeline.Surface.Tr.Preservation.InvariantMove
import Pipeline.Surface.Tr.Preservation.NamedEquivalence
import Pipeline.Surface.Tr.Preservation.SelectorControl
import Pipeline.Surface.Tr.Preservation.SelectionReplay
import Pipeline.Surface.Tr.Preservation.SelectionLayout
import Pipeline.Surface.Tr.Preservation.SelectionPlacement
import Pipeline.Surface.Tr.Preservation.ReceiverSafety
import Pipeline.Surface.Tr.Preservation.Reuse
import Pipeline.Surface.Tr.Preservation.BudgetConsumers
import Pipeline.Surface.Tr.Preservation.ForestBudget
import Pipeline.Surface.Tr.Preservation.ForestSites
import Pipeline.Surface.Tr.Preservation.ChoiceBridge
import Pipeline.Surface.Tr.Preservation.ChoiceForest
import Pipeline.Surface.Tr.Preservation.ChoiceBounds
import Pipeline.Surface.Tr.Preservation.SelectedForest
import Pipeline.Surface.Tr.Preservation.StateEntry
import Pipeline.Surface.Tr.Preservation.HelperArgs
import Pipeline.Surface.Tr.Preservation.InlineResolution
import Pipeline.Surface.Tr.Preservation.MixedActuals
import Pipeline.Surface.Tr.Preservation.ParamReturn
import Pipeline.Surface.Tr.Preservation.PrefixSelection
import Pipeline.Surface.Tr.Preservation.ActionExtension
import Pipeline.Surface.Tr.Preservation.Successive
import Pipeline.Surface.Tr.Preservation.FiniteEdits
import Pipeline.Surface.Tr.Preservation.Regroup
import Pipeline.Surface.Tr.Preservation.GuardedRegroup
import Pipeline.Surface.Tr.Preservation.GuardedDepth
import Pipeline.Surface.Tr.Preservation.GuardedHistory
import Pipeline.Surface.Tr.Preservation.ReplayJoin
import Pipeline.Surface.Tr.Preservation.ReplaySegments
import Pipeline.Surface.Tr.Preservation.RecursiveControl
import Pipeline.Surface.Tr.Preservation.LexicalEvents
import Pipeline.Surface.Tr.Preservation.PureGuard
import Pipeline.Surface.Tr.Preservation.PureSafety
import Pipeline.Surface.Tr.Preservation.PureMove
import Pipeline.Surface.Tr.Preservation.PureActionMove
import Pipeline.Surface.Tr.Preservation.PureReturnMove
import Pipeline.Surface.Tr.Preservation.PureExtent
import Pipeline.Surface.Tr.Preservation.PureBody
import Pipeline.Surface.Tr.Preservation.PureDecl
import Pipeline.Surface.Tr.Preservation.PureSurround
import Pipeline.Surface.Tr.Preservation.PureThreshold
import Pipeline.Surface.Tr.Preservation.PureCrossing
import Pipeline.Surface.Tr.Preservation.ScalarLift
import Pipeline.Surface.Tr.Preservation.ScalarCapture
import Pipeline.Surface.Tr.Preservation.ScalarGraph
import Pipeline.Surface.Tr.Preservation.ScalarIRTrace
import Pipeline.Surface.Tr.Preservation.ScalarIRNamed
import Pipeline.Surface.Tr.Preservation.ScalarIREnd
import Pipeline.Surface.Tr.Preservation.ScalarIRFaults
import Pipeline.Surface.Tr.Preservation.ScalarIRPrefixes
import Pipeline.Surface.Tr.Preservation.ScalarIRFirst
import Pipeline.Surface.Tr.Preservation.ScalarIRScan
import Pipeline.Surface.Tr.Preservation.ScalarIRWitness
import Pipeline.Surface.Tr.Preservation.ScalarIRConverse
import Pipeline.Surface.Tr.Preservation.ScalarIRCover
import Pipeline.Surface.Tr.Preservation.ScalarIRDual
import Pipeline.Surface.Tr.Preservation.ScalarIRFrames

/-! Experimental #249. Check the actual accepted models separately from the proofs. -/

-- These helpers operate on syntax, layouts or checker state. Follow their
-- Pipeline dependencies so an alias for the demo graph is visible too.
-- The check covers the two literal inputs. Computed spellings can escape it.
open Lean in
private def fixedInput (env : Environment) (roots : List Name) : CoreM (Option Name) := do
  let mentions (e : Expr) := (e.find? fun e => match e with
    | .lit (.strVal s) => s == "demo" || s == "capture.spock"
    | _ => false).isSome
  let mut seen : NameSet := {}
  let mut work := roots
  while !work.isEmpty do
    let n :: rest := work | break
    work := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "Unknown helper {n}"
    if mentions c.type || (c.value? (allowOpaque := true)).any mentions then return some n
    for dep in c.getUsedConstantsAsSet do
      if let some i := env.getModuleIdxFor? dep then
        if Lean.Name.isPrefixOf `Pipeline env.header.moduleNames[i.toNat]! then work := dep :: work
  return none

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let helpers := [`Branch, `ChoiceArm, `ChoiceBounds, `ChoiceBridge, `ChoicePlan, `CopyInput,
    `Direct, `Frames, `GuardedPrefix, `GuardedRead, `GuardedSeries, `Guards, `LexicalGuard,
    `LocalScope, `Operands, `OrderedArms, `PureRecord, `Readings, `ReceiverOperand, `Recording,
    `RecursiveNumbers, `ScalarIR, `Scoped]
  let mut roots := []
  for leaf in helpers do
    let mod := `Pipeline.Surface.Tr.Preservation ++ leaf
    let some i := env.getModuleIdx? mod | throwError "Missing helper module {mod}"
    roots := env.header.moduleData[i.toNat]!.constNames.toList ++ roots
  if let some n ← fixedInput env roots then throwError "Fixed selection through {n}"
  if (← fixedInput env [``Pipeline.Surface.Tr.Fragment.Preservation.Cases.graph]).isNone then
    throwError "Missed fixed selection through the original graph"
  IO.println s!"Checked {helpers.length} helper modules for fixed selection"

namespace Pipeline.Surface.Tr.Fragment.Preservation.FuelProbe
open TypedTLA

-- A raw translation input, deliberately outside the Body grammar.
def ctx : Cx :=
  { st := { units := #[], model := default,
            tyAt := ({} : Std.HashMap (Nat × Nat × Nat) _root_.Surface.Check.Ty).insert (0,8,9) .int }
    unit := 0
    fn := "f" }

def ignored : List SStmt :=
  [.let_ (.mk .wild ⟨4,5⟩) none (.mk (.int 0) ⟨8,9⟩) ⟨0,10⟩]

def lastExpr : SExpr := .mk (.int 1) ⟨11,12⟩

def binder : Except String Step → Option String
  | .error _ => none
  | .ok t => match t.a with
    | .letAct x _ _ => some x
    | _ => none

def outOfFuel {α} : Except String α → Bool
  | .error msg => msg == "translator: out of fuel"
  | .ok _ => false

-- Executable checks only. None feed any theorem.
#guard outOfFuel (blockTr Γ ctx 4 ignored lastExpr)
#guard binder (blockTr Γ ctx 5 ignored lastExpr) == some "$l:0:f"
#guard binder (blockTr Γ ctx 6 ignored lastExpr) == some "$l:0:f"

-- Check the dependence on lexical capture, using the real target evaluator.
def readBack (x : String) (k : Nat) : Option Int := do
  let st := { ctx.st with resAt := ctx.st.resAt.insert (0,11,15) (.local_ x) }
  let cx := ({ ctx with st := st } : Cx).bind x
  let e : SExpr := .mk (.path ⟨[⟨x,⟨11,15⟩⟩],⟨11,15⟩⟩) ⟨11,15⟩
  let .ok t := blockTr (Γ.extend (ctx.name x) .int) cx k ignored e | none
  let ρ := ValEnv.extend (fun _ => none) (ctx.name x) (.int 7)
  let ([.int n],false) := evalActionM elabCfg ρ t.a | none
  return n

#guard readBack "__l4" 6 == some 7
#guard readBack "__l4" 7 == some 7
#guard readBack "__l5" 6 == some 7
#guard readBack "__l5" 7 == some 7

-- A pure match inside a named initializer. Check the shape independently of names.
def armCtx : Cx :=
  let entries := ({} : Std.HashMap (Nat × Nat × Nat) _root_.Surface.Check.Ty)
    |>.insert (0,8,30) .int |>.insert (0,14,18) (.option .int)
  { ctx with st := { ctx.st with tyAt := entries }, self := some "self" }

def arm : SExpr :=
  .mk (.match_ (.mk .selfValue ⟨14,18⟩)
    [.mk (.mk .wild ⟨21,22⟩) (.mk (.int 1) ⟨26,27⟩) ⟨21,27⟩]) ⟨8,30⟩

def armStmts : List SStmt :=
  [.let_ (.mk (.path ⟨[⟨"x",⟨4,5⟩⟩],⟨4,5⟩⟩) ⟨4,5⟩) none arm ⟨0,31⟩]

def armRun (k : Nat) :=
  blockTr (TyEnv.extend (fun _ => none) "self" (.sum .bool .int)) armCtx k armStmts (.mk (.int 0) ⟨32,33⟩)

def shape {Δ : TyEnv} : Except String (Ta .empty Δ .int) → Option Bool
  | .error _ => none
  | .ok t => match t.a with
    | .letAct _ (.letIn ..) _ => some false
    | .letAct _ (.matchSum ..) _ => some true
    | _ => none

#guard outOfFuel (armRun 6)
#guard shape (armRun 7) == some true
#guard shape (armRun 8) == some true
#guard shape (armRun 9) == some true
#guard shape (armRun 10) == some true

def namedLet (x : String) (init : SExpr) : SStmt :=
  .let_ (.mk (.path ⟨[⟨x,⟨4,5⟩⟩],⟨4,5⟩⟩) ⟨4,5⟩) none init ⟨0,41⟩

-- A one-field state S { o: Option<Int> }. Use the same action budget as stepIn.
def optionStep (k : Nat) (before : List SStmt) (arms : List _root_.Surface.Arm)
    (after : List SStmt) (localName := "") :=
  let st := { ctx.st with
    types := #[⟨"S", .struct [⟨"o", .option .int⟩]⟩]
    tyAt := ctx.st.tyAt.insert (0,8,40) .int |>.insert (0,14,20) (.option .int)
      |>.insert (0,14,18) (.def_ 0)
    resAt := ctx.st.resAt.insert (0,30,33) (.local_ localName) |>.insert (0,50,51) (.local_ "x") }
  let cx := { ctx with st, self := some "self" }
  let o : SExpr := .mk (.field (.mk .selfValue ⟨14,18⟩) ⟨"o",⟨19,20⟩⟩) ⟨14,20⟩
  let init : SExpr := .mk (.match_ o arms) ⟨8,40⟩
  let ty := Ty.sum .bool .int
  let Δ := TyEnv.extend (fun _ => none) "self" ty
  trBlockA k .empty Δ cx _ (Alg.act .empty ty) (Out.top ty)
    (before ++ [namedLet "x" init] ++ after) (.mk .selfValue ⟨60,64⟩)

def wildcard (body : SExpr) : _root_.Surface.Arm :=
  .mk (.mk .wild ⟨25,26⟩) body ⟨25,33⟩

def boundary (k : Nat) :=
  optionStep k ((List.range 496).map fun i => namedLet s!"a{i}" (.mk (.int 0) ⟨8,9⟩))
    [wildcard lastExpr] []

#guard (boundary 1000).isOk
#guard (boundary 1001).isOk

def pathAt (x : String) : _root_.Surface.Path := ⟨[⟨x,⟨30,33⟩⟩],⟨30,33⟩⟩

def someY : _root_.Surface.Pattern :=
  .mk (.positional (pathAt "Some") [.mk (.path (pathAt "y")) ⟨26,27⟩]) ⟨21,28⟩

def sumArm : SExpr := .mk (.binary .add lastExpr lastExpr) ⟨30,35⟩

-- 495 lets leave ten units for let x = match self.o { Some(y) => 1 + 1, _ => 1 }; self.
def boundBoundary (k : Nat) :=
  optionStep k ((List.range 495).map fun i => namedLet s!"a{i}" (.mk (.int 0) ⟨8,9⟩))
    [.mk someY sumArm ⟨21,35⟩, wildcard lastExpr] []

#guard (boundBoundary 1000).isOk

-- let __m = 7; let x = match self.o { _ => __m }; require x == 7; self
-- Also exercise the payload binder with Some(y) => __p.
def capture (name : String) (payload : Bool) : Bool := Id.run do
  let read : SExpr := .mk (.path (pathAt name)) ⟨30,33⟩
  let arms : List _root_.Surface.Arm :=
    if payload then [.mk someY read ⟨21,33⟩, wildcard lastExpr] else [wildcard read]
  let x : SExpr := .mk (.path ⟨[⟨"x",⟨50,51⟩⟩],⟨50,51⟩⟩) ⟨50,51⟩
  let seven : SExpr := .mk (.int 7) ⟨55,56⟩
  let req : SStmt := .require (.mk (.binary .eq x seven) ⟨50,56⟩) ⟨42,57⟩
  let .ok t := optionStep 1000 [namedLet name seven] arms [req] name | return false
  let input := Val.inr (.int 0)
  return evalActionM elabCfg (ValEnv.extend (fun _ => none) "self" input) t.a == ([input], false)

#guard capture "__m" false
#guard capture "__p" true

-- A nested payload must leave both variables in scope.

def nestedNames : Option (List String) := do
  let path (x : String) : _root_.Surface.Path := ⟨[⟨x,⟨0,1⟩⟩],⟨0,1⟩⟩
  let somePat (p : _root_.Surface.Pattern) : _root_.Surface.Pattern :=
    .mk (.positional (path "Some") [p]) ⟨0,1⟩
  let pat := somePat (somePat (.mk (.path (path "x")) ⟨0,1⟩))
  let ty := Ty.sum .bool (.sum .bool .int)
  let .ok r := matchPat (Φ := .empty) .testing 12 ctx pat (.option (.option .int)) ty
      (fun _ => varAt "self" ty) | none
  return r.lets.map (·.x)

#guard nestedNames == some ["$p:0:f", "$p:1:f", "f.x"]
end Pipeline.Surface.Tr.Fragment.Preservation.FuelProbe

-- Fix the two experimental contracts independently of the runtime checks.
-- In particular, keep both budget quantifiers and the retained evaluator.
namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive.NestedExample.Budget
open TypedTLA
open SpockIR (i64min)

variable {src : Source} {id : Nat} {st : _root_.Surface.Check.St}

example (p : Nat) (q : Int) (d k : Nat) (lo : 158 ≤ p) (hi : p ≤ 198)
    (hits : Mixed.Reads id (Capture.stepCx st) (marksAt (fun _ => 1) (.shift p q)))
    (disp : Dispatch st) :
    Body id "n" (Capture.stepCx st) Γ (d+4) (k+12) [] (shiftSite p 1 q) :=
  shiftedForm p q d k lo hi hits disp

example {x : Raw} {a b : List Val × Bool}
    (ha : Same "n" x a) (hb : Same "n" x b) : a = b :=
  uniqueTarget ha hb

example (hits : Mixed.Reads id (Capture.stepCx st) keys) (disp : Dispatch st)
    (d k : Nat) (hd : 7 ≤ d) (hk : 19 ≤ k) :
    Body id "n" (Capture.stepCx st) Γ d k [] (choice steps) :=
  construct hits disp d k hd hk

example (v : Valid request "demo" src) :
    ∃ last id t, Front.run request "demo" = .ok last ∧
      last.stateTy = some (.def_ id) ∧ Recorded id last keys ∧
      Witness.Action.Layout id (Capture.stepCx last) ∧ Layout src.layout id (Capture.stepCx last) "n" ∧
      accept request "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src last t ∧ t.model.S = .int ∧
      ∀ d k, 7 ≤ d → 19 ≤ k → Body id "n" (Capture.stepCx last) Γ d k [] (choice steps) :=
  budgetBody v

example (s : Schema) (last : _root_.Surface.Check.St) (t : TFull) (d k : Nat) :
    Agrees s last t d k ↔
      ∃ a : Step, blockTr Γ (Capture.stepCx last) k [] (choice steps) = .ok a ∧
        ∀ {ρ η}, RelatedEnv "n" (Capture.stepCx last) ρ η →
          Same "n" (execute s d ρ [] (choice steps)) (evalActionM elabCfg η a.a) ∧
          evalActionM elabCfg η a.a = evalActionM t.model.M.cfg η t.model.M.next := Iff.rfl

example (v : Valid request "demo" src) :
    ∃ last id t, Front.run request "demo" = .ok last ∧ Recorded id last keys ∧
      Layout src.layout id (Capture.stepCx last) "n" ∧ accept request "demo" = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src last t ∧
      (∀ e ∈ steps, Body id "n" (Capture.stepCx last) Γ 15 998 [] e) ∧
      ∀ d k, 7 ≤ d → 19 ≤ k →
        Preserves src.layout d k Γ (Capture.stepCx last) "n" [] (choice steps) ∧
        Agrees src.layout last t d k :=
  caller v

example (s : Schema) (last : _root_.Surface.Check.St) (t : TFull) (d k : Nat) :
    CheckAt s last t d k ↔
      mixedRun s d = mixedRows ∧ ∃ a : Step,
        blockTr Γ (Capture.stepCx last) k [] (choice steps) = .ok a ∧
        evalActionM elabCfg (targetEnv (i64min+1)) a.a = mixedVals ∧
        evalActionM t.model.M.cfg (targetEnv (i64min+1)) t.model.M.next = mixedVals := Iff.rfl

example {s last t d k} (a : Agrees s last t d k) (h : mixedRun s d = mixedRows) :
    CheckAt s last t d k :=
  tested a h

example :
    ∃ src last t, Valid request "demo" src ∧ Front.run request "demo" = .ok last ∧
      accept request "demo" = .ok t ∧ Retains src last t ∧
      CheckAt src.layout last t 7 19 ∧ CheckAt src.layout last t 7 1000 ∧
      CheckAt src.layout last t 16 19 ∧ CheckAt src.layout last t 16 1000 :=
  mixedControl

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive.NestedExample.Budget

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive.FlatBudget
open TypedTLA
open SpockIR (i64min)

variable {src : Source} {id : Nat} {st : _root_.Surface.Check.St}

example (hits : Mixed.Reads id (Capture.stepCx st) keys) (disp : Dispatch st)
    (d k : Nat) (hd : 5 ≤ d) (hk : 14 ≤ k) :
    Body id "n" (Capture.stepCx st) Γ d k [] (choice steps) :=
  construct hits disp d k hd hk

example (v : Valid request "demo" src) : Trace [] (choice steps) keys :=
  rebuilt v

example {x y : Raw} {a : List Val × Bool}
    (hx : Same "n" x a) (hy : Same "n" y a) : x = y :=
  uniqueSource hx hy

example (s : Schema) (last : _root_.Surface.Check.St) (t : TFull) :
    Stable s last t ↔
      ∀ k, 14 ≤ k → ∃ a : Step, blockTr Γ (Capture.stepCx last) k [] (choice steps) = .ok a ∧
        ∀ {ρ η}, RelatedEnv "n" (Capture.stepCx last) ρ η →
          evalActionM elabCfg η a.a = evalActionM t.model.M.cfg η t.model.M.next ∧
          ∀ d, 5 ≤ d →
            execute s d ρ [] (choice steps) = execute s 16 ρ [] (choice steps) ∧
            Same "n" (execute s d ρ [] (choice steps)) (evalActionM elabCfg η a.a) := Iff.rfl

example (v : Valid request "demo" src) :
    ∃ last id t as, Front.run request "demo" = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Recorded id last keys ∧ Layout src.layout id (Capture.stepCx last) "n" ∧
      accept request "demo" = .ok t ∧ t.model.M.Typed t.model.S ∧ Retains src last t ∧
      t.model.M.next = .any as ∧ Reuse.Arms src.layout t.model.M.cfg steps as ∧
      (∀ d k, 5 ≤ d → 14 ≤ k → Body id "n" (Capture.stepCx last) Γ d k [] (choice steps)) ∧
      Stable src.layout last t :=
  caller v

example {x : Raw} {y : List Val × Bool} {ns : List Int} {err : Bool}
    (agree : Same "n" x y) (seen : x = (ns.map (row "n"),err)) :
    y = (ns.map Val.int,err) :=
  readRows agree seen

example (s : Schema) (last : _root_.Surface.Check.St) (t : TFull)
    (n : Int) (ns : List Int) (err : Bool) :
    Sees s last t n ns err ↔
      (∀ d, 5 ≤ d → execute s d (receiver "n" n) [] (choice steps) = (ns.map (row "n"),err)) ∧
      evalActionM t.model.M.cfg (targetEnv n) t.model.M.next = (ns.map Val.int,err) ∧
      ∀ k, 14 ≤ k → ∃ a : Step,
        blockTr Γ (Capture.stepCx last) k [] (choice steps) = .ok a ∧
        evalActionM elabCfg (targetEnv n) a.a = (ns.map Val.int,err) := Iff.rfl

example {s last t n ns err} (h : Stable s last t)
    (seen : execute s 16 (receiver "n" n) [] (choice steps) = (List.map (row "n") ns,err)) :
    Sees s last t n ns err :=
  observe h seen

example :
    ∃ src last t as, Valid request "demo" src ∧ Front.run request "demo" = .ok last ∧
      accept request "demo" = .ok t ∧ Retains src last t ∧ t.model.M.next = .any as ∧
      Sees src.layout last t lowN [7,2,7,i64min] true ∧
      Sees src.layout last t 0 [7,-2,2,7,-1] false ∧
      evalActionsM t.model.M.cfg (targetEnv lowN) ((as.drop 1).take 1) = ([],true) ∧
      evalActionM t.model.M.cfg (targetEnv lowN) (mutant as) =
        ([.int 7,.int 2,.int 7,.int i64min],false) ∧
      ∀ d, 5 ≤ d → ¬ Same "n" (execute src.layout d (receiver "n" lowN) [] (choice steps))
        (evalActionM t.model.M.cfg (targetEnv lowN) (mutant as)) :=
  control

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive.FlatBudget

-- Keep the root theorem independent of supplied checker records and the
-- one-short controls specific to the indexed Body construction.
namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive.ChoiceOutcomes
open TypedTLA
open SpockIR (i64max)

example (req : InputFile) : Forms req := forestLift

example {req : InputFile} {es f D K} {src : Source}
    (forest : Forest es f D K) (v : Valid (graphAt req [] (choice es)) req.key src)
    (depth : D ≤ 16) (fuel : K ≤ 1000) :
    ∃ ps last id t, CheckedBranches (fun _ => 1) es ps f ∧
      Front.run (graphAt req [] (choice es)) req.key = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Recorded id last ps ∧ Dispatch last ∧ Layout src.layout id (Capture.stepCx last) "n" ∧
      accept (graphAt req [] (choice es)) req.key = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src last t ∧ t.model.S = .int ∧
      (∀ d k, D ≤ d → K ≤ k →
        Body id "n" (Capture.stepCx last) Γ d k [] (choice es) ∧
        Preserves src.layout d k Γ (Capture.stepCx last) "n" [] (choice es)) ∧
      ∀ k, K ≤ k → ∃ a : Step, blockTr Γ (Capture.stepCx last) k [] (choice es) = .ok a ∧
        ∀ n : Int, evalActionM elabCfg (targetEnv n) a.a = t.model.M.evA (targetEnv n) t.model.M.next ∧
          ∀ d, D ≤ d →
            execute src.layout d (receiver "n" n) [] (choice es) = successors src (row "n" n) ∧
            Same "n" (execute src.layout d (receiver "n" n) [] (choice es))
              (evalActionM elabCfg (targetEnv n) a.a) :=
  forestJoint forest v depth fuel

example {req : InputFile} {es f D K} {src : Source}
    (forest : Forest es f D K) (v : Valid (graphAt req [] (choice es)) req.key src) :
    ∃ ps last id t, CheckedBranches (fun _ => 1) es ps f ∧
      Front.run (graphAt req [] (choice es)) req.key = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Recorded id last ps ∧ Dispatch last ∧ Layout src.layout id (Capture.stepCx last) "n" ∧
      accept (graphAt req [] (choice es)) req.key = .ok t ∧ t.model.M.Typed t.model.S ∧
      Retains src last t ∧ t.model.S = .int ∧
      (∀ d k, Body id "n" (Capture.stepCx last) Γ d k [] (choice es) ↔ D ≤ d ∧ K ≤ k) ∧
      (∀ d k, D ≤ d → K ≤ k →
        Preserves src.layout d k Γ (Capture.stepCx last) "n" [] (choice es)) ∧
      ∀ k, K ≤ k → ∃ a : Step, blockTr Γ (Capture.stepCx last) k [] (choice es) = .ok a ∧
        ∀ n : Int, evalActionM elabCfg (targetEnv n) a.a = t.model.M.evA (targetEnv n) t.model.M.next ∧
          ∀ d, D ≤ d →
            execute src.layout d (receiver "n" n) [] (choice es) = successors src (row "n" n) ∧
            Same "n" (execute src.layout d (receiver "n" n) [] (choice es))
              (evalActionM elabCfg (targetEnv n) a.a) :=
  forestAll forest v

example :
    ∃ src st id, Valid (graph [] (choice liftSteps)) "demo" src ∧
      Front.run (graph [] (choice liftSteps)) "demo" = .ok st ∧
      st.stateTy = some (.def_ id) ∧
      Body id "n" (Capture.stepCx st) Γ 7 19 [] (choice liftSteps) ∧
      ¬ Body id "n" (Capture.stepCx st) Γ 6 19 [] (choice liftSteps) ∧
      ¬ Body id "n" (Capture.stepCx st) Γ 7 18 [] (choice liftSteps) ∧
      i64 (i64max-1+2) = false ∧
      successors src (row "n" (-1)) = ([1,7,7].map (row "n"),false) ∧
      successors src (row "n" (i64max-1)) = ([7,7].map (row "n"),false) ∧
      successors src (row "n" i64max) = ([7,7].map (row "n"),true) :=
  forestControl .demo

example :
    ∃ src last t, Valid (graph [] (choice liftSteps)) "demo" src ∧
      Front.run (graph [] (choice liftSteps)) "demo" = .ok last ∧
      accept (graph [] (choice liftSteps)) "demo" = .ok t ∧ Retains src last t ∧
      ∀ k, 19 ≤ k → ∃ a : Step,
        blockTr Γ (Capture.stepCx last) k [] (choice liftSteps) = .ok a ∧
        evalActionM elabCfg (targetEnv (-1)) a.a = ([.int 1,.int 7,.int 7],false) ∧
        evalActionM elabCfg (targetEnv (i64max-1)) a.a = ([.int 7,.int 7],false) ∧
        evalActionM elabCfg (targetEnv i64max) a.a = ([.int 7,.int 7],true) ∧
        ∀ n : Int, evalActionM elabCfg (targetEnv n) a.a = t.model.M.evA (targetEnv n) t.model.M.next :=
  forestJointControl .demo

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive.ChoiceOutcomes

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface TypedTLA
open ReceiverSafety.Flat.Recursive.ChoiceOutcomes
open SpockIR (i64max)

example {req : InputFile} {ss e ps xs src} (h : Trace ss e ps xs) (v : Valid (graphAt req ss e) req.key src) :
    ∃ t, BudgetAgreement req ss e ps xs src t :=
  h.allBudgets v

-- Saturate opposite axes with spare capacity. Combining the two tight
-- coordinates must recover (7,19), and neither one-short pair works.
example : ∃ st id, ∀ d k,
    Body id "n" (Capture.stepCx st) Γ d k [] (choice liftSteps) ↔ 7 ≤ d ∧ 19 ≤ k := by
  obtain ⟨_,st,id,_,_,_,exactPair,shortD,shortK,_⟩ := forestControl .demo
  have left := exactPair.recombine 0 8 exactPair
  have right := exactPair.recombine 5 0 exactPair
  have joined : Body id "n" (Capture.stepCx st) Γ 7 19 [] (choice liftSteps) :=
    left.recombine 0 0 right
  obtain ⟨D,K,bounds⟩ := joined.budgets
  obtain ⟨hd,hk⟩ := (bounds 7 19).mp joined
  have dmin : ¬ D ≤ 6 := fun h => shortD ((bounds 6 19).mpr ⟨h,hk⟩)
  have kmin : ¬ K ≤ 18 := fun h => shortK ((bounds 7 18).mpr ⟨hd,h⟩)
  have de : D = 7 := by omega
  have ke : K = 19 := by omega
  subst D
  subst K
  exact ⟨st,id,bounds⟩

-- This trace has a shadowed local and is outside the receiver-only forest.
example : ∃ src t, Valid (graph [] letChoice) "demo" src ∧
    BudgetAgreement .demo [] letChoice choiceWrites letNames src t ∧
    t.model.M.evA (targetEnv 7) t.model.M.next = ([.int 2,.int 1,.int 2,.int 1],false) ∧
    t.model.M.evA (targetEnv i64max) t.model.M.next = ([.int 1,.int 2,.int 1],true) := by
  obtain ⟨src,u,v,c,normal,overflow,_⟩ := let_choice_control
  obtain ⟨t,agree⟩ := let_choice_trace.allBudgets v
  obtain ⟨_,_,_,_,_,_,_,left,_⟩ := c
  obtain ⟨_,_,_,_,_,_,_,right,_⟩ := agree.1
  have eq : u = t := Except.ok.inj (left.symm.trans right)
  subst u
  exact ⟨src,t,v,agree,normal,overflow⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive
open _root_.Surface TypedTLA
open SpockIR (i64max)

example {req : InputFile} {es : List SExpr} {src : Source} (shape : SiteChoices es)
    (v : Valid (graphAt req [] (choice es)) req.key src) :
    ∃ w ps f t, CheckedBranches w es ps f ∧ BudgetAgreement req [] (choice es) ps [] src t ∧
      ∃ as, t.model.M.next = .any as ∧ ∀ n,
        sourceEvents src.layout n 15 es = (f n).map Order.raw ∧
        targetEvents t.model.M.cfg n 15 as = (f n).map Order.typed :=
  shape.allBudgets v

-- The first return ends at the guard's start. The nested return has
-- a wider literal, and the two trailing siblings preserve duplicates.
private def siteSteps (extra : Nat) :=
  [shiftSite 115 extra 1, guardedAt 134 200 (.add 1 1) [shiftSite 177 2 2],
    result 201 7, result 211 7]

private theorem siteShape (extra : Nat) : SiteChoices (siteSteps extra) :=
  .shift 115 extra 1 (.guard 134 200 (.add 1 1) (.shift 177 2 2 .nil) (.lit 201 7 (.lit 211 7 .nil)))

example : ¬ ∃ x : Nat, shiftSite 115 x 1 = shiftSite 115 0 1 ∧
    shiftSite 177 x 2 = shiftSite 177 2 2 := by
  rintro ⟨x,h,j⟩
  have left := congrArg (fun e : SExpr => e.sp.hi) h
  have right := congrArg (fun e : SExpr => e.sp.hi) j
  change 115+19+x = 115+19+0 at left
  change 177+19+x = 177+19+2 at right
  omega

example : SiteChoices (siteSteps 1) ∧
    (bounded (graph [] (choice (siteSteps 1))) "demo").isNone = true :=
  ⟨siteShape 1,by decide +kernel⟩

example : ∃ src w ps f t, Valid (graph [] (choice (siteSteps 0))) "demo" src ∧
    CheckedBranches w (siteSteps 0) ps f ∧ BudgetAgreement .demo [] (choice (siteSteps 0)) ps [] src t ∧
    t.model.M.evA (targetEnv (-1)) t.model.M.next = ([.int 0,.int 1,.int 7,.int 7],false) ∧
    t.model.M.evA (targetEnv (i64max-1)) t.model.M.next = ([.int i64max,.int 7,.int 7],false) ∧
    t.model.M.evA (targetEnv i64max) t.model.M.next = ([.int 7,.int 7],true) := by
  have parts : (bounded (graph [] (choice (siteSteps 0))) "demo").map (fun s =>
      [successors s (row "n" (-1)), successors s (row "n" (i64max-1)), successors s (row "n" i64max)]) =
      some [([0,1,7,7].map (row "n"),false),([i64max,7,7].map (row "n"),false),
        ([7,7].map (row "n"),true)] := by decide +kernel
  obtain ⟨src,bound,hits⟩ := Option.map_eq_some_iff.mp parts
  simp only [List.cons.injEq] at hits
  obtain ⟨active,masked,failed,_⟩ := hits
  have v := bounded_iff.mp bound
  obtain ⟨w,ps,f,t,h,a,_⟩ := (siteShape 0).allBudgets v
  exact ⟨src,w,ps,f,t,v,h,a,a.1.outcome active,a.1.outcome masked,a.1.outcome failed⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive

namespace Pipeline.Surface.Tr.Fragment.Preservation.ChoiceBridge
open _root_.Surface TypedTLA
open Cases.ReceiverSafety.Flat.Recursive.GuardedChoiceEvents

-- The action witness precedes all evaluator inputs and observation budgets.
example {id : Nat} {s : Binding} {st : Check.St} {xs tree sp outer}
    (recv : s.decl.selfParam.isSome = true)
    (shape : s.decl.body = .mk [] (.mk (.any [] (.arms xs)) sp) outer)
    (layout : Layout (context s st) id) (form : Arms (context s st) id xs tree)
    (room : 12 + 5 * tree.height ≤ 997) (fit : tree.Fits) :
    ∃ a : Step, stepActOf st .int s.resolved env true = .ok a ∧ a.a = .any tree.arms ∧
      ∀ (c : Cfg), c.ints = .checked64 → ∀ (n : Int) (below : Nat → List Action → List Event)
        (k d : Nat), tree.height ≤ k → 2 * tree.height ≤ d →
        let ρ := Model.env (.int n)
        let xs := tree.labels n
        let events := layers c ρ below (k+1) d tree.arms
        let result := evalActionM c ρ a.a
        events = xs.map mark ∧ collect events = result ∧
        result = ((xs.filter inI64b).map Val.int, xs.any fun i => !inI64b i) :=
  translate_preserves recv shape layout form room fit

-- The second consumer has a nonempty statement list and needs no body result.
example (x : String) (S : TypedTLA.Ty) (Γ : TyEnv) {st : Check.St} (plain : st.effects = []) :
    stepActOf st S (Capture.actionBehavior x).next Γ true =
      trBlockA 1000 .empty Γ (Capture.stepCx st) _ (Alg.act .empty S) (Out.top S)
        [Capture.binding x] (Capture.choice x) :=
  capture_step_block x S Γ plain

end Pipeline.Surface.Tr.Fragment.Preservation.ChoiceBridge

open Pipeline.Surface.Tr Pipeline.Surface.Tr.Fragment.Preservation
open Pipeline.Surface.Tr.Fragment.Preservation.Cases Surface

#eval show Lean.CoreM Unit from do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Number.translate, ``Number.term, ``Guard.translate, ``checked_result,
      ``IntegerResult.casesOf, ``Number.evaluate, ``Guard.evaluate, ``Same.append,
      ``alternatives, ``Body.preserves, ``selected_block, ``selected_step, ``retained_next,
      ``observed_iff, ``strict_boundary, ``mixed_error, ``first_arm, ``mixed_body,
      ``next_decl, ``mixed_step, ``strict_body, ``strict_step, ``match_steps,
      ``Recording.Slots.split, ``Recording.strict_block, ``Recording.mixed_block,
      ``strict_trace, ``mixed_trace, ``Trace.advance, ``Trace.front, ``Trace.accepted,
      ``strict_accepted, ``mixed_accepted, ``Corresponds.outcome, ``strict_control, ``mixed_control,
      ``Recording.require_result, ``Recording.field_add_flat, ``Recording.chain_test, ``chain_trace,
      ``chain_accepted, ``chain_recordings, ``chain_source, ``chain_outcomes, ``chain_control,
      ``chain_comparison, ``chain_receiver, ``mixed_dropped_error,
      ``RelatedEnv.start, ``RelatedEnv.extend, ``strictLet,
      ``Recording.Slots.pushScope, ``Recording.save_scope, ``Recording.ok_bind,
      ``Recording.result_step, ``Recording.sum_run, ``Recording.sum_shape, ``sum_form,
      ``Recording.bind_int, ``Recording.let_block, ``let_form, ``let_trace, ``let_recordings,
      ``let_accepted, ``outer_value, ``let_source, ``let_outcomes, ``let_control,
      ``Recording.choice_block, ``let_choice_trace, ``let_choice_accepted, ``let_choice_control,
      ``Recording.bind_value, ``Recording.write_scope, ``Recording.Slots.afterNames,
      ``Recording.bind_local, ``Recording.rebind_block, ``return_value, ``selected_execute,
      ``Recording.sibling_block, ``sibling_form, ``Recording.increment_tree, ``Recording.increment_block,
      ``increment_form, ``rebind_trace, ``rebind_choice_trace, ``rebind_recordings,
      ``rebind_choice_recordings, ``increment_value, ``rebind_execute, ``rebind_source,
      ``rebind_outcomes, ``sibling_execute, ``rebind_choice_source, ``rebind_choice_outcomes,
      ``rebind_requires_old, ``rebind_control, ``rebind_choice_control,
      ``Recording.Visits.done, ``Recording.Visits.cons, ``Recording.Visits.block,
      ``Visible.push, ``Visible.read, ``Suffix.done, ``Suffix.cons, ``Suffix.pair,
      ``Suffix.start, ``Suffix.trace, ``Suffix.choice, ``Suffix.increment,
      ``local_suffix, ``local_trace, ``local_choice_trace, ``Trace.local_readings,
      ``local_recordings, ``local_choice_recordings, ``local_pair_value, ``local_execute,
      ``local_source, ``local_outcomes, ``local_choice_source, ``local_choice_outcomes,
      ``local_control, ``local_choice_control,
      ``visit_names, ``flat_names, ``integer_path, ``arithmetic_children, ``operand_number,
      ``Suffix.operand, ``step_input, ``first_branch_input, ``return_int, ``initializer_input,
      ``operand_width, ``nested_suffix, ``nested_ranges, ``nested_trace, ``nested_choice_trace,
      ``Trace.resolved, ``nested_accepted, ``nested_choice_accepted, ``nested_location,
      ``nested_tree, ``nested_recordings, ``nested_value, ``nested_execute, ``nested_source,
      ``nested_outcomes, ``nested_choice_source, ``nested_choice_outcomes, ``nested_control,
      ``nested_choice_control,
      ``Recording.Visits.finish, ``Suffix.finish, ``child_depth, ``sized_member, ``step_size,
      ``choice_size, ``sum_input, ``operand_depth, ``loop_input, ``Aligned.start, ``Aligned.push,
      ``series_int, ``Series.suffix, ``Series.block, ``series_accepted, ``series_choice_accepted,
      ``Series.take, ``updates_series, ``prefix_outcome, ``prefix_control, ``series_control,
      ``Recording.Slots.withFrame, ``Recording.return_local, ``Recording.Framed.finish,
      ``Recording.Framed.cons, ``Recording.Framed.block, ``Series.framed, ``lexical_input,
      ``Recording.Framed.choice, ``Recording.Framed.outer, ``Suffix.lexical,
      ``lexical_trace, ``lexical_accepted, ``lexical_control,
      ``step_depth, ``branch_input, ``Recording.branch_run, ``branch_form,
      ``series_loop, ``Recording.outer_run, ``Levels.base, ``Levels.shift_tree,
      ``Levels.Layer.push, ``Levels.arms_fit, ``Levels.push_fit, ``Levels.descend,
      ``Levels.trace, ``Levels.accepted, ``Levels.bottom_series, ``Levels.control,
      ``ChoiceList.inputs, ``ChoiceList.Input.block, ``ChoiceList.Input.initializer,
      ``ChoiceList.Checked.block, ``ChoiceList.bind_checked, ``ChoiceList.Arm.checked,
      ``ChoiceList.CheckedList.cons, ``ChoiceList.Arms.checked, ``ChoiceList.CheckedList.choice,
      ``ChoiceList.CheckedList.trace, ``ChoiceList.accepted, ``Series.earlier,
      ``ChoiceList.sample_arms, ``ChoiceList.control,
      ``Levels.descendAt, ``ChoiceList.Arm.series, ``ChoiceList.nested_checked,
      ``ChoiceList.Arm.width, ``ChoiceList.Arms.before, ``ChoiceList.placement,
      ``ChoiceList.compact_series, ``ChoiceList.second_control, ``ChoiceList.third_control,
      ``ChoiceList.Input.condition, ``ChoiceList.condition_lt, ``ChoiceList.require_read,
      ``ChoiceList.guarded_checked, ``ChoiceList.guarded_control,
      ``ChoiceList.checked_lt, ``ChoiceList.require_step, ``ChoiceList.require_suffix,
      ``ChoiceList.Input.after_require, ``ChoiceList.guarded_layer,
      ``ChoiceList.suffix_arms, ``ChoiceList.suffix_control,
      ``ChoiceList.Guarded.room, ``Recording.Slots.advance, ``ChoiceList.aligned_lt,
      ``ChoiceList.require_visible, ``ChoiceList.require_framed, ``ChoiceList.Input.guard_loop,
      ``ChoiceList.Guarded.derive, ``ChoiceList.Guarded.layer, ``ChoiceList.pre_arms, ``ChoiceList.pre_control,
      ``ChoiceList.Statements.of_series, ``ChoiceList.Guarded.test, ``ChoiceList.Guarded.bind,
      ``ChoiceList.Statements.derive, ``ChoiceList.interleaved_arms, ``ChoiceList.interleaved_control,
      ``statement_loop, ``ChoiceList.aligned_lt_at, ``ChoiceList.Statements.deriveAt,
      ``Levels.descendStatements, ``ChoiceList.nestedStatements, ``ChoiceList.guarded_nested_checked,
      ``ChoiceList.interleaved_shape, ``ChoiceList.nested_guards_arms, ``ChoiceList.nested_guards_control,
      ``ChoiceList.Statements.room, ``ChoiceList.Leaf.width, ``ChoiceList.Direct.width, ``Levels.descendWithin,
      ``ChoiceList.CheckedListAt.nil, ``ChoiceList.CheckedListAt.cons, ``ChoiceList.CheckedListAt.runChoice,
      ``ChoiceList.CheckedListAt.choice, ``ChoiceList.CheckedAt.block, ``ChoiceList.localResult_fit,
      ``ChoiceList.InputAt.children, ``ChoiceList.InputAt.block, ``ChoiceList.Leaf.checked,
      ``ChoiceList.Direct.checked, ``ChoiceList.Checked.ofAt,
      ``ChoiceList.direct_strict_arms, ``ChoiceList.direct_strict_control,
      ``ChoiceList.direct_guarded_arms, ``ChoiceList.direct_guarded_control,
      ``ChoiceList.InputAt.initializer, ``ChoiceList.InputAt.condition, ``ChoiceList.checked_lt_at,
      ``ChoiceList.guarded_checked_at, ``ChoiceList.bind_checked_at,
      ``ChoiceList.compute_arms, ``ChoiceList.compute_control, ``ChoiceList.gate_arms, ``ChoiceList.gate_control,
      ``Recording.FramedAt.finish, ``Recording.FramedAt.cons, ``Recording.FramedAt.block, ``statement_loop_at,
      ``ChoiceList.StatementsAt.room, ``ChoiceList.Statements.atReturn, ``ChoiceList.require_framed_at,
      ``ChoiceList.StatementsAt.derive, ``ChoiceList.sequence_checked_at,
      ``ChoiceList.two_sites_arms, ``ChoiceList.two_sites_control,
      ``ChoiceList.late_sites_arms, ``ChoiceList.late_sites_control,
      ``Recording.FramedTail.cons, ``Recording.FramedTail.block, ``statement_loop_tail,
      ``ChoiceList.Prefix.room, ``ChoiceList.StatementsAt.toPrefix, ``ChoiceList.require_tail, ``ChoiceList.Prefix.derive,
      ``ChoiceList.ScopedList.nil, ``ChoiceList.ScopedList.cons, ``ChoiceList.ScopedList.runChoice, ``ChoiceList.ScopedList.choice,
      ``ChoiceList.InputIn.children, ``ChoiceList.InputIn.block, ``ChoiceList.ScopedList.finish, ``ChoiceList.ScopedArm.after,
      ``ChoiceList.ScopedArm.read, ``ChoiceList.ScopedArm.sequence, ``ChoiceList.ScopedArm.levels,
      ``ChoiceList.Leaf.scoped, ``ChoiceList.Direct.scoped,
      ``ChoiceList.captured_arms, ``ChoiceList.captured_control, ``ChoiceList.guarded_tail_arms, ``ChoiceList.guarded_tail_control,
      ``ChoiceList.Input.nestedDepth, ``ChoiceList.Direct.nestedRoom, ``ChoiceList.Arm.nestedBounds,
      ``ChoiceList.overlap_arms, ``ChoiceList.overlap_control,
      ``ChoiceList.outer_capture_arms, ``ChoiceList.outer_capture_control,
      ``ChoiceList.atInput, ``ChoiceList.shiftThen,
      ``ChoiceList.alias_return_arms, ``ChoiceList.alias_return_control,
      ``ChoiceList.final_return_arms, ``ChoiceList.final_return_control, ``ChoiceList.final_return_rejected,
      ``Recording.return_named, ``Recording.FramedTail.finishName, ``series_int_at,
      ``ChoiceList.LocalName.lookup, ``ChoiceList.LocalName.fit,
      ``ChoiceList.ScopedArm.localRead, ``ChoiceList.ScopedArm.named,
      ``ChoiceList.shadow_return_arms, ``ChoiceList.shadow_return_control,
      ``ChoiceList.long_return_arms, ``ChoiceList.long_return_control, ``ChoiceList.unbound_return_rejected,
      ``ChoiceList.enum_return_arms, ``ChoiceList.enum_return_control,
      ``ChoiceList.constructor_fallback, ``ChoiceList.enum_return_rejected, ``ChoiceList.return_boundaries,
      ``ChoiceList.Prefix.inScope, ``ChoiceList.PrefixIn.room, ``ChoiceList.Direct.inScope, ``ChoiceList.DirectIn.width,
      ``ChoiceList.Earlier.start, ``ChoiceList.Earlier.push, ``ChoiceList.Initializer.integer, ``ChoiceList.PrefixIn.derive,
      ``ChoiceList.ScopedArm.afterIn, ``ChoiceList.ScopedArm.namedIn, ``ChoiceList.DirectIn.scoped,
      ``ChoiceList.guarded_copy_arms, ``ChoiceList.guarded_copy_control,
      ``ChoiceList.inherited_copy_arms, ``ChoiceList.inherited_copy_control, ``ChoiceList.bare_fallback,
      ``ChoiceList.choice_children, ``ChoiceList.Arm.casesIn, ``ChoiceList.Arm.prepend,
      ``ChoiceList.choice_placed, ``ChoiceList.root_placed, ``ChoiceList.Arms.directIn, ``ChoiceList.DirectIn.atRoot,
      ``ChoiceList.endpoint_control, ``ChoiceList.choice_depth_control,
      ``ChoiceList.OrderedIn.cons, ``ChoiceList.choice_ranges, ``ChoiceList.root_ranges,
      ``ChoiceList.Branches.place, ``ChoiceList.Alternatives.place, ``ChoiceList.Alternatives.accepted,
      ``ChoiceList.guarded_copy_shape, ``ChoiceList.inherited_copy_shape,
      ``ChoiceList.read_pair_order, ``ChoiceList.read_pair_control,
      ``ChoiceList.suffix_end, ``ChoiceList.block_room, ``ChoiceList.OrderedIn.block,
      ``ChoiceList.guarded_copy_at, ``ChoiceList.inherited_copy_at, ``ChoiceList.copy_room_control,
      ``ChoiceList.suffix_inside, ``ChoiceList.prefix_sites, ``ChoiceList.PrefixSites.room,
      ``ChoiceList.PrefixSites.bind, ``ChoiceList.PrefixSites.check, ``ChoiceList.compute_loc,
      ``ChoiceList.guarded_loc, ``ChoiceList.PrefixShape.place, ``ChoiceList.nested_room,
      ``ChoiceList.LocalName.source_lookup, ``ChoiceList.Covers.start, ``ChoiceList.Covers.push,
      ``ChoiceList.initializer_of_integer, ``ChoiceList.InputIn.source_loop, ``ChoiceList.SourceLoop.bind,
      ``ChoiceList.SourceLoop.check, ``ChoiceList.SourceLoop.finish, ``ChoiceList.SourceLoop.lookup,
      ``ChoiceList.SourceLoop.returned_integer, ``ChoiceList.PrefixShape.returned, ``ChoiceList.shadowed_fallback,
      ``ChoiceList.IntegerPrefix.copy, ``ChoiceList.IntegerPrefix.derive, ``ChoiceList.guarded_site,
      ``ChoiceList.inherited_site, ``ChoiceList.guarded_copies, ``ChoiceList.inherited_copies,
      ``ChoiceList.copies_control, ``ChoiceList.hidden_not_integer,
      ``ChoiceList.Supported.derive, ``ChoiceList.Supported.atRoot, ``ChoiceList.Supported.resolved,
      ``ChoiceList.fork_copies, ``ChoiceList.fork_copies_control,
      ``ChoiceList.IntegerPrefix.ofSyntax, ``ChoiceList.guarded_syntax,
      ``ChoiceList.inherited_syntax, ``ChoiceList.prefix_scope_control,
      ``ChoiceList.Supported.returnX, ``ChoiceList.Supported.accepted,
      ``ChoiceList.gate_at, ``ChoiceList.guarded_tail_at, ``ChoiceList.choice_literal_control,
      ``ChoiceList.Supported.ofSyntax, ``ChoiceList.choice_form_control, ``ChoiceList.choice_scope_control,
      ``ChoiceList.choice_name_control, ``ChoiceList.choice_enum_control,
      ``ChoiceList.Supported.trace, ``ChoiceList.Supported.enclosed,
      ``ChoiceList.Supported.realize, ``ChoiceList.direct_guarded_at,
      ``ChoiceList.late_sites_at, ``ChoiceList.enclosed_guard_control,
      ``Trace.replay_model, ``Corresponds.failed_origin, ``Corresponds.named_edge,
      ``Trace.replay_two, ``Recording.operand_step, ``ChoiceList.ScopedList.empty_scope,
      ``Origin.traces, ``Origin.controls, ``Origin.IR.orders,
      ``Ordered.checked_ir, ``Ordered.lower_number, ``Order.branches, ``Order.aggregate,
      ``Trace.ordered_next, ``Trace.ordered_replay, ``Origin.middle_trace,
      ``Order.controls, ``Order.middle_position,
      ``Ordered.no_recs, ``Ordered.lower_guard, ``Order.guarded_body, ``Order.guarded_branches,
      ``Order.scan_returns, ``Order.live_some, ``Order.guarded_aggregate,
      ``Order.GuardedNext.returns, ``Trace.ordered_guards, ``Order.equivalent,
      ``Order.GuardedNext.program, ``Trace.guarded_program, ``Origin.between_trace,
      ``Order.guard_trace, ``Order.guard_controls,
      ``Ordered.Slots.push, ``Ordered.Values.push, ``Ordered.Stored.push, ``Ordered.compute_empty,
      ``Ordered.lower_in, ``Ordered.test_empty, ``Ordered.lower_test, ``Order.walk_zero,
      ``Order.lexical_body, ``Order.lexical_branches, ``Order.LexicalNext.zero,
      ``Trace.ordered_in, ``Order.LexicalNext.program, ``Trace.lexical_program,
      ``Origin.between_locals, ``Order.local_trace, ``Order.local_controls,
      ``Ordered.SelfSlot.push, ``Ordered.SelfValue.push, ``Ordered.SelfStored.push,
      ``Ordered.compute_none, ``Ordered.lower_at, ``Ordered.test_none, ``Ordered.lower_test_at,
      ``Order.walk_none, ``Order.body_at, ``Order.branches_at, ``Trace.ordered_at,
      ``Order.NextAt.program, ``Trace.receiver_program,
      ``Order.field_trace, ``Order.field_shape, ``Order.field_control, ``Order.field_controls,
      ``Order.tail_frame, ``Order.tail_form, ``Receiver.read_field, ``Receiver.Operand.binary,
      ``Receiver.operand, ``Receiver.condition, ``Receiver.finish, ``Receiver.prepend,
      ``Receiver.derive, ``Receiver.Traversal.trace, ``Receiver.trace, ``Receiver.program,
      ``Receiver.chain, ``Receiver.controls,
      ``fixed_selection, ``Order.translate_bind, ``ScalarDemo.original, ``ScalarDemo.distinct,
      ``ScalarDemo.fixed, ``ScalarDemo.trace, ``ScalarDemo.accepted, ``ScalarDemo.lowering,
      ``ScalarDemo.ir_init, ``ScalarDemo.ir_safe, ``ScalarDemo.ir_events, ``ScalarDemo.ir_stream,
      ``ScalarDemo.ir_next, ``ScalarDemo.source_next, ``ScalarDemo.bridge, ``ScalarDemo.Bridge.edge,
      ``ScalarDemo.violation, ``ScalarDemo.control,
      ``ScalarDemo.Export.exact_program, ``ScalarDemo.Export.checked, ``ScalarDemo.Export.reset, ``ScalarDemo.Export.safe,
      ``ScalarDemo.Export.stream, ``ScalarDemo.Export.transport, ``ScalarDemo.Export.Transport.edge,
      ``ScalarDemo.Export.Run.reach, ``ScalarDemo.Export.Run.expansion, ``ScalarDemo.Export.Run.named,
      ``ScalarDemo.Export.violation, ``ScalarDemo.Export.control, ``ScalarDemo.Export.decoded, ``ScalarDemo.Export.unique,
      ``ScalarDemo.fits, ``ScalarDemo.valid_iff, ``ScalarDemo.room, ``ScalarDemo.excess,
      ``ScalarDemo.family, ``ScalarDemo.supported, ``ScalarDemo.recognized, ``ScalarDemo.Family.complete,
      ``ScalarDemo.Family.steps, ``ScalarDemo.Family.source, ``ScalarDemo.Family.typed, ``ScalarDemo.Family.exported,
      ``ScalarDemo.Family.replay, ``ScalarDemo.Family.extended, ``ScalarDemo.Family.safe, ``ScalarDemo.Family.named,
      ``ScalarDemo.boundary,
      ``ScalarDemo.Sites.shape, ``ScalarDemo.Sites.places, ``ScalarDemo.Sites.recordings,
      ``ScalarDemo.Sites.fits, ``ScalarDemo.Sites.valid_iff, ``ScalarDemo.Sites.trace, ``ScalarDemo.Sites.accepted,
      ``ScalarDemo.Sites.preserve, ``ScalarDemo.Sites.Preserved.edges, ``ScalarDemo.Sites.Preserved.source,
      ``ScalarDemo.Sites.Preserved.verdict, ``ScalarDemo.Sites.Preserved.endpoint,
      ``ScalarDemo.Sites.Preserved.named_results, ``ScalarDemo.Sites.relocate,
      ``ScalarDemo.Sites.layouts, ``ScalarDemo.Sites.invalid,
      ``BlockAt.fixed_selection, ``BlockAt.placed, ``BlockAt.accepted,
      ``ScalarDemo.Sites.contain, ``ScalarDemo.Sites.places_at, ``ScalarDemo.Sites.fits_at,
      ``ScalarDemo.Sites.valid_at, ``ScalarDemo.Sites.trace_at, ``ScalarDemo.Sites.accepted_at,
      ``ScalarDemo.Sites.fixed_at, ``ScalarDemo.Sites.preserve_at, ``ScalarDemo.Sites.PreservedAt.edges,
      ``ScalarDemo.Sites.PreservedAt.source, ``ScalarDemo.Sites.PreservedAt.verdict, ``ScalarDemo.Sites.PreservedAt.endpoint,
      ``ScalarDemo.Sites.PreservedAt.named_results, ``ScalarDemo.Sites.relocate_at, ``ScalarDemo.Sites.blocks,
      ``ScalarDemo.Sites.neighbors,
      ``BlockAt.MethodSites.fixed_selection, ``BlockAt.MethodSites.placed,
      ``BlockAt.MethodSites.accepted, ``ScalarDemo.Sites.contain_in,
      ``ScalarDemo.Sites.places_method, ``ScalarDemo.Sites.recordings_in,
      ``ScalarDemo.Sites.fits_method, ``ScalarDemo.Sites.valid_method,
      ``ScalarDemo.Sites.trace_method, ``ScalarDemo.Sites.accepted_method,
      ``ScalarDemo.Sites.fixed_method, ``ScalarDemo.Sites.preserve_method,
      ``ScalarDemo.Sites.PreservedMethod.edges, ``ScalarDemo.Sites.PreservedMethod.source,
      ``ScalarDemo.Sites.PreservedMethod.verdict, ``ScalarDemo.Sites.PreservedMethod.endpoint,
      ``ScalarDemo.Sites.PreservedMethod.named_results, ``ScalarDemo.Sites.relocate_method,
      ``ScalarDemo.Sites.methods, ``ScalarDemo.Sites.method_neighbors,
      ``BlockAt.MethodSites.selection_in, ``BlockAt.MethodSites.placed_in,
      ``BlockAt.MethodSites.accepted_in, ``ScalarDemo.Sites.places_in,
      ``ScalarDemo.Sites.fits_in, ``ScalarDemo.Sites.valid_in,
      ``ScalarDemo.Sites.trace_in, ``ScalarDemo.Sites.accepted_in,
      ``ScalarDemo.Sites.fixed_in, ``ScalarDemo.Sites.preserve_in,
      ``ScalarDemo.Sites.PreservedIn.edges, ``ScalarDemo.Sites.PreservedIn.source,
      ``ScalarDemo.Sites.PreservedIn.verdict, ``ScalarDemo.Sites.PreservedIn.endpoint,
      ``ScalarDemo.Sites.PreservedIn.named_results, ``ScalarDemo.Sites.relocate_in,
      ``ScalarDemo.Sites.surroundings, ``ScalarDemo.Sites.surrounding_neighbors,
      ``BlockAt.MethodSites.read_owner, ``BlockAt.MethodSites.owner_placement,
      ``BlockAt.MethodSites.move_owner, ``BlockAt.MethodSites.selection_owned,
      ``BlockAt.MethodSites.placed_owned, ``BlockAt.MethodSites.accepted_owned,
      ``ScalarDemo.Sites.places_owned, ``ScalarDemo.Sites.fits_owned,
      ``ScalarDemo.Sites.valid_owned, ``ScalarDemo.Sites.owner_window,
      ``ScalarDemo.Sites.trace_owned, ``ScalarDemo.Sites.accepted_owned,
      ``ScalarDemo.Sites.fixed_owned, ``ScalarDemo.Sites.preserve_owned,
      ``ScalarDemo.Sites.PreservedOwned.edges, ``ScalarDemo.Sites.PreservedOwned.source,
      ``ScalarDemo.Sites.PreservedOwned.verdict, ``ScalarDemo.Sites.PreservedOwned.endpoint,
      ``ScalarDemo.Sites.PreservedOwned.named_results, ``ScalarDemo.Sites.relocate_owned,
      ``ScalarDemo.Sites.move_iff, ``ScalarDemo.Sites.owner_windows,
      ``BlockAt.Outer.read_eq, ``BlockAt.Outer.separate,
      ``BlockAt.MethodSites.file_placement, ``BlockAt.MethodSites.move_file,
      ``BlockAt.MethodSites.selection_file, ``BlockAt.MethodSites.placed_file,
      ``BlockAt.MethodSites.accepted_file, ``ScalarDemo.Sites.places_file,
      ``ScalarDemo.Sites.fits_file, ``ScalarDemo.Sites.valid_file,
      ``ScalarDemo.Sites.file_window, ``ScalarDemo.Sites.trace_file,
      ``ScalarDemo.Sites.accepted_file, ``ScalarDemo.Sites.fixed_file,
      ``ScalarDemo.Sites.preserve_file, ``ScalarDemo.Sites.PreservedFile.edges,
      ``ScalarDemo.Sites.PreservedFile.source, ``ScalarDemo.Sites.PreservedFile.verdict,
      ``ScalarDemo.Sites.PreservedFile.endpoint, ``ScalarDemo.Sites.PreservedFile.named_results,
      ``ScalarDemo.Sites.relocate_file, ``ScalarDemo.Sites.move_file_iff,
      ``ScalarDemo.Sites.file_windows, ``ScalarDemo.Sites.file_neighbors,
      ``BlockAt.MethodSites.file_checks, ``ScalarDemo.Sites.method_placement,
      ``ScalarDemo.Sites.read_methods, ``ScalarDemo.Sites.valid_rebind,
      ``ScalarDemo.Sites.PreservedFile.recording, ``ScalarDemo.Sites.relocate_rebind,
      ``ScalarDemo.Sites.valid_methods, ``ScalarDemo.Sites.move_methods_iff,
      ``ScalarDemo.Sites.internal_iff, ``ScalarDemo.Sites.joint_windows,
      ``ScalarDemo.Sites.joint_neighbors, ``ScalarDemo.Sites.compact_move,
      ``ScalarDemo.repeat_endpoint, ``ScalarDemo.finite_replay,
      ``ScalarDemo.Sites.PreservedFile.finite_replay, ``ScalarDemo.Sites.PreservedFile.replay_error,
      ``sourceLine, ``Trace.reflect_named,
      ``sourceHop, ``Trace.forward_named,
      ``ScalarDemo.Sites.Comparison.placement, ``ScalarDemo.Sites.Comparison.valid,
      ``ScalarDemo.Sites.Comparison.relocate, ``ScalarDemo.Sites.Comparison.window,
      ``ScalarDemo.Sites.Comparison.atBytes_valid, ``ScalarDemo.Sites.Comparison.overlap,
      ``ScalarDemo.Sites.Comparison.shifted, ``Trace.named_iff,
      ``template, ``SelectorControl.selected, ``SelectorControl.stale_selector,
      ``bounded_at, ``reselect, ``SelectorControl.crossed_export, ``SelectorControl.replay,
      ``SelectorControl.shadow, ``SelectorControl.duplicate,
      ``SelectorControl.moved_replay, ``SelectorControl.moved_outcomes,
      ``ScalarDemo.Export.exact_program_for, ``ScalarDemo.Export.rejects_name,
      ``ScalarDemo.Export.checked_for, ``ScalarDemo.recognized_for,
      ``read_methods_at, ``bounded_methods, ``method_template,
      ``SelectorControl.placement, ``SelectorControl.selected_labels,
      ``SelectorControl.forest_budget, ``SelectorControl.forest_pair, ``SelectorControl.signed_selection,
      ``Corresponds.expansion_agreement,
      ``BlockAt.MethodSites.CorrespondsIn.expansion_agreement,
      ``ExpansionAgreement.deadlock, ``ExpansionAgreement.enabled,
      ``Trace.deadlock, ``Trace.reset_failure,
      ``strict_deadlock, ``mixed_failure,
      ``ScalarDemo.Sites.PreservedFile.no_deadlock,
      ``Trace.finite_deadlock, ``EndAgreement.refutes, ``one_edge_deadlock,
      ``Corresponds.reachable_end, ``Trace.reachable_replay, ``Trace.refute_at,
      ``Receiver.reachable_overflow,
      ``Trace.scalar_safety, ``ChoiceList.safe_cycle, ``survivor_gap,
      ``IntLayout.Layout.installed, ``IntLayout.Layout.lay, ``IntLayout.layout_fields, ``IntLayout.row_lookup,
      ``IntLayout.index, ``IntLayout.field_term, ``IntLayout.field_value, ``IntLayout.construct_source,
      ``IntLayout.update_source, ``IntLayout.okOfWp, ``IntLayout.variable_term, ``IntLayout.variable_at,
      ``IntLayout.fields_run, ``IntLayout.packaged, ``IntLayout.at_shape, ``IntLayout.self_term,
      ``IntLayout.construct_wp, ``IntLayout.update_wp, ``IntLayout.project_wp, ``IntLayout.literal,
      ``IntLayout.construct, ``IntLayout.update, ``IntLayout.receiver, ``IntLayout.project,
      ``IntLayout.ordinary_projection, ``IntLayout.unchanged, ``IntLayout.rejects, ``IntLayout.Example.plain,
      ``IntLayout.Example.integer, ``IntLayout.Example.declared, ``IntLayout.Example.receiver_input,
      ``IntLayout.Example.entries, ``IntLayout.Example.patch, ``IntLayout.Example.pair_layout,
      ``IntLayout.Example.pair_construct, ``IntLayout.Example.pair_project, ``IntLayout.Example.pair_self,
      ``IntLayout.Example.pair_update, ``IntLayout.Example.pair_swapped,
      ``IntLayout.Example.reordered,
      ``MixedLayout.Layout.installed, ``MixedLayout.Layout.lay, ``MixedLayout.Layout.layout_fields,
      ``MixedLayout.index, ``MixedLayout.field_value, ``MixedLayout.Written.overlay,
      ``MixedLayout.row_lookup, ``MixedLayout.construct_source, ``MixedLayout.update_source,
      ``MixedLayout.fields_run, ``MixedLayout.packaged, ``MixedLayout.at_shape, ``MixedLayout.self_term,
      ``MixedLayout.construct_wp, ``MixedLayout.update_wp, ``MixedLayout.project_wp,
      ``MixedLayout.construct, ``MixedLayout.update, ``MixedLayout.receiver, ``MixedLayout.project,
      ``MixedLayout.ordinary_projection, ``MixedLayout.unchanged, ``MixedLayout.rejects,
      ``MixedLayout.Example.constructor_input, ``MixedLayout.Example.permuted,
      ``MixedLayout.Example.reordered, ``MixedLayout.Example.expected,
      ``MixedLayout.Example.swapped, ``MixedLayout.Example.wrong_tag,
      ``ChoiceShape.Forest.append, ``ChoiceShape.Forest.all, ``ForestStep.plain, ``ForestStep.selected,
      ``ForestStep.withPair, ``ForestStep.paired, ``ForestStep.receiver_control, ``ForestStep.error_control,
      ``DirectSafety.Supports.trace, ``DirectSafety.Supports.constant, ``DirectSafety.Supports.safety,
      ``DirectSafety.supported, ``DirectSafety.withGuard, ``DirectSafety.guarded_control,
      ``DirectSafety.touching_control,
      ``ReceiverSafety.traversal, ``ReceiverSafety.fits, ``ReceiverSafety.raw,
      ``ReceiverSafety.safety, ``ReceiverSafety.control,
      ``ReceiverSafety.ArmOrder.traversal, ``ReceiverSafety.ArmOrder.fits, ``ReceiverSafety.ArmOrder.parts,
      ``ReceiverSafety.ArmOrder.raw, ``ReceiverSafety.ArmOrder.safety, ``ReceiverSafety.ArmOrder.control,
      ``ReceiverSafety.Flat.traversal, ``ReceiverSafety.Flat.fits, ``ReceiverSafety.Flat.parts,
      ``ReceiverSafety.Flat.raw, ``ReceiverSafety.Flat.safety, ``ReceiverSafety.Flat.control,
      ``ReceiverSafety.Flat.Forest.traversal, ``ReceiverSafety.Flat.Forest.fits, ``ReceiverSafety.Flat.Forest.parts,
      ``ReceiverSafety.Flat.Forest.raw, ``ReceiverSafety.Flat.Forest.safety, ``ReceiverSafety.Flat.Forest.control,
      ``ReceiverSafety.GuardedShift.traversal, ``ReceiverSafety.GuardedShift.fits, ``ReceiverSafety.GuardedShift.parts,
      ``ReceiverSafety.GuardedShift.raw, ``ReceiverSafety.GuardedShift.safety, ``ReceiverSafety.GuardedShift.control,
      ``ReceiverSafety.Flat.Gated.traversal, ``ReceiverSafety.Flat.Gated.parts, ``ReceiverSafety.Flat.Gated.raw,
      ``ReceiverSafety.Flat.Gated.retained, ``ReceiverSafety.Flat.Gated.safety, ``ReceiverSafety.Flat.Gated.control,
      ``ReceiverSafety.Flat.Gated.traversalAt, ``ReceiverSafety.Flat.Gated.partsAt, ``ReceiverSafety.Flat.Gated.rawAt,
      ``ReceiverSafety.Flat.Gated.retainedAt, ``ReceiverSafety.Flat.Gated.safetyAt, ``ReceiverSafety.Flat.Gated.twins_control,
      ``ReceiverSafety.Flat.Recursive.traversal, ``ReceiverSafety.Flat.Recursive.raw, ``ReceiverSafety.Flat.Recursive.retained,
      ``ReceiverSafety.Flat.Recursive.safety, ``ReceiverSafety.Flat.Recursive.enabled, ``ReceiverSafety.Flat.Recursive.disabled,
      ``ReceiverSafety.Flat.Recursive.checked_traversal, ``ReceiverSafety.Flat.Recursive.checked_raw, ``ReceiverSafety.Flat.Recursive.checked_retained,
      ``ReceiverSafety.Flat.Recursive.checked_safety, ``ReceiverSafety.Flat.Recursive.guard_overflow, ``ReceiverSafety.Flat.Recursive.guard_false,
      ``ReceiverSafety.Flat.Recursive.guard_underflow, ``ReceiverSafety.Flat.Recursive.guard_minimum, ``ReceiverSafety.Flat.Recursive.subtract_minimum,
      ``ReceiverSafety.Flat.Recursive.Calc.evaluate,
      ``ReceiverSafety.Flat.Recursive.GuardPair.condition,
      ``ReceiverSafety.Flat.Recursive.GuardPair.failed,
      ``ReceiverSafety.Flat.Recursive.GuardPair.evaluate,
      ``ReceiverSafety.Flat.Recursive.intermediate_overflow,
      ``ReceiverSafety.Flat.Recursive.intermediate_disabled,
      ``Reuse.segment,
      ``Reuse.Cuts,
      ``Reuse.Arms,
      ``Reuse.Arms.nil,
      ``Reuse.Arms.cons,
      ``Reuse.Arms.cuts,
      ``Reuse.Arms.drop,
      ``Reuse.Arms.slice,
      ``Reuse.retained_arms,
      ``Reuse.retained_cuts,
      ``ReceiverSafety.Flat.Recursive.NestedExample.Budget.keys,
      ``ReceiverSafety.Flat.Recursive.NestedExample.Budget.shiftedForm,
      ``ReceiverSafety.Flat.Recursive.NestedExample.Budget.uniqueTarget,
      ``ReceiverSafety.Flat.Recursive.NestedExample.Budget.construct,
      ``ReceiverSafety.Flat.Recursive.NestedExample.Budget.budgetBody,
      ``ReceiverSafety.Flat.Recursive.NestedExample.Budget.Agrees,
      ``ReceiverSafety.Flat.Recursive.NestedExample.Budget.caller,
      ``ReceiverSafety.Flat.Recursive.NestedExample.Budget.mixedRun,
      ``ReceiverSafety.Flat.Recursive.NestedExample.Budget.mixedRows,
      ``ReceiverSafety.Flat.Recursive.NestedExample.Budget.mixedVals,
      ``ReceiverSafety.Flat.Recursive.NestedExample.Budget.CheckAt,
      ``ReceiverSafety.Flat.Recursive.NestedExample.Budget.tested,
      ``ReceiverSafety.Flat.Recursive.NestedExample.Budget.mixedControl,
      ``ReceiverSafety.Flat.Recursive.FlatBudget.steps,
      ``ReceiverSafety.Flat.Recursive.FlatBudget.request,
      ``ReceiverSafety.Flat.Recursive.FlatBudget.keys,
      ``ReceiverSafety.Flat.Recursive.FlatBudget.construct,
      ``ReceiverSafety.Flat.Recursive.FlatBudget.rebuilt,
      ``ReceiverSafety.Flat.Recursive.FlatBudget.uniqueSource,
      ``ReceiverSafety.Flat.Recursive.FlatBudget.Stable,
      ``ReceiverSafety.Flat.Recursive.FlatBudget.caller,
      ``ReceiverSafety.Flat.Recursive.FlatBudget.lowN,
      ``ReceiverSafety.Flat.Recursive.FlatBudget.readRows,
      ``ReceiverSafety.Flat.Recursive.FlatBudget.Sees,
      ``ReceiverSafety.Flat.Recursive.FlatBudget.observe,
      ``ReceiverSafety.Flat.Recursive.FlatBudget.mutant,
      ``ReceiverSafety.Flat.Recursive.FlatBudget.control,
      ``ReceiverSafety.Flat.Recursive.ChoiceOutcomes.forestLift,
      ``ReceiverSafety.Flat.Recursive.ChoiceOutcomes.forestControl,
      ``ReceiverSafety.Flat.Recursive.ChoiceOutcomes.forestFits,
      ``ReceiverSafety.Flat.Recursive.ChoiceOutcomes.forestPreserves,
      ``ReceiverSafety.Flat.Recursive.ChoiceOutcomes.forestJoint,
      ``ReceiverSafety.Flat.Recursive.ChoiceOutcomes.forestAll,
      ``ReceiverSafety.Flat.Recursive.ChoiceOutcomes.forestJointControl,
      ``ReceiverSafety.Flat.Recursive.ChoiceOutcomes.Forest.plan,
      ``ReceiverSafety.Flat.Recursive.ChoiceOutcomes.translate_preserves_of_forest,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.collect_arms,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.collect_inspect,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.leaf_events,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.collect_marks,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.guarded_choice,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.occurrence_control,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.guard_control,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.singleton_return,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.layer_append,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.layer_returns,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.leaf_returns,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.layer_inspect,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.layer_eval,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.depth_control,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.Shape.ordered,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.collect_append,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.Shape.fold,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.Shape.preserves,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.nested_choice,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.nested_labels,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.nested_depth_control,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.nested_guard_control,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.LabelTree.select_labels,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.LabelTree.shape_labels,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.LabelTree.preserves,
      ``ReceiverSafety.Flat.Recursive.GuardedChoiceEvents.LabelTree.overflow_control,
      ``Number.recombine,
      ``Guard.recombine,
      ``Body.recombine,
      ``Body.budgets,
      ``Cases.BudgetAgreement,
      ``Cases.ReceiverSafety.Flat.Recursive.SiteChoices.resolve,
      ``Cases.ReceiverSafety.Flat.Recursive.SiteChoices.checked,
      ``Cases.Trace.allBudgets,
      ``Cases.ReceiverSafety.Flat.Recursive.SiteChoices.allBudgets,
      ``ChoiceBridge.choice_excluded,
      ``ChoiceBridge.add_term,
      ``ChoiceBridge.check_term,
      ``ChoiceBridge.wrap,
      ``ChoiceBridge.gate_arm,
      ``ChoiceBridge.Arms.render,
      ``ChoiceBridge.receiver_bind_block,
      ``ChoiceBridge.stepActOf_receiver_block,
      ``ChoiceBridge.capture_step_block,
      ``ChoiceBridge.translate,
      ``ChoiceBridge.translate_preserves,
      ``ChoiceBridge.Plan.derive,
      ``ChoiceBridge.Plan.preserves,
      ``ChoiceBridge.Arms.valid_bounds,
      ``ChoiceBridge.translate_preserves_of_valid,
      ``ForestSelection.unique,
      ``ForestSelection.body_iff,
      ``ForestSelection.atNext_iff,
      ``ForestSelection.onNext_iff,
      ``ForestSelection.selected_iff,
      ``ForestSelection.duplicate_control,
      ``ForestSelection.prefix_exit,
      ``ForestSelection.prefix_run,
      ``ForestSelection.prepare,
      ``ForestSelection.prepared_iff,
      ``ForestSelection.prefix_control,
      ``StateEntry.ret_singleton,
      ``StateEntry.selected_input,
      ``StateEntry.receiver_has_no_extra,
      ``StateEntry.named_context,
      ``StateEntry.Input.enter,
      ``StateEntry.selected_state_entry,
      ``StateEntry.record_width,
      ``StateEntry.old_return_width,
      ``StateEntry.complete_return,
      ``StateEntry.literal_return,
      ``StateEntry.width_control,
      ``HelperArgs.scope_self,
      ``HelperArgs.bind_literals,
      ``HelperArgs.evaluate,
      ``HelperArgs.bind_evaluates,
      ``HelperArgs.missing_actual,
      ``HelperArgs.argument_control,
      ``InlineResolution.Found.read,
      ``InlineResolution.wrong_instance,
      ``InlineResolution.dispatch,
      ``InlineResolution.Layouts.params,
      ``InlineResolution.Ready.lookup,
      ``InlineResolution.resolve,
      ``InlineResolution.free_call,
      ``InlineResolution.self_call,
      ``InlineResolution.missing_receiver,
      ``InlineResolution.missing_signature,
      ``InlineResolution.shifted_method,
      ``InlineResolution.shifted_eval,
      ``InlineResolution.overflow_control,
      ``MixedActuals.name_separate,
      ``MixedActuals.translate_value,
      ``MixedActuals.evaluate_value,
      ``MixedActuals.Scope.retains,
      ``MixedActuals.keeps_push,
      ``MixedActuals.failure_sticks,
      ``MixedActuals.bind_mixed,
      ``MixedActuals.int_layouts,
      ``MixedActuals.mixed_method,
      ``MixedActuals.order_control,
      ``ParamReturn.pick_independent,
      ``ParamReturn.visible_push,
      ``ParamReturn.visible_after,
      ``ParamReturn.lookup_after,
      ``ParamReturn.reads_after,
      ``ParamReturn.param_term,
      ``ParamReturn.body_result,
      ``ParamReturn.after_args,
      ``ParamReturn.realized,
      ``ParamReturn.return_method,
      ``ParamReturn.parameter_control,
      ``Composition.Examples.increment_body,
      ``Composition.Examples.increment_leaf,
      ``Composition.Examples.fixed_leaf,
      ``Composition.Examples.extended_choice,
      ``Composition.Examples.boundaries,
      ``Composition.actual,
      ``Composition.static_scope,
      ``Composition.bindings,
      ``Composition.scope_layout,
      ``Composition.uniform,
      ``Composition.method,
      ``Composition.picked,
      ``Composition.free,
      ``Composition.siblings,
      ``Composition.choice,
      ``Composition.forest,
      ``Composition.bare,
      ``Composition.guarded,
      ``Composition.selected,
      ``Composition.Examples.layout,
      ``Composition.Examples.put_site,
      ``Composition.Examples.reset_leaf,
      ``Composition.Examples.put,
      ``Composition.Examples.put_leaf,
      ``Composition.Examples.mismatched,
      ``Composition.Examples.nested,
      ``Composition.Examples.running,
      ``Composition.Examples.observed,
      ``Composition.Examples.outcomes,
      ``Composition.Examples.skipped,
      ``Composition.Examples.insufficient,
      ``ReceiverSafety.Flat.Recursive.CheckedBranches.method_walk,
      ``ReceiverSafety.Flat.Recursive.ChoiceOutcomes.selected_arms,
      ``ReceiverSafety.Flat.Recursive.ChoiceOutcomes.selected_receiver,
      ``ReceiverSafety.Flat.Recursive.ChoiceOutcomes.translate_preserves_of_selected_forest,
      ``ReceiverSafety.Flat.Recursive.ChoiceOutcomes.selected_control,
      ``ReceiverSafety.Flat.Recursive.CheckedBranches.append,
      ``ReceiverSafety.Flat.Recursive.compose,
      ``ReceiverSafety.Flat.Recursive.CutExample.firstGroup,
      ``ReceiverSafety.Flat.Recursive.CutExample.secondGroup,
      ``ReceiverSafety.Flat.Recursive.CutExample.request,
      ``ReceiverSafety.Flat.Recursive.CutExample.control,
      ``ReceiverSafety.Flat.Recursive.SliceExample.steps,
      ``ReceiverSafety.Flat.Recursive.SliceExample.request,
      ``ReceiverSafety.Flat.Recursive.SliceExample.Sees,
      ``ReceiverSafety.Flat.Recursive.SliceExample.control,
      ``ReceiverSafety.Flat.Recursive.SliceExample.dropped_error,
      ``ReceiverSafety.Flat.Recursive.Guarded,
      ``ReceiverSafety.Flat.Recursive.Guarded.mk,
      ``ReceiverSafety.Flat.Recursive.Guarded.condition,
      ``ReceiverSafety.Flat.Recursive.Guarded.children,
      ``ReceiverSafety.Flat.Recursive.retained_guard,
      ``ReceiverSafety.Flat.Recursive.Guarded.slice,
      ``ReceiverSafety.Flat.Recursive.NestedExample.children,
      ``ReceiverSafety.Flat.Recursive.NestedExample.steps,
      ``ReceiverSafety.Flat.Recursive.NestedExample.request,
      ``ReceiverSafety.Flat.Recursive.NestedExample.runSource,
      ``ReceiverSafety.Flat.Recursive.NestedExample.runTarget,
      ``ReceiverSafety.Flat.Recursive.NestedExample.Sees,
      ``ReceiverSafety.Flat.Recursive.NestedExample.control,
      ``ReceiverSafety.Flat.Recursive.NestedExample.dropped_error,
      ``ReceiverSafety.Flat.Recursive.GuardPath,
      ``ReceiverSafety.Flat.Recursive.GuardPath.here,
      ``ReceiverSafety.Flat.Recursive.GuardPath.step,
      ``ReceiverSafety.Flat.Recursive.Along,
      ``ReceiverSafety.Flat.Recursive.Along.here,
      ``ReceiverSafety.Flat.Recursive.Along.step,
      ``ReceiverSafety.Flat.Recursive.retained_path,
      ``ReceiverSafety.Flat.Recursive.Along.slice,
      ``ReceiverSafety.Flat.Recursive.PathExample.steps,
      ``ReceiverSafety.Flat.Recursive.PathExample.pick,
      ``ReceiverSafety.Flat.Recursive.PathExample.request,
      ``ReceiverSafety.Flat.Recursive.PathExample.Seen,
      ``ReceiverSafety.Flat.Recursive.PathExample.literals,
      ``ReceiverSafety.Flat.Recursive.PathExample.control,
      ``ReceiverSafety.Flat.Recursive.PathExample.short_circuit,
      ``ReceiverSafety.Flat.Recursive.PathExample.shifts,
      ``ReceiverSafety.Flat.Recursive.PathExample.erased,
      ``ReceiverSafety.Flat.Recursive.PathExample.dropped_error,
      ``ReceiverSafety.Flat.Recursive.surround,
      ``ReceiverSafety.Flat.Recursive.rebuildSource,
      ``ReceiverSafety.Flat.Recursive.rebuildTarget,
      ``ReceiverSafety.Flat.Recursive.Along.reconstruct,
      ``ReceiverSafety.Flat.Recursive.reconstructed_step,
      ``ReceiverSafety.Flat.Recursive.RebuildExample.leaves,
      ``ReceiverSafety.Flat.Recursive.RebuildExample.kids,
      ``ReceiverSafety.Flat.Recursive.RebuildExample.steps,
      ``ReceiverSafety.Flat.Recursive.RebuildExample.request,
      ``ReceiverSafety.Flat.Recursive.RebuildExample.pick,
      ``ReceiverSafety.Flat.Recursive.RebuildExample.Seen,
      ``ReceiverSafety.Flat.Recursive.RebuildExample.control,
      ``ReceiverSafety.Flat.Recursive.splice,
      ``ReceiverSafety.Flat.Recursive.locate,
      ``ReceiverSafety.Flat.Recursive.sourceFrame,
      ``ReceiverSafety.Flat.Recursive.targetFrame,
      ``ReceiverSafety.Flat.Recursive.Along.replacement,
      ``ReceiverSafety.Flat.Recursive.replacement_step,
      ``ReceiverSafety.Flat.Recursive.RebuildExample.withLeaves,
      ``ReceiverSafety.Flat.Recursive.RebuildExample.regroup,
      ``ReceiverSafety.Flat.Recursive.PathExample.middle,
      ``ReceiverSafety.Flat.Recursive.PathExample.twice,
      ``ReceiverSafety.Flat.Recursive.PathExample.withMiddle,
      ``ReceiverSafety.Flat.Recursive.PathExample.repeat_failure,
      ``ReceiverSafety.Flat.Recursive.edit,
      ``ReceiverSafety.Flat.Recursive.Along.reopen,
      ``ReceiverSafety.Flat.Recursive.successive_step,
      ``ReceiverSafety.Flat.Recursive.RebuildExample.pairs,
      ``ReceiverSafety.Flat.Recursive.RebuildExample.splitActions,
      ``ReceiverSafety.Flat.Recursive.RebuildExample.staggered,
      ``ReceiverSafety.Flat.Recursive.FiniteEdits.Site,
      ``ReceiverSafety.Flat.Recursive.FiniteEdits.replay,
      ``ReceiverSafety.Flat.Recursive.FiniteEdits.observe,
      ``ReceiverSafety.Flat.Recursive.FiniteEdits.Stable,
      ``ReceiverSafety.Flat.Recursive.FiniteEdits.Stable.at_stage,
      ``ReceiverSafety.Flat.Recursive.FiniteEdits.rebuild,
      ``ReceiverSafety.Flat.Recursive.FiniteEdits.replay_eq,
      ``ReceiverSafety.Flat.Recursive.FiniteEdits.Preserved,
      ``ReceiverSafety.Flat.Recursive.FiniteEdits.finite_step,
      ``ReceiverSafety.Flat.Recursive.RebuildExample.roundTrip,
      ``ReceiverSafety.Flat.Recursive.RebuildExample.finite_round_trip,
      ``ReceiverSafety.Flat.Recursive.FiniteEdits.stale_widths,
      ``ReceiverSafety.Flat.Recursive.PathExample.masked_history,
      ``ReceiverSafety.Flat.Recursive.Regroup.Packed,
      ``ReceiverSafety.Flat.Recursive.Regroup.Packed.nil,
      ``ReceiverSafety.Flat.Recursive.Regroup.Packed.keep,
      ``ReceiverSafety.Flat.Recursive.Regroup.Packed.group,
      ``ReceiverSafety.Flat.Recursive.Regroup.Ready,
      ``ReceiverSafety.Flat.Recursive.Regroup.Ready.run,
      ``ReceiverSafety.Flat.Recursive.Regroup.source_tail,
      ``ReceiverSafety.Flat.Recursive.Regroup.target_tail,
      ``ReceiverSafety.Flat.Recursive.Regroup.Grouping,
      ``ReceiverSafety.Flat.Recursive.Regroup.Grouping.observe_eq,
      ``ReceiverSafety.Flat.Recursive.Regroup.stable,
      ``ReceiverSafety.Flat.Recursive.Regroup.regroup_step,
      ``ReceiverSafety.Flat.Recursive.Regroup.Packed.wrapAll,
      ``ReceiverSafety.Flat.Recursive.Regroup.typed_flat,
      ``ReceiverSafety.Flat.Recursive.Regroup.literal,
      ``ReceiverSafety.Flat.Recursive.Regroup.shift,
      ``ReceiverSafety.Flat.Recursive.SliceExample.mixedArms,
      ``ReceiverSafety.Flat.Recursive.SliceExample.nestedArms,
      ``ReceiverSafety.Flat.Recursive.SliceExample.edits,
      ``ReceiverSafety.Flat.Recursive.SliceExample.grouped,
      ``ReceiverSafety.Flat.Recursive.SliceExample.mixed_history,
      ``ReceiverSafety.Flat.Recursive.SliceExample.swapped,
      ``ReceiverSafety.Flat.Recursive.SliceExample.dropped,
      ``ReceiverSafety.Flat.Recursive.SliceExample.discriminate_regrouping,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.testDepth,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.test_run,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.guard_run,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.Forest,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.Forest.nil,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.Forest.leaf,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.Forest.guard,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.Forest.group,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.Forest.tail,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.Target,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.Target.nil,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.Target.keep,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.Target.guard,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.Target.group,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.Target.run,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.Grouped,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.Grouped.observe_eq,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.stable,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.guarded_step,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.Forest.wrap,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.Target.wrap,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.Target.refl,
      ``ReceiverSafety.Flat.Recursive.NestedExample.inside,
      ``ReceiverSafety.Flat.Recursive.NestedExample.changes,
      ``ReceiverSafety.Flat.Recursive.NestedExample.grouped_guard,
      ``ReceiverSafety.Flat.Recursive.NestedExample.guarded_history,
      ``ReceiverSafety.Flat.Recursive.NestedExample.light,
      ``ReceiverSafety.Flat.Recursive.NestedExample.depth_controls,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.Forest.mono,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.Grouped.mono,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.Grouped.observe_mono,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.Forest.lower_bound,
      ``ReceiverSafety.Flat.Recursive.NestedExample.test_boundary,
      ``ReceiverSafety.Flat.Recursive.NestedExample.child_boundary,
      ``ReceiverSafety.Flat.Recursive.NestedExample.reuse_eight,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.Grouped.agree,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.Stage,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.maxDepth,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.maxDepth_le,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.at_budget,
      ``ReceiverSafety.Flat.Recursive.GuardedRegroup.history_step,
      ``ReceiverSafety.Flat.Recursive.NestedExample.originalSite,
      ``ReceiverSafety.Flat.Recursive.NestedExample.innerSite,
      ``ReceiverSafety.Flat.Recursive.NestedExample.outerSite,
      ``ReceiverSafety.Flat.Recursive.NestedExample.editsAtDepth,
      ``ReceiverSafety.Flat.Recursive.NestedExample.stage_bounds,
      ``ReceiverSafety.Flat.Recursive.NestedExample.unequal_depths,
      ``ReceiverSafety.Flat.Recursive.NestedExample.swapKids,
      ``ReceiverSafety.Flat.Recursive.NestedExample.dropDup,
      ``ReceiverSafety.Flat.Recursive.NestedExample.dropMiddle,
      ``ReceiverSafety.Flat.Recursive.NestedExample.reject_mutations,
      ``ReceiverSafety.Flat.Recursive.ReplayJoin.split,
      ``ReceiverSafety.Flat.Recursive.ReplayJoin.join_stable,
      ``ReceiverSafety.Flat.Recursive.ReplayJoin.split_step,
      ``ReceiverSafety.Flat.Recursive.SliceExample.firstEdit,
      ``ReceiverSafety.Flat.Recursive.SliceExample.sharedEdit,
      ``ReceiverSafety.Flat.Recursive.SliceExample.lastEdit,
      ``ReceiverSafety.Flat.Recursive.SliceExample.mixed_split,
      ``ReceiverSafety.Flat.Recursive.SliceExample.padding,
      ``ReceiverSafety.Flat.Recursive.SliceExample.erase,
      ``ReceiverSafety.Flat.Recursive.SliceExample.typedOnly,
      ``ReceiverSafety.Flat.Recursive.SliceExample.empty_split,
      ``ReceiverSafety.Flat.Recursive.ReplaySegments.Chain,
      ``ReceiverSafety.Flat.Recursive.ReplaySegments.Chain.nil,
      ``ReceiverSafety.Flat.Recursive.ReplaySegments.Chain.cons,
      ``ReceiverSafety.Flat.Recursive.ReplaySegments.Chain.extend,
      ``ReceiverSafety.Flat.Recursive.ReplaySegments.Chain.compose,
      ``ReceiverSafety.Flat.Recursive.ReplaySegments.Restarts,
      ``ReceiverSafety.Flat.Recursive.ReplaySegments.restarts,
      ``ReceiverSafety.Flat.Recursive.ReplaySegments.Block,
      ``ReceiverSafety.Flat.Recursive.ReplaySegments.edits,
      ``ReceiverSafety.Flat.Recursive.ReplaySegments.segmented,
      ``ReceiverSafety.Flat.Recursive.ReplaySegments.segmented_eq,
      ``ReceiverSafety.Flat.Recursive.ReplaySegments.repeated_step,
      ``ReceiverSafety.Flat.Recursive.SliceExample.repeated_mixed,
      ``ReceiverSafety.Flat.Recursive.SliceExample.repeated_empty,
      ``LexicalGuard.Operand.translate, ``LexicalGuard.Operand.evaluate, ``LexicalGuard.comparison,
      ``LexicalGuard.shadow, ``LexicalGuard.require_scope, ``LexicalGuard.retained,
      ``LexicalGuard.accepted, ``LexicalGuard.action_accepted, ``LexicalGuard.outside_trace,
      ``LexicalGuard.pure_trace,
      ``LexicalGuard.block_boundary, ``LexicalGuard.block_arm, ``LexicalGuard.visible,
      ``LexicalGuard.failed,
      ``BlockAt.MethodSites.realize_file, ``Corresponds.local_iff, ``Corresponds.scalar_safety,
      ``LexicalGuard.compose, ``LexicalGuard.snapshot, ``LexicalGuard.block_test,
      ``LexicalGuard.checked_return, ``LexicalGuard.guard_site, ``LexicalGuard.branches,
      ``LexicalGuard.traversal, ``LexicalGuard.pure_accepted, ``LexicalGuard.restored,
      ``LexicalGuard.pure_failed,
      ``LexicalGuard.composeFrom, ``LexicalGuard.OrderedFrom.snapshot,
      ``LexicalGuard.adjusted_traversal, ``LexicalGuard.adjusted_accepted,
      ``LexicalGuard.BoundAgreement.two_steps, ``LexicalGuard.safe_pure,
      ``LexicalGuard.unsafe_pure,
      ``LexicalGuard.GuardSites.block_test,
      ``LexicalGuard.GuardSites.fits,
      ``LexicalGuard.GuardSites.block_arm,
      ``LexicalGuard.GuardSites.branches,
      ``LexicalGuard.GuardSites.location,
      ``LexicalGuard.GuardSites.ranges,
      ``LexicalGuard.GuardSites.traversal,
      ``LexicalGuard.GuardSites.accepted,
      ``LexicalGuard.GuardSites.raw,
      ``LexicalGuard.GuardSites.events,
      ``LexicalGuard.GuardSites.safe_at,
      ``LexicalGuard.GuardSites.unsafe_at,
      ``LexicalGuard.GuardSites.touching,
      ``LexicalGuard.GuardSites.overlaps,
      ``LexicalGuard.composeAt,
      ``LexicalGuard.GuardSites.block_at,
      ``LexicalGuard.ActionSites.shape,
      ``LexicalGuard.ActionSites.placed,
      ``LexicalGuard.ActionSites.Placed.room,
      ``LexicalGuard.ActionSites.Placed.ranges,
      ``LexicalGuard.ActionSites.Placed.branches,
      ``LexicalGuard.ActionSites.Placed.traversal,
      ``LexicalGuard.ActionSites.accepted,
      ``LexicalGuard.SiteAgreement.two_steps,
      ``LexicalGuard.ActionSites.raw,
      ``LexicalGuard.ActionSites.events,
      ``LexicalGuard.ActionSites.safe_at,
      ``LexicalGuard.ActionSites.unsafe_at,
      ``LexicalGuard.ActionSites.valid_pair,
      ``LexicalGuard.ActionSites.overlaps,
      ``LexicalGuard.RecordSite.room,
      ``LexicalGuard.RecordSite.Room.width,
      ``LexicalGuard.RecordSite.Room.range,
      ``LexicalGuard.RecordSite.Room.local_fit,
      ``LexicalGuard.RecordSite.Room.literal_step,
      ``LexicalGuard.RecordSite.Room.read_step,
      ``LexicalGuard.Returns.fixed,
      ``LexicalGuard.Returns.placed,
      ``LexicalGuard.Returns.Placed.room,
      ``LexicalGuard.Returns.Placed.ranges,
      ``LexicalGuard.GuardSites.block_read,
      ``LexicalGuard.checked_record,
      ``LexicalGuard.Returns.Placed.branches,
      ``LexicalGuard.Returns.Placed.traversal,
      ``LexicalGuard.Returns.accepted,
      ``LexicalGuard.Returns.raw,
      ``LexicalGuard.Returns.events,
      ``LexicalGuard.Returns.safe_at,
      ``LexicalGuard.Returns.unsafe_at,
      ``LexicalGuard.Returns.valid_pair,
      ``LexicalGuard.Returns.overlaps,
      ``LexicalGuard.Returns.enclosed,
      ``LexicalGuard.Returns.Enclosed.init_room,
      ``LexicalGuard.Returns.Enclosed.room,
      ``LexicalGuard.Returns.Enclosed.ranges,
      ``LexicalGuard.Returns.Placed.enclosed,
      ``LexicalGuard.composeChoice,
      ``LexicalGuard.Returns.Enclosed.branches,
      ``LexicalGuard.Returns.Enclosed.traversal,
      ``LexicalGuard.Returns.accepted_at,
      ``LexicalGuard.ChoiceAgreement.two_steps,
      ``LexicalGuard.Returns.raw_at,
      ``LexicalGuard.Returns.safe_choice,
      ``LexicalGuard.Returns.unsafe_choice,
      ``LexicalGuard.Returns.valid_extents,
      ``LexicalGuard.Returns.invalid_extents,
      ``BlockAt.MethodSites.CorrespondsIn.reach_body,
      ``BlockAt.MethodSites.CorrespondsIn.safety_body,
      ``LexicalGuard.Returns.body_room,
      ``LexicalGuard.Returns.Enclosed.traverse_body,
      ``LexicalGuard.Returns.accepted_body,
      ``LexicalGuard.BodyAgreement.two_steps,
      ``LexicalGuard.Returns.raw_body,
      ``LexicalGuard.Returns.safe_body,
      ``LexicalGuard.Returns.unsafe_body,
      ``LexicalGuard.Returns.valid_bodies,
      ``LexicalGuard.Returns.invalid_bodies,
      ``LexicalGuard.Returns.decl_room,
      ``LexicalGuard.Returns.Enclosed.in_standard,
      ``LexicalGuard.Returns.Within.init_room,
      ``LexicalGuard.Returns.Within.room,
      ``LexicalGuard.Returns.Within.ranges,
      ``LexicalGuard.GuardSites.block_read_in,
      ``LexicalGuard.Returns.Within.branches,
      ``LexicalGuard.Returns.Within.traverse_decl,
      ``LexicalGuard.Returns.accepted_decl,
      ``LexicalGuard.MethodAgreement.outcome,
      ``LexicalGuard.MethodAgreement.two_steps,
      ``LexicalGuard.Returns.raw_decl,
      ``LexicalGuard.Returns.safe_decl,
      ``LexicalGuard.Returns.unsafe_decl,
      ``LexicalGuard.Returns.valid_decls,
      ``LexicalGuard.Returns.invalid_decls,
      ``BlockAt.MethodSites.CorrespondsIn.reach_file,
      ``BlockAt.MethodSites.CorrespondsIn.safety_file,
      ``LexicalGuard.Returns.file_room,
      ``LexicalGuard.FileAgreement.standard,
      ``LexicalGuard.Returns.accepted_file,
      ``LexicalGuard.MethodAgreement.asFile,
      ``LexicalGuard.FileAgreement.outcome,
      ``LexicalGuard.FileAgreement.two_steps,
      ``LexicalGuard.Returns.raw_file,
      ``LexicalGuard.Returns.safe_file,
      ``LexicalGuard.Returns.unsafe_file,
      ``LexicalGuard.FileAgreement.compare,
      ``LexicalGuard.Returns.move_file_iff,
      ``LexicalGuard.Returns.valid_surround,
      ``LexicalGuard.Returns.owner_window,
      ``LexicalGuard.Returns.adjacent_overlaps,
      ``BlockAt.MethodSites.selection_threshold,
      ``BlockAt.MethodSites.placed_threshold,
      ``BlockAt.MethodSites.realize_threshold,
      ``BlockAt.MethodSites.threshold_fits,
      ``BlockAt.MethodSites.threshold_fixed,
      ``BlockAt.MethodSites.threshold_eval,
      ``BlockAt.MethodSites.CorrespondsIn.reach_threshold,
      ``BlockAt.MethodSites.CorrespondsIn.safety_threshold,
      ``LexicalGuard.Returns.threshold_room,
      ``LexicalGuard.ThresholdAgreement.two,
      ``LexicalGuard.Returns.accepted_threshold,
      ``LexicalGuard.ThresholdPath.two,
      ``LexicalGuard.ThresholdAgreement.outcome,
      ``LexicalGuard.ThresholdAgreement.two_steps,
      ``LexicalGuard.FileAgreement.asThreshold,
      ``LexicalGuard.Returns.raw_threshold,
      ``LexicalGuard.Returns.loop_threshold,
      ``LexicalGuard.Returns.cross_threshold,
      ``LexicalGuard.ThresholdAgreement.predicates,
      ``LexicalGuard.Returns.threshold_window,
      ``LexicalGuard.interval_reach,
      ``LexicalGuard.Returns.cross_rows,
      ``LexicalGuard.Returns.cross_source,
      ``LexicalGuard.Returns.cross_typed,
      ``LexicalGuard.Returns.cross_invariant,
      ``LexicalGuard.Returns.cross_failure,
      ``LexicalGuard.Returns.cross_global,
      ``LexicalGuard.Returns.guard_fits,
      ``LexicalGuard.Returns.failure_window,
      ``LexicalGuard.Returns.offset_rows,
      ``LexicalGuard.Returns.offset_end,
      ``LexicalGuard.Returns.offset_expansion,
      ``LexicalGuard.Returns.offset_source,
      ``LexicalGuard.Returns.offset_typed,
      ``LexicalGuard.Returns.offset_top,
      ``LexicalGuard.Returns.offset_invariant,
      ``LexicalGuard.Returns.offset_global,
      ``LexicalGuard.bounded_stride,
      ``LexicalGuard.Returns.adjusted_fits,
      ``LexicalGuard.Returns.adjusted_rows,
      ``LexicalGuard.Returns.adjusted_complete,
      ``LexicalGuard.Returns.adjusted_edge,
      ``LexicalGuard.Returns.adjusted_stationary,
      ``LexicalGuard.Returns.stationary_pair,
      ``LexicalGuard.Returns.adjusted_clean,
      ``LexicalGuard.Returns.adjusted_safe,
      ``LexicalGuard.Returns.adjusted_typed_edge,
      ``LexicalGuard.Returns.stationary_typed,
      ``LexicalGuard.Returns.adjusted_failure,
      ``LexicalGuard.Returns.adjusted_global,
      ``LexicalGuard.ThreeArm.valid,
      ``LexicalGuard.ThreeArm.exact_target,
      ``LexicalGuard.ThreeArm.compared,
      ``LexicalGuard.ThreeArm.refused,
      ``LexicalGuard.ThreeArm.loaded,
      ``LexicalGuard.ThreeArm.reset,
      ``LexicalGuard.ThreeArm.enabled,
      ``LexicalGuard.ThreeArm.disabled,
      ``LexicalGuard.ThreeArm.changed,
      ``LexicalGuard.ThreeArm.mutant_reaches_one,
      ``LexicalGuard.ThreeArm.reachable,
      ``LexicalGuard.ThreeArm.safe_ir,
      ``LexicalGuard.ThreeArm.checked,
      ``LexicalGuard.ThreeArm.Dump.exact_tree,
      ``LexicalGuard.ThreeArm.Dump.exact_decode,
      ``LexicalGuard.ThreeArm.Dump.loaded,
      ``LexicalGuard.ThreeArm.Dump.distinct,
      ``LexicalGuard.ThreeArm.Dump.compared,
      ``LexicalGuard.ThreeArm.Dump.refused,
      ``LexicalGuard.ThreeArm.Dump.enabled,
      ``LexicalGuard.ThreeArm.Dump.disabled,
      ``LexicalGuard.ThreeArm.Dump.changed,
      ``LexicalGuard.ThreeArm.Dump.cover,
      ``LexicalGuard.ThreeArm.Dump.both,
      ``LexicalGuard.ThreeArm.Dump.safe_ir,
      ``LexicalGuard.ThreeArm.Dump.checked,
      ``LexicalGuard.ThreeArm.Dump.recognized,
      ``LexicalGuard.Returns.bind_choice,
      ``LexicalGuard.Returns.Within.preserves_arms,
      ``LexicalGuard.ThreeArm.translate_choice,
      ``LexicalGuard.ThreeArm.File.valid,
      ``LexicalGuard.ThreeArm.File.sizes,
      ``LexicalGuard.ThreeArm.File.distinct,
      ``LexicalGuard.ThreeArm.File.traversal,
      ``LexicalGuard.ThreeArm.File.agreement,
      ``LexicalGuard.ThreeArm.File.checked,
      ``LexicalGuard.ThreeArm.File.recognized,
      ``LexicalGuard.Returns.inferred,
      ``LexicalGuard.Returns.execute_adjusted,
      ``LexicalGuard.ThreeArm.translate_adjusted,
      ``LexicalGuard.ThreeArm.File.operand_bounds,
      ``LexicalGuard.ThreeArm.File.traversal_at,
      ``LexicalGuard.ThreeArm.File.agreement_at,
      ``LexicalGuard.ThreeArm.File.window,
      ``LexicalGuard.ThreeArm.File.rows_at,
      ``LexicalGuard.ThreeArm.File.stationary_at,
      ``LexicalGuard.ThreeArm.File.classified,
      ``LexicalGuard.ThreeArm.File.two,
      ``LexicalGuard.ThreeArm.Dump.Descent.exact_program,
      ``LexicalGuard.ThreeArm.Dump.Descent.loaded,
      ``LexicalGuard.ThreeArm.Dump.Descent.pairs,
      ``LexicalGuard.ThreeArm.Dump.Descent.descent,
      ``LexicalGuard.ThreeArm.Dump.Descent.hit,
      ``LexicalGuard.ThreeArm.Dump.Descent.failed,
      ``LexicalGuard.ThreeArm.Dump.Descent.direct,
      ``LexicalGuard.ThreeArm.Dump.Descent.invariant,
      ``LexicalGuard.ThreeArm.File.descend,
      ``LexicalGuard.ThreeArm.File.underflow,
      ``LexicalGuard.ThreeArm.Dump.Unary.loaded,
      ``LexicalGuard.ThreeArm.Dump.Unary.compared,
      ``LexicalGuard.ThreeArm.Dump.Unary.stream,
      ``LexicalGuard.ThreeArm.Dump.Unary.successors,
      ``LexicalGuard.ThreeArm.Dump.Unary.permit,
      ``LexicalGuard.ThreeArm.Dump.Unary.start,
      ``LexicalGuard.ThreeArm.Dump.Unary.predicate,
      ``LexicalGuard.ThreeArm.Dump.Unary.zero,
      ``LexicalGuard.ThreeArm.Dump.Unary.invariant,
      ``LexicalGuard.ThreeArm.File.expansions,
      ``LexicalGuard.ThreeArm.File.ir_path,
      ``LexicalGuard.ThreeArm.File.classified_ir,
      ``LexicalGuard.ThreeArm.File.ir_reflect,
      ``LexicalGuard.ThreeArm.File.ir_iff,
      ``LexicalGuard.ThreeArm.File.max_excluded,
      ``LexicalGuard.ThreeArm.File.typed_iff,
      ``LexicalGuard.ThreeArm.File.reachable,
      ``LexicalGuard.ThreeArm.File.zero_boundary,
      ``LexicalGuard.ThreeArm.File.line_iff,
      ``LexicalGuard.ThreeArm.File.steps_iff,
      ``LexicalGuard.ThreeArm.File.end_iff,
      ``LexicalGuard.ThreeArm.File.finite,
      ``LexicalGuard.ThreeArm.File.failed_end,
      ``LexicalGuard.ThreeArm.File.finite_ir,
      ``LexicalGuard.ThreeArm.File.zero_escape,
      ``LexicalGuard.ThreeArm.File.named_results,
      ``LexicalGuard.ThreeArm.File.named_iff,
      ``LexicalGuard.ThreeArm.File.named_cases,
      ``LexicalGuard.ThreeArm.File.named_overlap,
      ``LexicalGuard.ThreeArm.File.local_ir,
      ``LexicalGuard.ThreeArm.File.end_replay,
      ``LexicalGuard.ThreeArm.File.first_return,
      ``LexicalGuard.ThreeArm.File.end_expansion,
      ``LexicalGuard.ThreeArm.File.fault_replay,
      ``LexicalGuard.ThreeArm.File.raw_endpoints,
      ``LexicalGuard.ThreeArm.File.fault_origin,
      ``LexicalGuard.ThreeArm.File.fault_named,
      ``LexicalGuard.ThreeArm.File.finite_fault,
      ``LexicalGuard.ThreeArm.File.fault_cases,
      ``LexicalGuard.ThreeArm.File.ir_cut,
      ``LexicalGuard.ThreeArm.File.positive_prefixes,
      ``LexicalGuard.ThreeArm.File.zero_predecessor,
      ``LexicalGuard.ThreeArm.File.prefix_iff,
      ``LexicalGuard.ThreeArm.File.fault_prefixes,
      ``LexicalGuard.ThreeArm.File.first_fault,
      ``LexicalGuard.ThreeArm.File.earliest_prefix,
      ``LexicalGuard.ThreeArm.File.earlier_safe,
      ``LexicalGuard.ThreeArm.File.first_named_state,
      ``LexicalGuard.ThreeArm.File.first_named_iff,
      ``LexicalGuard.ThreeArm.File.extract_named,
      ``LexicalGuard.ThreeArm.File.first_named,
      ``LexicalGuard.ThreeArm.File.Scan.source_hit,
      ``LexicalGuard.ThreeArm.File.Scan.ir_hit,
      ``LexicalGuard.ThreeArm.File.Scan.scan_some,
      ``LexicalGuard.ThreeArm.File.Scan.scan_none,
      ``LexicalGuard.ThreeArm.File.Scan.typed_first,
      ``LexicalGuard.ThreeArm.File.Scan.agreement,
      ``LexicalGuard.ThreeArm.File.Scan.none_on_path,
      ``LexicalGuard.ThreeArm.File.Scan.replay_reason,
      ``LexicalGuard.ThreeArm.File.Scan.earlier_local,
      ``LexicalGuard.ThreeArm.File.Scan.ordinary_first,
      ``LexicalGuard.ThreeArm.File.Scan.miss_replay,
      ``LexicalGuard.ThreeArm.File.Scan.witness,
      ``LexicalGuard.ThreeArm.File.Scan.from_replay,
      ``LexicalGuard.ThreeArm.File.Scan.least_replay,
      ``LexicalGuard.ThreeArm.File.Scan.replay_exists,
      ``LexicalGuard.ThreeArm.File.Scan.closed_iff,
      ``LexicalGuard.ThreeArm.File.Scan.closed_sound,
      ``LexicalGuard.ThreeArm.File.Scan.cover_iff,
      ``LexicalGuard.ThreeArm.File.Scan.cycle,
      ``LexicalGuard.ThreeArm.File.Scan.positive,
      ``LexicalGuard.ThreeArm.File.Scan.descent_fault,
      ``LexicalGuard.ThreeArm.File.Scan.counter_budget,
      ``LexicalGuard.ThreeArm.File.Scan.counter_sound,
      ``LexicalGuard.ThreeArm.File.Scan.exclusive,
      ``LexicalGuard.ThreeArm.checked_at,
      ``LexicalGuard.ThreeArm.Dump.checked_at,
      ``LexicalGuard.ThreeArm.Dump.recognized_at,
      ``LexicalGuard.ThreeArm.File.window_at,
      ``LexicalGuard.ThreeArm.File.signed_control,
      ``LexicalGuard.ThreeArm.File.moved_valid,
      ``LexicalGuard.ThreeArm.File.outcomes,
      ``LexicalGuard.ThreeArm.File.both_files,
      ``LexicalGuard.ThreeArm.File.Scan.alternatives] do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do throwError "{name} depends on {ax}"
    IO.println s!"{name}: {axioms.toList}"

private def checkBound (limit : Int) (name : String) (g : Graph) (n : Int) (ns : List Int) (err : Bool) (report := true) :
    IO Pipeline.Model := do
  let some src := Fragment.bounded g "demo" | throw (IO.userError s!"{name}: invalid source")
  let .ok t := accept g "demo" | throw (IO.userError s!"{name}: translation refused")
  let m := t.model.M
  let r := row "n" n
  unless decide (initial src = ([row "n" 0], false)) &&
      decide (m.evA (fun _ => none) m.init = ([.int 0], false)) && m.deadlock &&
      decide (m.cfg = Pipeline.Surface.elabCfg) do
    throw (IO.userError s!"{name}: unexpected initializer or settings")
  let a := successors src r
  let b := m.evA (targetEnv n) m.next
  unless decide (a = (ns.map (row "n"), err)) && decide (b = (ns.map TypedTLA.Val.int, err)) &&
      decide (expansion a = if err then none else some a.1) do
    throw (IO.userError s!"{name}: expected {ns}, error={err}, source={repr a}, typed={repr b}")
  unless predicate src.layout src.constraint r == some true &&
      predicate src.layout src.invariant r == some (decide (n < limit)) &&
      decide (m.constraints.map (m.ev (targetEnv n)) = [.ok (.bool true)]) &&
      decide (m.invs.map (m.ev (targetEnv n)) = [.ok (.bool (decide (n < limit)))]) do
    throw (IO.userError s!"{name}: unexpected predicates")
  if report then IO.println s!"{name} n={n} -> {ns}, error={err}"
  return m

private def check (name : String) (g : Graph) (n : Int) (ns : List Int) (err : Bool) (report := true) :
    IO Pipeline.Model :=
  checkBound 2 name g n ns err report

/-- Compare both fuel axes separately with the retained model. The low
bounds are sufficient for each example, with no minimality claim. -/
private def checkBudget (label : String) (g : Graph) (es : List SExpr)
    (keys : Fragment.TypeWrites) (depth fuel : Nat) (n : Int) (ns : List Int) (err : Bool) :
    IO Pipeline.Model := do
  let m ← check label g n ns err
  let some src := Fragment.bounded g "demo" | throw (IO.userError s!"{label}: invalid request")
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError s!"{label}: checker refused")
  let some (.def_ id) := st.stateTy | throw (IO.userError s!"{label}: missing state type")
  let cx := Fragment.Capture.stepCx st
  for (p,mark) in keys do
    unless cx.tyAtRec cx.unit p == some (mark.ty id) do
      throw (IO.userError s!"{label}: wrong recorded type at {p.lo}")
  for d in [depth,depth+1,16] do
    unless decide (execute src.layout d (receiver "n" n) [] (choice es) = (ns.map (row "n"),err)) do
      throw (IO.userError s!"{label}: source depth {d}")
  for k in [fuel,fuel+1,1000] do
    let .ok a := blockTr Γ cx k [] (choice es)
      | throw (IO.userError s!"{label}: translation refused at {k}")
    unless decide (TypedTLA.evalActionM Pipeline.Surface.elabCfg (targetEnv n) a.a =
        m.evA (targetEnv n) m.next) do
      throw (IO.userError s!"{label}: translated result at {k}")
  return m

open ReceiverSafety.Flat.Recursive in
private def budgetConsumers : IO Unit := do
  -- The same duplicate siblings survive a masked child and either overflow.
  let hi := SpockIR.i64max
  let guardGraph := graph [] (choice ChoiceOutcomes.liftSteps)
  let childGraph := graph [] (choice ChoiceOutcomes.sampleArms)
  let _ ← check "forest active" guardGraph (-1) [1,7,7] false (report := false)
  let _ ← check "forest masked" guardGraph (hi-1) [7,7] false (report := false)
  let _ ← check "forest guard overflow" guardGraph hi [7,7] true (report := false)
  let _ ← check "forest child overflow" childGraph (hi-1) [7,7] true (report := false)
  let _ ← check "forest strict boundary" childGraph hi [7,7] false (report := false)
  let _ ← check "forest ordered" childGraph 0 [2,7,7] false (report := false)
  let lo := SpockIR.i64min
  let runNested := checkBudget "budget nested" NestedExample.request NestedExample.steps
    NestedExample.Budget.keys 7 19
  let _ ← runNested (lo+1) [lo,lo] true
  let _ ← runNested (-1) [-2,-3,-2] false
  let _ ← runNested 0 [] false
  let _ ← runNested SpockIR.i64max [] true
  let runFlat := checkBudget "budget flat" FlatBudget.request FlatBudget.steps FlatBudget.keys 5 14
  let _ ← runFlat 0 [7,-2,2,7,-1] false
  let m ← runFlat (lo+1) [7,2,7,lo] true
  let .any arms := m.next | throw (IO.userError "budget flat: missing arms")
  let env := targetEnv (lo+1)
  let bad := TypedTLA.evalActionsM m.cfg env ((arms.drop 1).take 1)
  let changed := m.evA env (FlatBudget.mutant arms)
  unless arms.length == 5 && decide (bad = ([],true)) &&
      decide (changed = ([.int 7,.int 2,.int 7,.int lo],false)) do
    throw (IO.userError "budget flat: failed to isolate the lost error")
  IO.println "budget flat mutant kept ordered rows and lost only the error"

/-- Change exactly the operator on the accepted next action. Refuse a
missing mutation site or a control where the new action merely errors. -/
private def mutation : IO Unit := do
  for (n,ns) in [((-1 : Int), [1]), (0, []), (1, [])] do
    let m ← check "strict" (guarded strict) n ns false
    let .req (.lt l r) body := m.next | throw (IO.userError "strict guard not found")
    let mutant := TypedTLA.Action.req (.le l r) body
    let changed := m.evA (targetEnv n) mutant
    unless decide (changed = (if n == 0 then [.int 1] else ns.map TypedTLA.Val.int, false)) do
      throw (IO.userError s!"wrong non-strict result at {n}: {repr changed}")
  IO.println "mutant admitted exactly the additional boundary transition 0 -> 1 on these inputs"

/-- Corrupt one read of the real final state, then change only the
comparison in the uncorrupted model. Check both overflow sites. -/
private def chainMutations : IO Unit := do
  let g := guarded chainGuard
  let some src := Fragment.bounded g "demo" | throw (IO.userError "invalid chain")
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "chain refused")
  let .ok t := trFull st | throw (IO.userError "chain translation failed")
  let bad := { st with tyAt := st.tyAt.insert (0,128,132) .int }
  let some (.int) := (Fragment.Capture.stepCx bad).tyAtRec 0 ⟨128,132⟩
    | throw (IO.userError "receiver mutation masked")
  let .error _ := trFull bad | throw (IO.userError "wrong receiver accepted")
  let m := t.model.M
  let .req (.lt l r) body := m.next | throw (IO.userError "chain comparison missing")
  let mutant := TypedTLA.Action.req (.le l r) body
  for n in [(-3 : Int), -2, 9223372036854775806, 9223372036854775807] do
    let (ns,err) := chainOutcome n
    let expected := (ns.map TypedTLA.Val.int,err)
    let changed := if n == -2 then ([TypedTLA.Val.int 1],false) else expected
    unless decide (successors src (row "n" n) = (ns.map (row "n"),err)) &&
        decide (m.evA (targetEnv n) m.next = expected) &&
        decide (m.evA (targetEnv n) mutant = changed) do
      throw (IO.userError s!"unexpected chain result at {n}")

/-- Removing the outer binding loses a strict error. Removing the inner
one exposes the old value. Also corrupt the actual local resolution. -/
private def letMutations : IO Unit := do
  let max : Int := 9223372036854775807
  for n in [7, max-2, max-1, max] do
    let err := decide (max-2 < n)
    for shadow in [false,true] do
      let ns := if err then [] else [if shadow then 2 else n+2]
      let _ ← check "strict binding" (letGraph shadow) n ns err (report := false)
    let ns := if err then [1,2,1] else [2,1,2,1]
    let _ ← check "let siblings" (graph [] letChoice) n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run (letGraph true) "demo"
    | throw (IO.userError "let checker refused")
  let some (.local_ "x") := (Fragment.Capture.stepCx st).resAtRec 0 ⟨175,176⟩
    | throw (IO.userError "missing x resolution")
  let bad := { st with resAt := st.resAt.insert (0,175,176) (.local_ "missing") }
  let some (.local_ "missing") := (Fragment.Capture.stepCx bad).resAtRec 0 ⟨175,176⟩
    | throw (IO.userError "local mutation masked")
  let .error _ := trFull bad | throw (IO.userError "unbound name translated")
  let .ok t := trFull st | throw (IO.userError "let translation failed")
  let m := t.model.M
  let .letAct x outer (.letAct y inner body) := m.next
    | throw (IO.userError "missing nested lets")
  unless x == y && decide (m.evA (targetEnv 7) (.letAct x outer body) = ([.int 9],false)) &&
      decide (m.evA (targetEnv max) (.letAct y inner body) = ([.int 2],false)) do
    throw (IO.userError "failed to distinguish shadowing or strict evaluation")

/-- Read x before shadowing, return its replacement, and keep later
siblings even on the first input where only the replacement overflows. -/
private def rebindMutations : IO Unit := do
  let max : Int := 9223372036854775807
  let g := graph (rebind 1) useX
  let alts := graph [] (withSiblings (rebind 1))
  for n in [7,max-3,max-2,max-1,max] do
    let err := decide (max-3 < n)
    let ns := if err then [] else [n+3]
    let _ ← check "rebind" g n ns err (report := false)
    let _ ← check "rebind siblings" alts n (ns ++ [1,2,1]) err (report := false)
  let _ ← check "add zero" (graph (rebind 0) useX) (max-2) [max] false (report := false)
  for input in [g,alts] do
    let .ok st := Pipeline.Surface.Front.run input "demo" | throw (IO.userError "rebind refused")
    for lo in [153,175] do
      let some (.local_ "x") := (Fragment.Capture.stepCx st).resAtRec 0 ⟨lo,lo+1⟩
        | throw (IO.userError s!"missing local x at {lo}")
      let bad := { st with resAt := st.resAt.erase (0,lo,lo+1) }
      let none := (Fragment.Capture.stepCx bad).resAtRec 0 ⟨lo,lo+1⟩
        | throw (IO.userError s!"erasure masked at {lo}")
      let .error _ := trFull bad | throw (IO.userError s!"translated without resolution at {lo}")
  let .ok t := accept g "demo" | throw (IO.userError "rebind translation refused")
  let m := t.model.M
  let .letAct x outer (.letAct y inner tail) := m.next
    | throw (IO.userError "missing rebind")
  let stale := TypedTLA.Action.letAct x outer tail
  let unbound := TypedTLA.Action.letAct y inner tail
  unless decide (m.evA (targetEnv 7) stale = ([.int 9],false)) &&
      decide (m.evA (targetEnv (max-2)) stale = ([.int max],false)) &&
      decide (m.evA (targetEnv 7) unbound = ([],true)) do
    throw (IO.userError "failed to distinguish the two scopes of x")

/-- Change a resolution to another visible name. Translation still
succeeds except at the initializer of y, where y is not yet in scope. -/
private def localMutations : IO Unit := do
  let max : Int := 9223372036854775807
  let edge := max / 2 - 2
  let low := (-max-1) / 2 - 2
  for add in [true,false] do
    let ss := localBlock add 1
    let single := graph ss useX
    for (g,tail) in [(single,[]),(graph [] (withSiblings ss),[1,2,1])] do
      for n in [7,edge,edge+1,max-3,max-2,max-1,max,low,low-1,-max-1] do
        let err := if add then decide (n > edge ∨ n < low) else decide (n > max-3)
        let ns := if err then [] else [if add then 2*n+5 else -1]
        let _ ← check "visible locals" g n (ns ++ tail) err (report := false)
      let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "locals refused")
      let mutations := [(163,"x","y",if add then 20 else 0),
        (165,"y","x",if add then 18 else 0),(175,"x","y",10)]
      for (lo,expected,other,wrong) in (153,"x","y",0) :: mutations do
        let site := Span.mk lo (lo+1)
        let some (.local_ x) := (Fragment.Capture.stepCx st).resAtRec 0 site
          | throw (IO.userError s!"missing local at {lo}")
        unless x == expected do throw (IO.userError s!"wrong local at {lo}")
        let erased := {st with resAt := st.resAt.erase (0,lo,lo+1)}
        let none := (Fragment.Capture.stepCx erased).resAtRec 0 site
          | throw (IO.userError s!"erasure masked at {lo}")
        let .error _ := trFull erased | throw (IO.userError s!"missing resolution accepted at {lo}")
        let bad := {st with resAt := st.resAt.insert (0,lo,lo+1) (.local_ other)}
        let some (.local_ y) := (Fragment.Capture.stepCx bad).resAtRec 0 site
          | throw (IO.userError s!"mutation lost at {lo}")
        unless y == other do throw (IO.userError s!"mutation masked at {lo}")
        if lo == 153 then
          let .error _ := trFull bad | throw (IO.userError "initializer saw its own y")
        else
          let .ok u := trFull bad | throw (IO.userError s!"visible {other} refused at {lo}")
          let m := u.model.M
          unless decide (m.evA (targetEnv 7) m.next = ((wrong :: tail).map TypedTLA.Val.int,false)) do
            throw (IO.userError s!"wrong-binding control failed at {lo}")
    let .ok t := accept single "demo" | throw (IO.userError "locals translation refused")
    let m := t.model.M
    let .letAct x first (.letAct y second (.letAct _ _ body)) := m.next
      | throw (IO.userError "missing third binding")
    let stale := TypedTLA.Action.letAct x first (.letAct y second body)
    unless decide (m.evA (targetEnv 7) stale = ([.int 9],false)) &&
        decide (m.evA (targetEnv (edge+1)) stale = ([.int (edge+3)],false)) do
      throw (IO.userError "failed to expose the previous x")

/-- Reuse the earlier x - y tree in the variable initializer slot. -/
example {src : Fragment.Source}
    (v : Fragment.Valid (graph (nestedBlock 1 (localPair false)) useX) "demo" src) :
    Resolved (graph (nestedBlock 1 (localPair false)) useX) src localWrites localNames := by
  let x : Fragment.LocalRef := ⟨Fragment.Witness.ident "x" 163,⟨163,164⟩,⟨163,164⟩⟩
  let y : Fragment.LocalRef := ⟨Fragment.Witness.ident "y" 165,⟨165,166⟩,⟨165,166⟩⟩
  have loc : Fragment.Syntax.Located ⟨162,168⟩ (localPair false) :=
    ⟨2,⟨163,166⟩,rfl,by unfold Fragment.Syntax.Inside; decide⟩
  exact nested_accepted (.pair _ (.inr rfl) rfl (.use x) (.use y)) loc v

private def nestedMutations : IO Unit := do
  let max : Int := 9223372036854775807
  let min := -max-1
  let edge := max / 2 - 2
  let low := min / 2 - 2
  let single := graph (nestedBlock 1 nested) useX
  for (g,tail) in [(single,[]),(graph [] (withSiblings (nestedBlock 1 nested)),[1,2,1])] do
    for n in [7,edge,edge+1,max-2,max-1,max,low,low-1,min] do
      let err := decide (n > edge ∨ n < low)
      let ns := if err then [] else [n+3]
      let _ ← check "nested" g n (ns ++ tail) err (report := false)
    let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "nested refused")
    let cx := Fragment.Capture.stepCx st
    let none := cx.tyAtRec 0 ⟨163,166⟩ | throw (IO.userError "unexpected flattened sum")
    let some .int := cx.tyAtRec 0 ⟨166,168⟩ | throw (IO.userError "missing subtraction")
    let some (.local_ "y") := cx.resAtRec 0 ⟨167,168⟩ | throw (IO.userError "missing second y")
    let erased := {st with resAt := st.resAt.erase (0,167,168)}
    let .error _ := trFull erased | throw (IO.userError "missing second y accepted")
    let bad := {st with resAt := st.resAt.insert (0,167,168) (.local_ "x")}
    let .ok u := trFull bad | throw (IO.userError "old x refused")
    let m := u.model.M
    unless decide (m.evA (targetEnv 7) m.next = ((11 :: tail).map TypedTLA.Val.int,false)) do
      throw (IO.userError "second y mutation did not change result")
  -- x = 0, so x + y fits even when 1 - y fails.
  for (q,err) in [(min,true),(min+1,true),(min+2,false)] do
    let g := graph [] (withSiblings (nestedBlock q nested))
    let _ ← check "right overflow" g (-2) (if err then [1,2,1] else [1,1,2,1]) err (report := false)
  let minus := Expr.mk (.binary .sub (Fragment.Witness.ref "x" 163)
    (.mk (.unary .neg (.mk (.int 1) ⟨167,168⟩)) ⟨166,168⟩)) ⟨163,168⟩
  let _ ← check "negative literal" (graph (nestedBlock 2 minus) useX) 7 [10] false (report := false)
  let _ ← check "reuse pair" (graph (nestedBlock 1 (localPair false)) useX) 7 [-1] false (report := false)
  let .ok t := accept single "demo" | throw (IO.userError "nested translation refused")
  let m := t.model.M
  let .letAct x first (.letAct y second (.letAct z _ body)) := m.next
    | throw (IO.userError "missing shadowing initializer")
  let reduced := TypedTLA.Action.letAct x first
    (.letAct y second (.letAct z (.add (.var x) (.intLit 1)) body))
  unless decide (m.evA (targetEnv edge) reduced = ([.int (edge+3)],false)) &&
      decide (m.evA (targetEnv (edge+1)) reduced = ([.int (edge+4)],false)) do
    throw (IO.userError "cancellation failed to expose intermediate overflow")

private def localReads (st : Check.St) (sites : List (Nat × String)) : IO Unit := do
  for (lo,name) in sites do
    let some (.local_ actual) := (Fragment.Capture.stepCx st).resAtRec 0 ⟨lo,lo+name.utf8ByteSize⟩
      | throw (IO.userError s!"missing series resolution at {lo}")
    unless actual == name do throw (IO.userError s!"wrong series resolution at {lo}")
    let erased := {st with resAt := st.resAt.erase (0,lo,lo+name.utf8ByteSize)}
    let .error _ := trFull erased | throw (IO.userError s!"erased read accepted at {lo}")

private def seriesReads (st : Check.St) (extra : List (Nat × String)) : IO Unit := do
  localReads st ([(145,"x"),(152,"y"),(155,"x"),(159,"z"),(163,"x"),(175,"x")] ++ extra)

/-- Compare every prefix, then corrupt one final recording at a time.
The alias z captures y before either x or y is replaced. -/
private def seriesMutations : IO Unit := do
  let edge : Int := 4611686018427387901
  let max : Int := 9223372036854775807
  let low : Int := -4611686018427387906  -- smallest n with 2*n+5 in range
  for (i,limit) in [(0,max-2),(1,max-3),(2,max-3),(3,edge),(4,edge-1)] do
    let single := graph (firstLet :: updates.take i) useX
    let prior := [(single,([] : List Int)),(prefixChoice i,[1,2,1])]
    for n in [-max-1,low-1,low,7,edge-1,edge,edge+1,max-3,max-2,max-1,max] do
      let err := decide (n > limit ∨ (3 ≤ i ∧ n < low))
      let values := if err then [] else [if i < 3 then n+2 else 2*n+5]
      let outer := if n > max-2 then [] else [n+2]
      let _ ← check "nested lexical scope" (lexicalGraph (updates.take i)) n
        (values ++ outer) err (report := false)
      for (g,tail) in prior do
        let _ ← check "sequential lets" g n (values ++ tail) err (report := false)
    if i != 4 then continue
    for (g,tail) in prior do
      let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "series refused")
      seriesReads st []
      for (lo,name,n,expected) in [(152,"x",7,18),(159,"x",7,18),(175,"y",7,20),
          (163,"z",edge,max)] do
        let changed := {st with resAt := st.resAt.insert (0,lo,lo+1) (.local_ name)}
        let .ok u := trFull changed | throw (IO.userError s!"visible name refused at {lo}")
        let m := u.model.M
        unless decide (m.evA (targetEnv n) m.next = ((expected :: tail).map TypedTLA.Val.int,false)) do
          throw (IO.userError s!"failed to discriminate wrong read at {lo}")

/-- The sibling reads x outside the nested block even when the block fails.
Moving that sibling inside the nested lets leaks the replacement and makes
the sibling depend on the success of the unused final initializer. -/
private def lexicalMutations : IO Unit := do
  let edge : Int := 4611686018427387901
  let .ok st := Pipeline.Surface.Front.run (lexicalGraph updates) "demo"
    | throw (IO.userError "lexical checker refused")
  seriesReads st [(192,"x")]
  let bad := {st with resAt := st.resAt.insert (0,192,193) (.local_ "y")}
  let some (.local_ "y") := (Fragment.Capture.stepCx bad).resAtRec 0 ⟨192,193⟩
    | throw (IO.userError "sibling mutation masked")
  let .error _ := trFull bad | throw (IO.userError "inner y visible in sibling")
  let .ok t := trFull st | throw (IO.userError "lexical translation refused")
  let m := t.model.M
  let .letAct x a (.any [.letAct y b (.letAct z c (.letAct u d (.letAct v e body))),sibling]) :=
    m.next | throw (IO.userError "expected two lexical alternatives")
  let leaked := TypedTLA.Action.letAct x a
    (.letAct y b (.letAct z c (.letAct u d (.letAct v e (.any [body,sibling])))))
  unless decide (m.evA (targetEnv 7) leaked = ([.int 19,.int 19],false)) &&
      decide (m.evA (targetEnv edge) leaked = ([],true)) do
    throw (IO.userError "scope leak mutation failed to change the sibling")

/-- Vary depth, exercise each failure point, and move the middle sibling
inside the second shift. It then sees the wrong x or disappears on error. -/
private def levelMutations : IO Unit := do
  let max : Int := 9223372036854775807
  let g := Levels.model [1,2] Levels.bottom
  for (qs,ns) in [([], [13,9]),([1],[14,10,9]),([0,0],[13,9,9,9])] do
    let _ ← check "level count" (Levels.model qs Levels.bottom) 7 ns false (report := false)
  for (n,ns,err) in [(7,[16,12,10,9],false),(max-9,[max,max-4,max-6,max-7],false),
      (max-5,[max,max-2,max-3],true),(max-3,[max,max-1],true),(max-2,[max],true),
      (max,[],true)] do
    let _ ← check "nested choices" g n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "nested checker refused")
  localReads st ([144,148,158,175,192,208,224].map fun lo => (lo,"x"))
  let .ok t := trFull st | throw (IO.userError "nested choices refused")
  let m := t.model.M
  let .letAct x a (.any [.letAct y b (.any [.letAct z c body,middle]),outer]) := m.next
    | throw (IO.userError "expected nested alternatives")
  let leaked := TypedTLA.Action.letAct x a
    (.any [.letAct y b (.letAct z c (.any [body,middle])),outer])
  unless decide (m.evA (targetEnv 7) leaked = ([.int 16,.int 12,.int 12,.int 9],false)) &&
      decide (m.evA (targetEnv (max-3)) leaked = ([.int (max-1)],true)) do
    throw (IO.userError "middle sibling leak was not detected")

/-- Compare mixed shapes at both arithmetic boundaries, with an overflow
before and after a successful sibling. The second x must start afresh. -/
private def choiceListMutations : IO Unit := do
  let max : Int := 9223372036854775807
  let min := -max-1
  let g := ChoiceList.model ChoiceList.sample
  for (n,ns,err) in [(7,[13,9,5,9],false),(min,[min+6,min+2,9],true),
      (min+2,[min+8,min+4,min,9],false),(max-6,[max,max-4,max-8,9],false),
      (max-2,[max,max-4,9],true),(max,[],true)] do
    let _ ← check "mixed arms" g n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "mixed arms refused")
  localReads st ([158,175,189,195,208].map fun lo => (lo,"x"))
  let .ok t := trFull st | throw (IO.userError "mixed arms translation refused")
  let m := t.model.M
  let .letAct x a (.any [.letAct y b first,outer,third,last]) := m.next
    | throw (IO.userError "expected four mixed alternatives")
  let leaked := TypedTLA.Action.letAct x a (.letAct y b (.any [first,outer,third,last]))
  unless decide (m.evA (targetEnv 7) leaked = ([.int 13,.int 13,.int 9,.int 9],false)) &&
      decide (m.evA (targetEnv (max-2)) leaked = ([],true)) do
    throw (IO.userError "first binding leak did not change siblings")
  -- A nested choice, a checked (x+1)-1, and an independent read.
  let plus := Expr.mk (.binary .add (Fragment.Witness.ref "x" 199)
    (.mk (.int 1) ⟨201,202⟩)) ⟨199,202⟩
  let cancel := Expr.mk (.binary .sub plus (.mk (.int 1) ⟨203,204⟩)) ⟨199,204⟩
  let nested := ChoiceList.model [ChoiceList.blockAt ⟨143,197⟩ (Levels.body 143 Levels.bottom [1]),
    ChoiceList.compute 198 205 cancel,readX 218]
  for (n,ns,err) in [(7,[14,10,9,9],false),(max-3,[max,max-1,max-1],true),
      (max-2,[max],true)] do
    let _ ← check "nested siblings" nested n ns err (report := false)
  let _ ← check "one arm" (ChoiceList.model [readX 143]) 7 [9] false (report := false)
  let eight := ChoiceList.model [readX 143,result 153 1,readX 163,result 173 2,
    readX 183,result 193 3,readX 203,result 213 1]
  let _ ← check "eight arms" eight 7 [9,1,9,2,9,3,9,1] false (report := false)

/-- The first shadow must not leak into the nested choice, and failure
inside it must leave earlier and later siblings in their original order. -/
private def placementMutations : IO Unit := do
  let max : Int := 9223372036854775807
  let g := ChoiceList.model ChoiceList.second
  let some src := Fragment.bounded g "demo" | throw (IO.userError "second arm invalid")
  unless src.size.depth == 16 do throw (IO.userError "expected full-depth second arm")
  for (n,ns,err) in [(7,[12,16,12,10,9],false),(max-9,[12,max,max-4,max-6,max-7],false),
      (max-5,[12,max,max-2,max-3],true),(max-3,[12,max,max-1],true),
      (max-2,[12,max],true),(max,[],true)] do
    let _ ← check "second arm" g n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "second arm refused")
  localReads st ([153,158,162,166,175,192,208,221].map fun lo => (lo,"x"))
  let .ok t := trFull st | throw (IO.userError "second arm translation refused")
  let m := t.model.M
  let .letAct x a (.any [.letAct y b first,middle,last]) := m.next
    | throw (IO.userError "expected a shadow before the nested arm")
  let leaked := TypedTLA.Action.letAct x a (.any [.letAct y b (.any [first,middle]),last])
  unless decide (m.evA (targetEnv 7) leaked = ([.int 12,.int 19,.int 15,.int 13,.int 9],false)) &&
      decide (m.evA (targetEnv (max-2)) leaked =
        ([.int 12,.int 19,.int 15,.int 13,.int max],false)) do
    throw (IO.userError "leaked first binding did not mask the nested overflow")
  -- An earlier failure also leaves the nested arm enabled.
  let early := ChoiceList.compute 143 146 (Levels.shift 143 9)
  let _ ← check "earlier overflow" (ChoiceList.model (early :: ChoiceList.second.tail))
    (max-9) [max,max-4,max-6,max-7] true (report := false)
  let third := ChoiceList.model ChoiceList.third
  let _ ← check "third arm" third 7 [9,9,13,9] false (report := false)
  let _ ← check "third arm overflow" third (max-2) [max,max,max] true (report := false)
  let .ok later := Pipeline.Surface.Front.run third "demo" | throw (IO.userError "third arm refused")
  localReads later ([150,160,166,175,189].map fun lo => (lo,"x"))
  -- At 164 one shift ends exactly at the final return. A second shift
  -- or a fourth arm position runs out of span space before depth runs out.
  let edge := ChoiceList.model [readX 143,readX 153,ChoiceList.nestedAt 164 [] [1],readX 198]
  let _ ← check "last shift" edge 7 [9,9,10,10,9] false (report := false)
  for es in [[readX 143,readX 153,ChoiceList.nestedAt 163 [] [1,2],readX 214],
      [readX 143,readX 153,readX 163,ChoiceList.nestedAt 173 [] []]] do
    let bad := ChoiceList.model es
    let some raw := Fragment.read bad "demo" | throw (IO.userError "expected readable span control")
    unless raw.size.depth ≤ 16 && raw.size.nodes ≤ 256 && !Fragment.wellFormed bad &&
        (Fragment.bounded bad "demo").isNone do
      throw (IO.userError "expected isolated span rejection")

private def guardedReadMutations : IO Unit := do
  let max : Int := 9223372036854775807
  let g := ChoiceList.model ChoiceList.guardedSiblings
  for (n,ns,err) in [(6,[12,8,8,12],false),(7,[12,9,12],false),
      (max-3,[12,max-1,12],false),(max-2,[12,max,12],true),(max-1,[],true)] do
    let _ ← check "guarded read" g n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "guarded read refused")
  localReads st ([153,160,177,189].map fun lo => (lo,"x"))
  let .ok t := trFull st | throw (IO.userError "guarded read translation refused")
  let m := t.model.M
  let .letAct x a (.any [.letAct y b first,.req (.lt l r) ret,next,last]) := m.next
    | throw (IO.userError "missing guarded sibling")
  let inclusive := TypedTLA.Action.letAct x a (.any [.letAct y b first,.req (.le l r) ret,next,last])
  unless decide (m.evA (targetEnv 7) inclusive = ([.int 12,.int 9,.int 9,.int 12],false)) do
    throw (IO.userError "inclusive guard did not duplicate the boundary result")
  -- Extend the shadow across the guard alone. It disables a true arm
  -- and masks overflow without changing the surviving siblings.
  let leaked := TypedTLA.Action.letAct x a (.any [.letAct y b (.any [first,.req (.lt l r) ret]),next,last])
  unless decide (m.evA (targetEnv 6) leaked = ([.int 12,.int 8,.int 12],false)) &&
      decide (m.evA (targetEnv (max-2)) leaked = ([.int 12,.int max,.int 12],false)) do
    throw (IO.userError "leaked shadow failed to distinguish guard success and error")
  -- Both sides resolve x. At max-3 only the right operand overflows.
  let both := ChoiceList.guardedRead 158 170
    (.mk (.binary .lt (Levels.shift 159 1) (Levels.shift 163 2)) ⟨160,166⟩)
  let pair := ChoiceList.model [both,readX 182]
  for (n,ns,err) in [(max-4,[max-2,max-2],false),(max-3,[max-1],true),(max-2,[max],true)] do
    let _ ← check "two guard reads" pair n ns err (report := false)
  let .ok two := Pipeline.Surface.Front.run pair "demo" | throw (IO.userError "two reads refused")
  localReads two ([160,164,177,189].map fun lo => (lo,"x"))

private def suffixMutations : IO Unit := do
  let max : Int := 9223372036854775807
  let g := ChoiceList.model ChoiceList.suffixSiblings
  for (n,ns,err) in [(7,[15,9,15],false),(8,[15,15,10,15],false),
      (max-7,[15,max,max-5,15],false),(max-6,[15,max-4,15],true),
      (max-3,[15,max-1,15],true),(max-2,[15,max,15],true),(max-1,[],true)] do
    let _ ← check "guarded suffix" g n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "guarded suffix refused")
  localReads st ([157,162,166,175,189].map fun lo => (lo,"x"))
  let .ok t := trFull st | throw (IO.userError "guarded suffix translation refused")
  let m := t.model.M
  let .letAct x a (.any [first,.req cond (.letAct y b (.letAct z c ret)),next,last]) := m.next
    | throw (IO.userError "missing guarded bindings")
  let leaked := TypedTLA.Action.letAct x a
    (.any [first,.req cond (.letAct y b (.letAct z c (.any [ret,next]))),last])
  unless decide (m.evA (targetEnv 8) leaked = ([.int 15,.int 15,.int 15,.int 15],false)) do
    throw (IO.userError "sibling failed to distinguish a leaked shadow")
  let stale := TypedTLA.Action.letAct x a (.any [first,.req cond (.letAct y b ret),next,last])
  unless decide (m.evA (targetEnv 8) stale = ([.int 15,.int 11,.int 10,.int 15],false)) &&
      decide (m.evA (targetEnv (max-3)) stale = ([.int 15,.int max,.int (max-1),.int 15],false)) do
    throw (IO.userError "skipping the last binding did not expose stale x and a lost error")
  let empty := ChoiceList.guardedSeries 154 ⟨154,160⟩ ChoiceList.suffixGuard []
  let _ ← check "empty guarded suffix" (ChoiceList.model [empty,readX 182]) 8 [10,10] false
    (report := false)
  -- With x positive, adding MAX would overflow. Only the true guard reaches it.
  let risky := ChoiceList.guardedSeries 154 ⟨154,160⟩ ChoiceList.suffixGuard [Levels.shadow 165 max]
  let pair := ChoiceList.model [risky,readX 182]
  let _ ← check "skipped suffix overflow" pair 7 [9] false (report := false)
  let _ ← check "enabled suffix overflow" pair 8 [10] true (report := false)

private def prefixMutations : IO Unit := do
  let max : Int := 9223372036854775807
  let g := ChoiceList.model ChoiceList.preSiblings
  for (n,ns,err) in [(5,[14,7,14],false),(6,[14,14,8,14],false),
      (max-8,[14,max,max-6,14],false),(max-7,[14,max-5,14],true),
      (max-4,[14,max-2,14],true),(max-3,[14,max-1,14],true),(max-1,[],true)] do
    let _ ← check "lexical prefix" g n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "prefix refused")
  localReads st [(158,"x"),(160,"y"),(161,"x"),(166,"x"),(175,"x"),(189,"x")]
  let .ok t := trFull st | throw (IO.userError "prefix translation refused")
  let m := t.model.M
  let .letAct x a (.any [first,.letAct y b (.letAct z c (.req (.lt l r) (.letAct w d ret))),
      next,last]) := m.next | throw (IO.userError "missing bindings around guard")
  let early := TypedTLA.Action.letAct x a
    (.any [first,.letAct y b (.req (.lt l r) (.letAct z c (.letAct w d ret))),next,last])
  unless decide (m.evA (targetEnv 6) early = ([.int 14,.int 8,.int 14],false)) do
    throw (IO.userError "guard failed to distinguish the pre-shadow value")
  let leaked := TypedTLA.Action.letAct x a (.any [first,
    .letAct y b (.letAct z c (.req (.lt l r) (.letAct w d (.any [ret,next])))),last])
  unless decide (m.evA (targetEnv 6) leaked = ([.int 14,.int 14,.int 14,.int 14],false)) &&
      decide (m.evA (targetEnv (max-4)) leaked = ([.int 14,.int 14],true)) do
    throw (IO.userError "leaked scope did not change the sibling on success and failure")
  -- A false guard skips the overflow in the suffix. It cannot skip a failing prefix.
  let risk := ChoiceList.blockAt ⟨154,181⟩ (ChoiceList.preBody.take 3 ++ [Levels.shadow 165 max],useX)
  let pair := ChoiceList.model [risk,readX 182]
  let _ ← check "disabled shadow" pair 5 [7] false (report := false)
  let _ ← check "enabled shadow" pair 6 [8] true (report := false)
  -- Compute y = x + 3 from the incoming value before
  -- x is shadowed. The comparison is now at equality.
  let captured := setInt "y" 154 157 (Levels.shift 154 3) :: ChoiceList.preBody.tail
  let alias := ChoiceList.model [ChoiceList.blockAt ⟨154,181⟩ (captured,useX),readX 182]
  let _ ← check "earlier x captured" alias 6 [8] false (report := false)
  let _ ← check "first prefix overflow" alias (max-4) [max-2] true (report := false)
  let missing := ChoiceList.model [ChoiceList.blockAt ⟨154,181⟩ (ChoiceList.preBody.tail,useX)]
  unless Fragment.wellFormed missing && (Fragment.read missing "demo").isNone do
    throw (IO.userError "guard must not resolve y without its prefix")

private def interleavedMutations : IO Unit := do
  let max : Int := 9223372036854775807
  let g := ChoiceList.model ChoiceList.interleavedSiblings
  for (n,ns,err) in [(0,[14,max,2,14],false),(1,[14,3,14],true),(2,[14,4,14],false),
      (max-2,[14,max,14],false),(max-1,[],true)] do
    let _ ← check "interleaved guards" g n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "interleaved guards refused")
  localReads st [(155,"x"),(156,"y"),(159,"x"),(161,"x"),(166,"x"),(175,"x"),(189,"x")]
  let .ok t := trFull st | throw (IO.userError "interleaved translation refused")
  let m := t.model.M
  let .letAct x a (.any [first,.letAct y b (.req outer (.letAct z c (.req inner tail))),
      next,last]) := m.next | throw (IO.userError "missing interleaved guards")
  -- Both reorderings keep the same siblings and change only the error bit.
  let earlyGuard := TypedTLA.Action.letAct x a (.any [first,
    .letAct y b (.req outer (.req inner (.letAct z c tail))),next,last])
  unless decide (m.evA (targetEnv 2) earlyGuard = ([.int 14,.int 4,.int 14],true)) do
    throw (IO.userError "second guard failed to distinguish the pre-shadow x")
  let earlyBind := TypedTLA.Action.letAct x a (.any [first,
    .letAct y b (.letAct z c (.req outer (.req inner tail))),next,last])
  unless decide (m.evA (targetEnv (max-2)) earlyBind = ([.int 14,.int max,.int 14],true)) do
    throw (IO.userError "first guard failed to suppress the overflowing binding")
  -- Adjacent guards, with no bindings after the final comparison at 168.
  let risky : SStmt := .require (.mk (.binary .lt (Levels.shift 163 max)
    (.mk (.int 5) ⟨167,168⟩)) ⟨164,168⟩) ⟨163,168⟩
  let body := [ChoiceList.belowFive "x" 154,ChoiceList.belowFive "x" 156,risky]
  let pair := ChoiceList.model [ChoiceList.blockAt ⟨154,181⟩ (body,useX),readX 182]
  let _ ← check "reached failing guard" pair 2 [4] true (report := false)
  let _ ← check "skipped failing guard" pair 3 [5] false (report := false)
  let .ok two := Pipeline.Surface.Front.run pair "demo" | throw (IO.userError "adjacent guards refused")
  localReads two ([154,156,164,175,189].map fun lo => (lo,"x"))

/-- Full depth with two enclosing shifts. The bottom guard can disable
an overflow without affecting any of the three enclosing reads. -/
private def nestedGuardMutations : IO Unit := do
  let max : Int := 9223372036854775807
  let g := ChoiceList.model ChoiceList.nestedGuards
  let some src := Fragment.bounded g "demo" | throw (IO.userError "nested guards invalid")
  unless src.size.depth == 16 do throw (IO.userError "expected full-depth nested guards")
  for (n,ns,err) in [((-3 : Int),[max,2,0,-1],false),(-2,[3,1,0],true),(-1,[4,2,1],false),
      (max-5,[max,max-2,max-3],false),(max-4,[max-1,max-2],true),(max-2,[max],true)] do
    let _ ← check "nested guards" g n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "nested guards refused")
  localReads st [(147,"x"),(151,"x"),(155,"x"),(156,"y"),(159,"x"),(161,"x"),
    (166,"x"),(175,"x"),(192,"x"),(208,"x"),(224,"x")]
  let .ok t := trFull st | throw (IO.userError "nested guards translation refused")
  let m := t.model.M
  let .letAct x a (.any [.letAct y b (.any [.letAct z c (.any [bottom,near]),mid]),far]) := m.next
    | throw (IO.userError "missing enclosing shadows")
  let .letAct u d (.req first (.letAct v e (.req second tail))) := bottom
    | throw (IO.userError "missing interleaved bottom")
  let enclose := fun inner => TypedTLA.Action.letAct x a
    (.any [.letAct y b (.any [.letAct z c inner,mid]),far])
  let early := enclose (.any [.letAct u d (.req first (.req second (.letAct v e tail))),near])
  unless decide (m.evA (targetEnv (-1)) early = ([.int 4,.int 2,.int 1],true)) do
    throw (IO.userError "pre-shadow guard did not expose overflow")
  let leak := enclose (.letAct u d (.req first (.letAct v e (.any [.req second tail,near]))))
  unless decide (m.evA (targetEnv (-2)) leak = ([.int 4,.int 1,.int 0],true)) &&
      decide (m.evA (targetEnv (-1)) leak = ([.int 5,.int 2,.int 1],false)) do
    throw (IO.userError "nearest sibling did not discriminate leaked x")
  -- Move the block past the binder but keep the initializer inside.
  let misplaced := ChoiceList.model [ChoiceList.nestedAt 147 ChoiceList.interleaved [1,2],readX 217]
  let some raw := Fragment.read misplaced "demo" | throw (IO.userError "unreadable span control")
  unless raw.size.depth == 16 && raw.size.nodes ≤ 256 && !Fragment.wellFormed misplaced &&
      (Fragment.bounded misplaced "demo").isNone do
    throw (IO.userError "expected isolated nested span rejection")
  -- The same comparison with x+0 fits its span but exceeds the depth limit.
  let deeper : SStmt := .require (.mk (.binary .lt (Levels.shift 161 0)
    (.mk (.int 5) ⟨164,165⟩)) ⟨162,165⟩) ⟨161,165⟩
  let ss := ChoiceList.interleaved.set 3 deeper
  let shallower := ChoiceList.model [ChoiceList.nestedAt 150 ss [1],readX 217]
  let _ ← check "one shift with addition" shallower (-1) [max,2,1] false (report := false)
  let deep := ChoiceList.model [ChoiceList.nestedAt 146 ss [1,2],readX 217]
  let some raw := Fragment.read deep "demo" | throw (IO.userError "unreadable depth control")
  unless raw.size.depth == 17 && raw.size.nodes ≤ 256 && Fragment.wellFormed deep &&
      (Fragment.bounded deep "demo").isNone do
    throw (IO.userError "expected isolated nested depth rejection")

private def directMutations : IO Unit := do
  let max : Int := 9223372036854775807
  let g := ChoiceList.model ChoiceList.directStrict
  for (n,ns,err) in [(7,[12,13,9,12,9],false),(max-7,[12,max-1,max-5,12,max-5],false),
      (max-6,[12,max-4,12,max-4],true),(max-5,[12,max-3,12,max-3],true)] do
    let _ ← check "direct strict let" g n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "direct choice refused")
  localReads st ([162,166,175,189,212].map fun pos => (pos,"x"))
  let .ok t := trFull st | throw (IO.userError "direct choice translation refused")
  let m := t.model.M
  let .letAct x a (.any [first,.any [.letAct z b (.letAct y c ret),near,last],far]) := m.next
    | throw (IO.userError "expected direct choice with strict initializer")
  let dropped := TypedTLA.Action.letAct x a (.any [first,.any [.letAct z b ret,near,last],far])
  unless decide (m.evA (targetEnv (max-6)) dropped =
      ([.int 12,.int max,.int (max-4),.int 12,.int (max-4)],false)) do
    throw (IO.userError "dropping the unused initializer did not mask overflow")
  let leak := TypedTLA.Action.letAct x a (.any [first,.letAct z b (.any [.letAct y c ret,near,last]),far])
  unless decide (m.evA (targetEnv 7) leak = ([.int 12,.int 13,.int 13,.int 12,.int 9],false)) &&
      decide (m.evA (targetEnv (max-6)) leak =
        ([.int 12,.int max,.int 12,.int (max-4)],true)) do
    throw (IO.userError "sibling did not discriminate leaked shadow")
  -- Equal endpoints violate the strict parent bounds on opposite sides.
  for p in [Surface.Span.mk 155 204,Surface.Span.mk 154 203] do
    let bad := ChoiceList.model [result 143 12,ChoiceList.anyAt p ChoiceList.strictChildren,readX 205]
    let some raw := Fragment.read bad "demo" | throw (IO.userError "unreadable direct span control")
    unless raw.size.nodes == 77 && raw.size.depth == 11 && !Fragment.wellFormed bad &&
        (Fragment.bounded bad "demo").isNone do
      throw (IO.userError "choice accepted a child sharing its endpoint")
  let deep := ChoiceList.model ChoiceList.directGuarded
  let some src := Fragment.bounded deep "demo" | throw (IO.userError "guarded direct choice invalid")
  unless src.size.depth == 16 do throw (IO.userError "expected full-depth direct choice")
  for (n,ns,err) in [((-1 : Int),[max,2,1,1],false),(0,[3,2,2],true),(1,[4,3,3],false)] do
    let _ ← check "direct guarded block" deep n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run deep "demo" | throw (IO.userError "guarded choice refused")
  localReads st [(151,"x"),(155,"x"),(156,"y"),(159,"x"),(161,"x"),(166,"x"),
    (175,"x"),(192,"x"),(205,"x"),(220,"x")]
  let over := ChoiceList.model [ChoiceList.anyAt ⟨143,213⟩ [ChoiceList.anyAt ⟨144,212⟩
    [ChoiceList.anyAt ⟨145,211⟩ [ChoiceList.anyAt ⟨146,210⟩ ChoiceList.guardedChildren]]],readX 213]
  let some raw := Fragment.read over "demo" | throw (IO.userError "unreadable direct depth control")
  unless raw.size.depth == 17 && raw.size.nodes ≤ 256 && Fragment.wellFormed over &&
      (Fragment.bounded over "demo").isNone do
    throw (IO.userError "expected direct choice depth rejection")

private def leafMutations : IO Unit := do
  let max : Int := 9223372036854775807
  let g := ChoiceList.model ChoiceList.leafComputations
  for (n,ns,err) in [(7,[4,9,13,4,9,9],false),(max-6,[4,max-4,max,4,max-4,max-4],false),
      (max-5,[4,max-3,4,max-3,max-3],true)] do
    let _ ← check "nested computation" g n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "nested computation refused")
  localReads st ([162,174,183,208,223].map fun pos => (pos,"x"))
  let .ok t := trFull st | throw (IO.userError "nested computation translation refused")
  let m := t.model.M
  let .letAct x a (.any [first,.any [prev,.letAct z b ret,lit,near],far]) := m.next
    | throw (IO.userError "missing interior computation")
  let swap := TypedTLA.Action.letAct x a (.any [first,.any [prev,lit,.letAct z b ret,near],far])
  unless decide (m.evA (targetEnv 7) swap =
      ([.int 4,.int 9,.int 4,.int 13,.int 9,.int 9],false)) do
    throw (IO.userError "reordered siblings did not discriminate the raw list")
  let leak := TypedTLA.Action.letAct x a (.any [first,.any [prev,.letAct z b (.any [ret,lit,near])],far])
  unless decide (m.evA (targetEnv 7) leak =
      ([.int 4,.int 9,.int 13,.int 4,.int 13,.int 9],false)) &&
      decide (m.evA (targetEnv (max-5)) leak = ([.int 4,.int (max-3),.int (max-3)],true)) do
    throw (IO.userError "extended binding did not capture or suppress the next siblings")
  let deep := ChoiceList.model ChoiceList.leafGuards
  let some src := Fragment.bounded deep "demo" | throw (IO.userError "invalid nested guard")
  unless src.size.depth == 16 do throw (IO.userError "expected full guard depth")
  for (n,ns,err) in [(6,[12,5,8,8,8],false),(7,[12,5,9,9],false),
      (max-3,[12,5,max-1,max-1],false),(max-2,[12,5,max,max],true)] do
    let _ ← check "nested guarded read" deep n ns err (report := false)
  let _ ← check "raised threshold" (ChoiceList.model (ChoiceList.gateAt 11)) 7 [12,5,9,9,9] false
    (report := false)
  let .ok st := Pipeline.Surface.Front.run deep "demo" | throw (IO.userError "nested guard refused")
  localReads st ([161,182,194,211,223].map fun pos => (pos,"x"))
  let .ok t := trFull st | throw (IO.userError "nested guard translation refused")
  let m := t.model.M
  let .letAct x a (.any [.any [.letAct z b shadow,.any [lit,.any [.any [.any [.req (.lt l r) ret]]]],
      near],far]) := m.next | throw (IO.userError "missing nested guarded read")
  let replaceGate := fun guard => TypedTLA.Action.letAct x a
    (.any [.any [.letAct z b shadow,.any [lit,.any [.any [.any [guard]]]],near],far])
  unless decide (m.evA (targetEnv 7) (replaceGate (.req (.le l r) ret)) =
      ([.int 12,.int 5,.int 9,.int 9,.int 9],false)) do
    throw (IO.userError "inclusive guard did not admit a duplicate")
  -- Replaying the previous constant binding around the guard hides only
  -- the error at MAX-2. At 6 it suppresses a successful read instead.
  let stale := replaceGate (.letAct z b (.req (.lt l r) ret))
  unless decide (m.evA (targetEnv (max-2)) stale = ([.int 12,.int 5,.int max,.int max],false)) &&
      decide (m.evA (targetEnv 6) stale = ([.int 12,.int 5,.int 8,.int 8],false)) do
    throw (IO.userError "stale guard lookup did not distinguish success and overflow")
  let over := ChoiceList.model (ChoiceList.gateContext (ChoiceList.anyAt ⟨177,202⟩
    [ChoiceList.anyAt ⟨178,201⟩ [ChoiceList.anyAt ⟨179,200⟩ [ChoiceList.anyAt ⟨180,199⟩
      [ChoiceList.leafGate]]]]))
  let some raw := Fragment.read over "demo" | throw (IO.userError "unreadable guard depth control")
  unless raw.size.depth == 17 && raw.size.nodes ≤ 256 && Fragment.wellFormed over &&
      (Fragment.bounded over "demo").isNone do
    throw (IO.userError "expected guard depth rejection")

private def staleModel (st : Check.St) (fromPos toPos : Nat) : IO Pipeline.Model := do
  let some old := (Fragment.Capture.stepCx st).resAtRec 0 ⟨fromPos,fromPos+1⟩
    | throw (IO.userError "missing stale resolution")
  let bad := {st with resAt := st.resAt.insert (0,toPos,toPos+1) old}
  let .ok t := trFull bad | throw (IO.userError "stale local was not visible")
  pure t.model.M

private def enclosedGuards : IO Unit := do
  -- Change only the second threshold. The source and target must preserve
  -- the surviving siblings and distinguish disabled from overflow.
  for (limit,err) in [(5,false),(6,true)] do
    let direct := ChoiceList.directAt [] 5 1 limit 9223372036854775804
    let late := ChoiceList.lateAt [⟨144,228⟩] 5 1 limit 9223372036854775804
    let _ ← check "guard under a shift" (ChoiceList.model direct) 1 [4,3,3] err (report := false)
    let _ ← check "guard after a literal" (ChoiceList.model late) 2 [14,4,4] err (report := false)

private def siteMutations : IO Unit := do
  let max : Int := 9223372036854775807
  let g := ChoiceList.model ChoiceList.twoSites
  for (n,ns,err) in [(7,[14,9,12,9],false),(max-7,[max,max-5,max-2,max-5],false),
      (max-6,[max-4,max-1,max-4],true),(max-5,[max-3,max,max-3],true),
      (max-4,[max-2,max-2],true)] do
    let _ ← check "two return sites" g n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "two sites refused")
  localReads st [(145,"x"),(148,"x"),(157,"x"),(168,"x"),(172,"x"),(175,"y"),(184,"x"),(203,"x")]
  -- Replay the actual resolution at the old fixed return site. Both
  -- bindings remain in scope and trFull still succeeds.
  let wrong ← staleModel st 175 184
  unless decide (wrong.evA (targetEnv 7) wrong.next = ([.int 14,.int 9,.int 10,.int 9],false)) do
    throw (IO.userError "old return site did not select y")
  let deep := ChoiceList.model ChoiceList.lateSites
  let some src := Fragment.bounded deep "demo" | throw (IO.userError "invalid late block")
  unless src.size.nodes == 91 && src.size.depth == 16 do
    throw (IO.userError "expected full depth after six choices")
  for (n,ns,err) in [(0,[14,2,max,2],false),(1,[14,3,3],true),(2,[14,4,4],false),
      (max-2,[14,max,max],false)] do
    let _ ← check "late interleaving" deep n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run deep "demo" | throw (IO.userError "late block refused")
  localReads st [(166,"x"),(189,"x"),(190,"y"),(193,"x"),(195,"x"),(200,"x"),(209,"x"),(220,"x")]
  -- At 2, y < 5 succeeds while the shadowed x < 5 disables the arm.
  -- The stale lookup exposes an overflow without changing the raw list.
  let guard ← staleModel st 190 195
  unless decide (guard.evA (targetEnv 2) guard.next = ([.int 14,.int 4,.int 4],true)) do
    throw (IO.userError "stale guard did not expose the skipped overflow")
  let over := ChoiceList.model [ChoiceList.anyAt ⟨143,229⟩ [ChoiceList.anyAt ⟨144,228⟩
    [ChoiceList.anyAt ⟨145,227⟩ [ChoiceList.anyAt ⟨146,226⟩ [ChoiceList.anyAt ⟨147,225⟩
      [ChoiceList.anyAt ⟨148,224⟩ [ChoiceList.anyAt ⟨149,223⟩
        [ChoiceList.blockAt ⟨188,213⟩ (ChoiceList.lateBody,readX 202)]]]]]]]]
  let some raw := Fragment.read over "demo" | throw (IO.userError "unreadable seventh choice")
  unless raw.size.depth == 17 && raw.size.nodes ≤ 256 && Fragment.wellFormed over &&
      (Fragment.bounded over "demo").isNone do
    throw (IO.userError "expected depth rejection with seven enclosing choices")

private def tailMutations : IO Unit := do
  let max : Int := 9223372036854775807
  let g := ChoiceList.model ChoiceList.captured
  let some src := Fragment.bounded g "demo" | throw (IO.userError "invalid capture")
  unless src.size.nodes == 87 && src.size.depth == 14 do
    throw (IO.userError "unexpected capture layout")
  for (n,ns,err) in [(7,[11,14,11,12,9,9],false),(max-7,[max-3,max,max-3,12,max-5,max-5],false),
      (max-6,[max-2,max-2,12,max-4,max-4],true),(max-3,[max-1,max-1],true)] do
    let _ ← check "captured y" g n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "capture refused")
  localReads st [(145,"x"),(148,"x"),(158,"x"),(162,"y"),(171,"x"),(182,"x"),(204,"x"),(215,"x")]
  let wrong ← staleModel st 158 162
  unless decide (wrong.evA (targetEnv 7) wrong.next =
      ([.int 11,.int 15,.int 11,.int 12,.int 9,.int 9],false)) do
    throw (IO.userError "stale x did not distinguish captured y")
  let deep := ChoiceList.model ChoiceList.guardedTail
  let some src := Fragment.bounded deep "demo" | throw (IO.userError "invalid guarded tail")
  unless src.size.nodes == 94 && src.size.depth == 16 do
    throw (IO.userError "expected full depth for guarded choice tail")
  for (n,ns,err) in [(0,[2,3,max,3,2],false),(1,[3,4,4,3],true),(2,[4,4],false),
      (7,[9],false),(max-2,[max],true)] do
    let _ ← check "guarded choice tail" deep n ns err (report := false)
  let _ ← check "sibling overflow" (ChoiceList.model (ChoiceList.guardedTailAt 2)) (max-3) [max-1] true
    (report := false)
  let .ok st := Pipeline.Surface.Front.run deep "demo" | throw (IO.userError "guarded tail refused")
  localReads st [(150,"x"),(157,"x"),(159,"x"),(169,"x"),(173,"x"),(182,"x"),(193,"x"),
    (204,"x"),(215,"x")]
  -- Extend the prefix binding across the next sibling. The candidates
  -- are unchanged, but the sibling guard now evaluates MAX + 1.
  let m ← check "restored guard" deep (max-3) [max-1] false (report := false)
  let .letAct x a (.any [r,.any [.any [.any [.letAct z b body,near]]]]) := m.next
    | throw (IO.userError "guarded sibling missing")
  let leaked := TypedTLA.Action.letAct x a (.any [r,.any [.any [.any [.letAct z b (.any [body,near])]]]])
  unless decide (m.evA (targetEnv (max-3)) leaked = ([.int (max-1)],true)) do
    throw (IO.userError "leaked binding did not isolate the sibling overflow")

private def outerMutations : IO Unit := do
  let max : Int := 9223372036854775807
  let g := ChoiceList.model ChoiceList.overlap
  let some src := Fragment.bounded g "demo" | throw (IO.userError "invalid overlapping block")
  unless src.size.nodes == 82 && src.size.depth == 15 do
    throw (IO.userError "unexpected two-shift layout")
  for (n,ns,err) in [(7,[9,12,12,10,9],false),(max-5,[max-3,max,max,max-2,max-3],false),
      (max-4,[max-2,max-1,max-2],true),(max-2,[max,max],true)] do
    let _ ← check "overlapping block" g n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "overlapping block refused")
  localReads st [(150,"x"),(161,"x"),(165,"x"),(175,"x"),(192,"x"),(208,"x"),(220,"x")]
  let deep := ChoiceList.model ChoiceList.outerCapture
  let some src := Fragment.bounded deep "demo" | throw (IO.userError "invalid outer capture")
  unless src.size.nodes == 93 && src.size.depth == 16 do
    throw (IO.userError "expected full depth for outer capture")
  for (n,ns,err) in [(0,[12,4,max,4,4,2],false),(1,[12,5,5,5,3],true),(2,[12,4],false),
      (max-2,[12,max],true)] do
    let _ ← check "outer capture" deep n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run deep "demo" | throw (IO.userError "outer capture refused")
  localReads st [(155,"x"),(157,"y"),(160,"x"),(170,"x"),(177,"y"),(186,"x"),(197,"x"),
    (212,"x"),(225,"x")]
  -- Using the shadowed x instead of captured y loses the MAX candidate.
  let wrong ← staleModel st 170 177
  unless decide (wrong.evA (targetEnv 0) wrong.next = ([.int 12,.int 4,.int 4,.int 4,.int 2],true)) do
    throw (IO.userError "stale resolution did not expose the inner overflow")
  -- Evaluate the second binding before the guard. Both surviving
  -- siblings stay in order, and only the error flag changes.
  let m ← check "guard before binding" deep (max-3) [12,max-1] false (report := false)
  let .letAct x a (.any [left,.letAct y b (.req cond (.letAct z c body)),right]) := m.next
    | throw (IO.userError "missing outer guard")
  let early := TypedTLA.Action.letAct x a (.any [left,.letAct y b (.letAct z c (.req cond body)),right])
  unless decide (m.evA (targetEnv (max-3)) early = ([.int 12,.int (max-1)],true)) do
    throw (IO.userError "early binding did not isolate overflow")
  let moved := ChoiceList.model [result 143 12,ChoiceList.outerBlock
    [setInt "y" 154 157 (Levels.shift 154 1),Levels.shadow 157 2,ChoiceList.belowFive "y" 160],readX 218]
  let _ ← check "binding before guard" moved (max-3) [12,max-1] true (report := false)
  let more := ChoiceList.model [result 143 12,ChoiceList.anyAt ⟨153,218⟩
    [ChoiceList.outerBlock ChoiceList.outerBody],readX 218]
  let some raw := Fragment.read more "demo" | throw (IO.userError "unreadable wrapped block")
  unless raw.size.depth == 17 && raw.size.nodes == 94 && Fragment.wellFormed more &&
      (Fragment.bounded more "demo").isNone do
    throw (IO.userError "expected depth rejection for an extra choice around the block")

private def returnMutations : IO Unit := do
  let max : Int := 9223372036854775807
  let legacy := ChoiceList.model ChoiceList.aliasReturn
  for (n,ns,err) in [(7,[12,9,11,9],false),(max-4,[12,max-2,max,max-2],false),
      (max-3,[12,max-1,max-1],true)] do
    let _ ← check "alias return" legacy n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run legacy "demo" | throw (IO.userError "alias block refused")
  localReads st [(160,"x"),(164,"x"),(166,"y"),(175,"x"),(188,"x")]
  let g := ChoiceList.model (ChoiceList.finalReturnAt 218 229)
  for (n,ns,err) in [(0,[12,2,2,max],false),(1,[12,3,3],true),(2,[12,4,4],false),
      (max-2,[12,max,max],false)] do
    let _ ← check "fourth arm return" g n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "fourth arm refused")
  localReads st [(160,"x"),(170,"x"),(174,"x"),(175,"y"),(209,"x"),(211,"x"),(216,"x"),(225,"x")]
  -- The old return site now reads y. Its resolution still translates
  -- at both sites but changes the returned value or just the error.
  let wrong ← staleModel st 175 225
  unless decide (wrong.evA (targetEnv 0) wrong.next = ([.int 12,.int 2,.int 2,.int 2],false)) do
    throw (IO.userError "stale return did not distinguish the final x from y")
  let guard ← staleModel st 175 211
  unless decide (guard.evA (targetEnv 2) guard.next = ([.int 12,.int 4,.int 4],true)) do
    throw (IO.userError "stale guard did not expose the skipped overflow")
  -- Check both closing delimiters separately, keeping the model readable.
  for (pos,hi) in [(218,228),(219,229),(219,230),(218,230)] do
    let bad := ChoiceList.model (ChoiceList.finalReturnAt pos hi)
    let some raw := Fragment.read bad "demo" | throw (IO.userError "unreadable boundary block")
    unless raw.size.nodes == 85 && raw.size.depth == 10 && !Fragment.wellFormed bad &&
        (Fragment.bounded bad "demo").isNone do
      throw (IO.userError s!"expected span rejection for return {pos} in block ending at {hi}")

private def namedMutations : IO Unit := do
  let max : Int := 9223372036854775807
  let g := ChoiceList.model ChoiceList.shadowReturn
  for (n,ns,err) in [(7,[11,14,10,12,9,9],false),(max-7,[max-3,max,max-4,12,max-5,max-5],false),
      (max-6,[max-2,max-3,12,max-4,max-4],true),(max-3,[max-1,max-1],true),(max,[],true)] do
    let _ ← check "restored y" g n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "shadow return refused")
  localReads st [(145,"x"),(148,"x"),(158,"x"),(162,"y"),(171,"y"),(182,"y"),(204,"x"),(215,"x")]
  -- The sibling must read the inherited y (10), distinct from both the
  -- leaked shadow (14) and the still visible x (11).
  let wrong ← staleModel st 158 182
  unless decide (wrong.evA (targetEnv 7) wrong.next =
      ([.int 11,.int 14,.int 11,.int 12,.int 9,.int 9],false)) do
    throw (IO.userError "stale x did not replace inherited y")
  let g := ChoiceList.model (ChoiceList.longReturn "old")
  for (n,ns,err) in [(7,[9,10,9],false),(max-6,[max-4,max-3,max-4],false),
      (max-5,[max-3,max-3],true),(max-2,[max,max],true)] do
    let _ ← check "three-byte return" g n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "long return refused")
  localReads st [(150,"x"),(156,"x"),(159,"x"),(184,"old"),(197,"x")]
  unless ((Fragment.Capture.stepCx st).resAtRec 0 ⟨184,185⟩).isNone do
    throw (IO.userError "truncated return span resolved")

private def enumMutations : IO Unit := do
  let max : Int := 9223372036854775807
  for (a,b) in [("A","B"),("B","A")] do
    let g := ChoiceList.model (ChoiceList.enumReturn a b "x")
    for (n,ns,err) in [(7,[11,14,10,12,9,9],false),(max-7,[max-3,max,max-4,12,max-5,max-5],false),
        (max-6,[max-2,max-3,12,max-4,max-4],true),(max-3,[max-1,max-1],true),(max,[],true)] do
      let _ ← check s!"constructor shadows {a}/{b}" g n ns err (report := false)
    let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "constructor shadow refused")
    localReads st [(145,"x"),(148,"x"),(158,b),(162,a),(171,a),(182,a),(204,"x"),(215,"x")]
    let wrong ← staleModel st 158 182
    unless decide (wrong.evA (targetEnv 7) wrong.next =
        ([.int 11,.int 14,.int 11,.int 12,.int 9,.int 9],false)) do
      throw (IO.userError s!"stale {b} did not replace restored {a}")
    -- At MAX−7 only the stale initializer overflows. The sibling still reads a.
    let init ← staleModel st 158 162
    unless decide (init.evA (targetEnv (max-7)) init.next =
        ([.int (max-3),.int (max-4),.int 12,.int (max-5),.int (max-5)],true)) do
      throw (IO.userError s!"stale initializer for {a} did not overflow")
    let bad := ChoiceList.model (ChoiceList.enumReturn a b a)
    unless Fragment.wellFormed bad && (Fragment.read bad "demo").isNone do
      throw (IO.userError s!"expected integer field rejection after leaving {a}'s scope")
    let .error _ := accept bad "demo" | throw (IO.userError s!"accepted unbound constructor {a}")

private def forkMutations : IO Unit := do
  let max : Int := 9223372036854775807
  let g := ChoiceList.model (ChoiceList.forkCopies "A")
  let m ← check "prefixed child" g 7 [10,9] false (report := false)
  for (n,ns,err) in [(max-3,[max,max-1],false),(max-2,[max],true),(max,[],true)] do
    let _ ← check "prefixed overflow" g n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "prefixed choice refused")
  localReads st [(144,"x"),(147,"A"),(156,"x"),(168,"x")]
  let stale ← staleModel st 144 147
  let _ ← check "copy previous x" (ChoiceList.model (ChoiceList.forkCopies "x")) 7 [9,9] false (report := false)
  unless decide (stale.evA (targetEnv 7) stale.next = ([.int 9,.int 9],false)) do
    throw (IO.userError "copy initializer did not distinguish A from x")
  let bad := {st with resAt := st.resAt.insert (0,168,169) (.local_ "A")}
  let .error _ := trFull bad | throw (IO.userError "A visible to the sibling")
  let .letAct x a (.any [.letAct y b (.letAct z c child),sibling]) := m.next
    | throw (IO.userError "expected a prefixed child followed by a sibling")
  let leaked := TypedTLA.Action.letAct x a (.letAct y b (.letAct z c (.any [child,sibling])))
  unless decide (m.evA (targetEnv 7) leaked = ([.int 10,.int 10],false)) &&
      decide (m.evA (targetEnv (max-2)) leaked = ([],true)) do
    throw (IO.userError "moving the sibling inside the prefix did not expose the scope leak")

private def copyMutations : IO Unit := do
  let max : Int := 9223372036854775807
  let g := ChoiceList.model ChoiceList.guardedCopies
  for (n,ns,err) in [(0,[2,3,2],false),(2,[4,4],false),(max-3,[max-1,max-1],false),
      (max-2,[max,max],true)] do
    let _ ← check "copy across guard" g n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "guarded copies refused")
  localReads st [(150,"x"),(154,"x"),(157,"A"),(158,"B"),(161,"B"),(170,"B"),(181,"x")]
  let wrong ← staleModel st 154 161
  unless decide (wrong.evA (targetEnv 0) wrong.next = ([.int 2,.int 2,.int 2],false)) do
    throw (IO.userError "second B did not distinguish the previous B from x")
  let g := ChoiceList.model ChoiceList.inheritedCopies
  for (n,ns,err) in [(7,[11,11,10,12,9,9],false),(max-4,[max,max,max-1,12,max-2,max-2],false),
      (max-3,[max-1,max-1],true),(max,[],true)] do
    let _ ← check "copies across scopes" g n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "nested copies refused")
  localReads st [(145,"x"),(148,"x"),(158,"B"),(162,"B"),(164,"x"),(166,"A"),(174,"A"),
    (185,"A"),(207,"x"),(218,"x")]
  -- The same B recording selects the shadow inside and the original outside.
  let inner ← staleModel st 158 166
  unless decide (inner.evA (targetEnv 7) inner.next =
      ([.int 11,.int 9,.int 10,.int 12,.int 9,.int 9],false)) do
    throw (IO.userError "inner initializer did not distinguish A from the shadow B")
  let sibling ← staleModel st 158 185
  unless decide (sibling.evA (targetEnv 7) sibling.next =
      ([.int 11,.int 11,.int 11,.int 12,.int 9,.int 9],false)) do
    throw (IO.userError "sibling did not distinguish restored A from restored B")

private def bareMutations : IO Unit := do
  let max : Int := 9223372036854775807
  let g := ChoiceList.model ChoiceList.guardedCopy
  for (n,ns,err) in [(0,[2,3,2],false),(2,[4,4],false),(max-3,[max-1,max-1],false),
      (max-2,[max,max],true),(max,[],true)] do
    let _ ← check "guarded copy" g n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "guarded copy refused")
  localReads st [(150,"x"),(154,"x"),(156,"A"),(159,"A"),(161,"x"),(170,"B"),(181,"x")]
  let stale ← staleModel st 154 159
  unless decide (stale.evA (targetEnv 0) stale.next = ([.int 2,.int 2,.int 2],false)) do
    throw (IO.userError "stale x did not replace A in B's initializer")
  let h := ChoiceList.model ChoiceList.inheritedCopy
  for (n,ns,err) in [(7,[11,11,10,12,9,9],false),(max-4,[max,max,max-1,12,max-2,max-2],false),
      (max-3,[max-1,max-1],true),(max,[],true)] do
    let _ ← check "inherited copy" h n ns err (report := false)
  let .ok nested := Pipeline.Surface.Front.run h "demo" | throw (IO.userError "inherited copy refused")
  localReads nested [(145,"x"),(148,"x"),(158,"B"),(162,"B"),(171,"A"),(182,"A"),(204,"x"),(215,"x")]
  let wrong ← staleModel nested 145 162
  unless decide (wrong.evA (targetEnv 0) wrong.next =
      ([.int 4,.int 2,.int 3,.int 12,.int 2,.int 2],false)) do
    throw (IO.userError "stale x did not replace inherited B")
  let leaked ← staleModel nested 158 182
  unless decide (leaked.evA (targetEnv 7) leaked.next =
      ([.int 11,.int 11,.int 11,.int 12,.int 9,.int 9],false)) do
    throw (IO.userError "stale B did not replace restored A")
  let unused := ChoiceList.model (ChoiceList.unusedTag "x")
  let _ ← check "unused constructor" unused 7 [9] false (report := false)
  let .ok tag := Pipeline.Surface.Front.run unused "demo" | throw (IO.userError "unused tag refused")
  let some (.ctor (.def_ 0) 0) := (Fragment.Capture.stepCx tag).resAtRec 0 ⟨144,145⟩
    | throw (IO.userError "unbound A must resolve to the constructor before binding")
  let bad := ChoiceList.model (ChoiceList.unusedTag "A")
  let .error _ := accept bad "demo" | throw (IO.userError "accepted tag in an integer field")
  -- Only rebinding A hides the tag from the final integer field.
  let hidden := ChoiceList.model (ChoiceList.hiddenCopy "A")
  for (n,ns,err) in [(7,[10,9],false),(max-3,[max,max-1],false),(max-2,[max],true)] do
    let _ ← check "shadowed constructor" hidden n ns err (report := false)
  let .ok st := Pipeline.Surface.Front.run hidden "demo" | throw (IO.userError "hidden tag refused")
  let some (.ctor (.def_ 0) 0) := (Fragment.Capture.stepCx st).resAtRec 0 ⟨144,145⟩
    | throw (IO.userError "later A changed the first initializer resolution")
  localReads st [(146,"x"),(155,"A"),(167,"x")]
  let exposed := ChoiceList.model (ChoiceList.hiddenCopy "B")
  unless Fragment.wellFormed exposed && (Fragment.read exposed "demo").isNone do
    throw (IO.userError "expected integer field rejection when only B is rebound")
  let .error _ := accept exposed "demo" | throw (IO.userError "accepted exposed constructor A")

/-- Compact records leave room for a ninth arm. Check the arity
guard independently of the ten-byte minimum in the Arm grammar. -/
private def compactArms (n : Nat) := (List.range n).map fun i =>
  let lo := 144+9*i
  Fragment.Witness.ret lo (lo+9) (.mk (.int (Int.ofNat i)) ⟨lo+7,lo+8⟩)

private def choiceBoundaries : IO Unit := do
  for nested in [false,true] do
    let build := fun n =>
      let es := compactArms n
      ChoiceList.model (if nested then [ChoiceList.anyAt ⟨143,229⟩ es] else es)
    let _ ← check "eight compact arms" (build 8) 7 [0,1,2,3,4,5,6,7] false (report := false)
    for n in [0,9] do
      let g := build n
      unless Fragment.wellFormed g && (Fragment.read g "demo").isNone do
        throw (IO.userError s!"arity rejection failed for {n} arms, nested={nested}")
  let exactEnd := ChoiceList.model [readX 220]
  unless (Fragment.read exactEnd "demo").isSome && !Fragment.wellFormed exactEnd &&
      (Fragment.bounded exactEnd "demo").isNone do
    throw (IO.userError "missing closing byte did not isolate placement failure")
  let _ ← check "last legal read" (ChoiceList.model [readX 219]) 7 [9] false (report := false)
  let env : Fragment.Env := [("x",.int),("self",.state)]
  for i in [9,10] do
    let child := ChoiceList.tower i
    let g := ChoiceList.model [child]
    let some src := Fragment.read g "demo" | throw (IO.userError "unreadable depth control")
    let run := fun d e => Fragment.expr src.layout true d env true (some .state) e
    unless Fragment.wellFormed g && src.size.nodes == 56+i && src.size.depth == 7+i &&
        ((run 16 (ChoiceList.choiceOf [child])).map (·.size.depth)) == some (3+i) &&
        ((run 15 child).map (·.size.depth)) == some (2+i) &&
        (Fragment.bounded g "demo").isSome == (i == 9) do
      throw (IO.userError s!"wrong root or child depth for {i} wrappers")
  let _ ← check "full depth choice" (ChoiceList.model [ChoiceList.tower 9]) 7 [9] false (report := false)

private def siblingOrder : IO Unit := do
  for nested in [false,true] do
    let pair := fun a b => ChoiceList.model (ChoiceList.readPair nested a b)
    let touching := pair 144 154
    let _ ← check "touching reads" touching 7 [9,9] false (report := false)
    let _ ← check "touching overflow" touching 9223372036854775807 [] true (report := false)
    let .ok st := Pipeline.Surface.Front.run touching "demo" | throw (IO.userError "touching reads refused")
    localReads st [(151,"x"),(161,"x")]
    for (a,b) in [(144,153),(154,144)] do
      let g := pair a b
      unless (Fragment.read g "demo").isSome && !Fragment.wellFormed g &&
          (Fragment.bounded g "demo").isNone do
        throw (IO.userError s!"expected sibling order failure at {a}, {b}, nested={nested}")

private def invalidPlacement (label : String) (es : List SExpr) (nodes depth : Nat) : IO Unit := do
  let g := ChoiceList.model es
  let some raw := Fragment.read g "demo" | throw (IO.userError s!"{label} failed source typing")
  unless raw.size.nodes == nodes && raw.size.depth == depth &&
      !Fragment.wellFormed g && (Fragment.bounded g "demo").isNone do
    throw (IO.userError s!"{label} did not isolate the placement failure")

private def prefixBounds : IO Unit := do
  let init := fun pos => [ChoiceList.compute 154 pos (Levels.shift 154 1),readX 168]
  let gate := fun pos => [ChoiceList.guardedRead 154 pos
    (.mk (.binary .lt (Fragment.Witness.ref "x" 154) (.mk (.int 5) ⟨155,156⟩)) ⟨154,156⟩),readX 168]
  let _ ← check "tight initializer" (ChoiceList.model (init 157)) 0 [3,2] false (report := false)
  let _ ← check "tight guard" (ChoiceList.model (gate 156)) 0 [2,2] false (report := false)
  invalidPlacement "initializer past return" (init 156) 65 10
  invalidPlacement "guard past return" (gate 155) 64 10
  -- outerMutations checks the last valid start, 160, for these same siblings.
  invalidPlacement "empty series past useX" [readX 143,ChoiceList.nestedAt 161 [] [1,2],readX 213] 82 15
  let max : Int := 9223372036854775807
  for nested in [false,true] do
    let arms := fun a b pos =>
      let ss := [setInt "y" 154 157 (Levels.shift 154 1),ChoiceList.belowFive "y" a,Levels.shadow b 2]
      let es := [ChoiceList.blockAt ⟨154,180⟩ (ss,readX pos),readX 180]
      [readX 143] ++ (if nested then [ChoiceList.anyAt ⟨153,191⟩ es] else es) ++ [readX 191]
    let tight := ChoiceList.model (arms 157 159 162)
    let some src := Fragment.bounded tight "demo" | throw (IO.userError "tight prefix refused")
    for (a,b,pos) in [(156,159,162),(157,158,162),(157,159,161)] do
      invalidPlacement s!"prefix {a}/{b}/{pos} nested={nested}" (arms a b pos) src.size.nodes src.size.depth
    for (n,ns,err) in [(0,[2,4,2,2],false),(2,[4,4,4],false),
        (max-3,[max-1,max-1,max-1],false),(max-2,[max,max,max],true)] do
      let _ ← check "adjacent prefix" tight n ns err (report := false)
    let .ok st := Pipeline.Surface.Front.run tight "demo" | throw (IO.userError "prefix check failed")
    localReads st [(150,"x"),(155,"x"),(157,"y"),(160,"x"),(169,"x"),(187,"x"),(198,"x")]

/-- Leave all inner spans fixed. Removing just the closing byte
preserves source typing and size but invalidates the span walk. -/
private def blockRoom : IO Unit := do
  invalidPlacement "guarded return" (ChoiceList.guardedCopyAt 173) 79 10
  invalidPlacement "choice tail" (ChoiceList.inheritedCopyAt 196 175) 85 13
  invalidPlacement "inner return" (ChoiceList.inheritedCopyAt 197 174) 85 13
  let max : Int := 9223372036854775807
  for nested in [false,true] do
    let arms := fun stop =>
      let es := [ChoiceList.blockAt ⟨154,stop⟩ (ChoiceList.outerBody,
        ChoiceList.anyAt ⟨162,184⟩ [readX 163,readName "y" 173]),readX 185]
      [readX 143] ++ (if nested then [ChoiceList.anyAt ⟨153,196⟩ es] else es) ++ [readX 196]
    let tight := ChoiceList.model (arms 185)
    let some src := Fragment.bounded tight "demo" | throw (IO.userError "tight block refused")
    invalidPlacement s!"interleaved prefix nested={nested}" (arms 184) src.size.nodes src.size.depth
    for (n,ns,err) in [(0,[2,4,3,2,2],false),(2,[4,4,4],false),
        (max-3,[max-1,max-1,max-1],false),(max-2,[max,max,max],true)] do
      let _ ← check "tight block" tight n ns err (report := false)
    let .ok st := Pipeline.Surface.Front.run tight "demo" | throw (IO.userError "tight block check failed")
    localReads st [(150,"x"),(155,"x"),(157,"y"),(160,"x"),(170,"x"),(180,"y"),(192,"x"),(203,"x")]

/-- The original must refuse whole-model lowering. Compare its lowered
step against the actual program of the equivalent literal-true case. -/
private def checkLowered (label : String) (slots : Nat) (m : Pipeline.Model)
    (parts : List (List Int × Bool)) (err : Bool) (n : Int := 0) : IO Unit := do
  unless (Pipeline.IR.lowerModel m slots).isNone do
    throw (IO.userError s!"{label}: lowered a non-plain model")
  let some step := Pipeline.IR.lowerA slots (Pipeline.IR.tableOf m) Pipeline.IR.selfScope m.next
    | throw (IO.userError s!"{label}: next did not lower")
  let [.boolLit true] := m.constraints | throw (IO.userError s!"{label}: missing literal true")
  let plain := { m with constraints := [] }
  -- Dropping a false constraint would admit the excluded initial state.
  let excluded := { m with constraints := [.boolLit false] }
  unless (Pipeline.IR.lowerModel excluded slots).isNone && !Pipeline.isTraceCB excluded [.int 0] &&
      Pipeline.isTraceCB plain [.int 0] do
    throw (IO.userError s!"{label}: failed to distinguish false constraint")
  let some p := Pipeline.IR.lowerModel plain slots
    | throw (IO.userError s!"{label}: plain model refused")
  unless (Pipeline.IR.lowerModel plain 0).isNone do
    throw (IO.userError s!"{label}: zero frame accepted")
  if slots == 3 then
    unless (Pipeline.IR.lowerA 2 (Pipeline.IR.tableOf m) Pipeline.IR.selfScope m.next).isNone &&
        (Pipeline.IR.lowerModel plain 2).isNone do
      throw (IO.userError s!"{label}: shadow fit in a short frame")
  let ctx := Pipeline.IR.ctxOf p
  let whole := SpockIR.outs (SpockIR.actionProg ctx SpockIR.maxDepth p.model.next [.int n])
  let expected := parts.filter (· != ([],false))
  let run := Order.events ctx (SpockIR.Env.ofArgs [.int n] slots)
  let msg := "integer overflow: 9223372036854775808"
  let read := fun (xs : SpockIR.Outs) => xs.mapM fun
    | some (.ok () (.int n)) => some ([n],false)
    | some (.err (.undefined reason) state) =>
      if reason == msg && state == default then some ([],true) else none
    | _ => none
  let summary := fun (xs : SpockIR.Outs) =>
    let all := match SpockIR.collect xs with
      | .ok vs => !err && vs == (expected.flatMap Prod.fst).map SpockIR.Val.int
      | .error (.undefined reason) => err && reason == msg
      | _ => false
    let early := match SpockIR.firstOk xs with
      | .ok true => (expected.head?.any fun part => !part.2)
      | .error (.undefined reason) => expected.head? == some ([],true) && reason == msg
      | _ => false
    all && early
  let actual := run step
  unless summary actual && read actual == some expected do
    throw (IO.userError s!"{label}: incorrect lowered events")
  unless summary whole && read whole == some expected do
    throw (IO.userError s!"{label}: wrong program events")
  if expected == [([2],false),([],true),([1],false),([2],false)] then
    let .any [a,b,c,d] := step | throw (IO.userError "missing four lowered arms")
    let moved := run (.any [a,c,b,d])
    unless summary moved && read moved == some [([2],false),([1],false),([],true),([2],false)] &&
        read moved != some expected do
      throw (IO.userError "undetected shift of the middle overflow")
  -- Change only the final read. Both the guard and x + 1 still use the old slot.
  if slots == 3 && expected == [([2],false),([4],false),([1],false),([2],false)] then
    let .any [a,.let_ old init (.ite cond (.let_ fresh rhs (.yield _)) .stop),c,d] := step
      | throw (IO.userError "missing shadowing branch")
    let stale := SpockIR.Step.let_ old init
      (.ite cond (.let_ fresh rhs (.yield (Pipeline.IR.mk (.local_ old)))) .stop)
    let wrong := run (.any [a,stale,c,d])
    unless old != fresh && read wrong == some [([2],false),([3],false),([1],false),([2],false)] &&
        read wrong != read actual do
      throw (IO.userError "stale slot failed to distinguish shadowed x")

/-- Exercise both comparison orders. The second arm reads self after
binding x. Replacing slot zero by x changes the strict boundary. -/
private def receiverOrders : IO Unit := do
  let arm := fun (before : List SStmt) (c : SExpr) => Surface.Expr.mk (.block (.mk
    (before ++ [.let_ (.mk (.path (Fragment.Witness.path "x" 130)) ⟨130,131⟩) none
      (.mk (.int 3) ⟨132,133⟩) ⟨130,134⟩,
     .require c ⟨135,159⟩,Levels.shadow 160 1]) useX ⟨129,181⟩)) ⟨129,181⟩
  let group := fun before c => [result 119 2,arm before c,result 185 1,result 205 2]
  let arms := group []
  let stopped := group [.require (.mk (.bool false) ⟨129,130⟩) ⟨129,130⟩]
  let left := fun key => Surface.Expr.mk (.binary .lt
    (.mk (.field (.mk .selfValue ⟨140,144⟩) (Fragment.Witness.ident key 145)) ⟨140,146⟩)
    (.mk (.int 2) ⟨149,150⟩)) ⟨140,150⟩
  let bad := arms (left "m")
  unless (Fragment.bounded (graph [] (choice bad)) "demo").isNone &&
      (bad.mapM (Order.walkAt (some 1) 15 2 [] [])).isNone &&
      ((stopped (left "m")).mapM (Order.walkAt (some 1) 15 2 [] [])).isNone do
    throw (IO.userError "wrong receiver field admitted")
  let .error _ := Pipeline.Surface.Front.run (graph [] (choice bad)) "demo"
    | throw (IO.userError "checker accepted wrong field")
  let right := fun (e : SExpr) => Surface.Expr.mk (.binary .lt
    (.mk (.int 1) ⟨140,141⟩) e) ⟨140,156⟩
  let field := Fragment.Witness.field 144
  let mixed := Surface.Expr.mk (.binary .lt (Fragment.Witness.ref "x" 140) field) ⟨140,156⟩
  let inc := Surface.Expr.mk (.binary .add field (.mk (.int 1) ⟨153,154⟩)) ⟨144,154⟩
  let chain := fun o => [o,some (1 : Int),some 2,some 1]
  let middle := fun o => [some (2 : Int),o,some 1,some 2]
  let over := some (SpockIR.i64max+1)
  for (label,es,lo,n,labels) in [
      ("chain true",Order.fieldArms,128,-3,chain (some 4)),
      ("chain false",Order.fieldArms,128,-2,chain none),
      ("first add",Order.fieldArms,128,SpockIR.i64max,chain over),
      ("second add",Order.fieldArms,128,SpockIR.i64max-1,chain over),
      ("field left",arms (left "n"),140,1,middle (some 4)),
      ("left boundary",arms (left "n"),140,2,middle none),
      ("field right",arms (right field),144,2,middle (some 4)),
      ("right boundary",arms (right field),144,1,middle none),
      ("mixed reads",arms mixed,144,4,middle (some 4)),
      ("mixed equal",arms mixed,144,3,middle none),
      ("right overflow",arms (right inc),144,SpockIR.i64max,middle over),
      ("stop before field",stopped (right inc),144,SpockIR.i64max,middle none)] do
    let g := graph [] (choice es)
    let live := labels.filterMap id
    let err := live.any (fun i => !Fragment.i64 i)
    let m ← check label g n (live.filter Fragment.i64) err (report := false)
    unless es.mapM (Order.walkAt (some n) 15 2 [] []) == some labels &&
        (es.mapM (Order.walkAt (some n) 15 1 [] [])).isNone &&
        (es.mapM (Order.walk 15 2 [] [])).isNone do
      throw (IO.userError s!"{label}: incorrect field or frame classification")
    let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "field checker refused")
    if label == "mixed reads" || label == "mixed equal" then localReads st [(140,"x")]
    localReads st [(161,"x"),(175,"x")]
    let some (.def_ _) := (Fragment.Capture.stepCx st).tyAtRec 0 ⟨lo,lo+4⟩
      | throw (IO.userError s!"{label}: missing receiver recording")
    let erased := {st with tyAt := st.tyAt.erase (0,lo,lo+4)}
    let .error _ := trFull erased | throw (IO.userError s!"{label}: erased receiver accepted")
    let some src := Fragment.bounded g "demo" | throw (IO.userError "missing field source")
    let .any ts := m.next | throw (IO.userError "missing typed arms")
    let env := entry src.next.decl (row "n" n)
    unless decide (es.map (action src.layout true 15 env) = labels.map Order.sourcePart) &&
        decide (ts.map (m.evA (targetEnv n)) = labels.map Order.typedPart) do
      throw (IO.userError s!"{label}: changed receiver branch")
    let parts := labels.map fun o => (o.toList.filter Fragment.i64,o.any fun i => !Fragment.i64 i)
    checkLowered label 3 m parts err n
    if label == "right boundary" then
      let some (.any [a,.let_ old init (.ite (.mk (.binary .lt lhs (.mk (.local_ 0) _)) _) body .stop),c,d]) :=
          Pipeline.IR.lowerA 3 (Pipeline.IR.tableOf m) Pipeline.IR.selfScope m.next
        | throw (IO.userError "receiver was not read from slot zero")
      let wrong := Pipeline.IR.mk (.binary .lt lhs (Pipeline.IR.mk (.local_ old)))
      let changed := SpockIR.Step.any [a,.let_ old init (.ite wrong body .stop),c,d]
      let some p := Pipeline.IR.lowerModel {m with constraints := []} 3
        | throw (IO.userError "missing receiver program")
      let out := Order.events (Pipeline.IR.ctxOf p) (SpockIR.Env.ofArgs [.int n] 3) changed
      let .ok vs := SpockIR.collect out | throw (IO.userError "wrong slot failed")
      unless vs == [2,4,1,2].map SpockIR.Val.int && vs != live.map SpockIR.Val.int do
        throw (IO.userError "local read failed to distinguish receiver")

/-- The second statement may start exactly where the first ends.
A one-byte overlap still scans but cannot supply a valid traversal. -/
private def receiverTraversal : IO Unit := do
  let overlap := Receiver.arms [(Receiver.below 119,⟨117,133⟩),(Receiver.increment 135,⟨132,150⟩)]
  unless (Fragment.bounded (graph [] (choice overlap)) "demo").isNone &&
      overlap.mapM (Order.walkAt (some 1) 15 2 [] []) == some (Receiver.labels (some 4)) do
    throw (IO.userError "receiver overlap failed to distinguish validity from scanning")
  let eq := Surface.Expr.mk (.binary .eq (Fragment.Witness.field 135)
    (.mk (.int 2) ⟨143,144⟩)) ⟨135,144⟩
  let unsupported := Receiver.arms [(.mk (.bool false) ⟨119,124⟩,⟨117,133⟩),(eq,⟨133,150⟩)]
  unless (Fragment.bounded (graph [] (choice unsupported)) "demo").isSome &&
      (unsupported.mapM (Order.walkAt (some 1) 15 2 [] [])).isNone do
    throw (IO.userError "disabled receiver equality failed to distinguish scan coverage")
  let below := fun (p : Nat) => [(p,p+4),(p,p+6),(p+8,p+9),(p,p+9)]
  -- A literal left operand is deferred until the right operand has a type.
  let increment := fun (p : Nat) =>
    [(p+3,p+7),(p+3,p+9),(p+11,p+12),(p+3,p+12),(p,p+1),(p,p+12)]
  for (gs,marks,bases,cases) in [
      (Receiver.upperFirst,below 119 ++ increment 135,[119,138],
        [("upper enabled",1,some 4),("upper disabled",SpockIR.i64max,none)]),
      (Receiver.sumFirst,increment 119 ++ below 135,[122,135],
        [("sum boundary",0,none),("sum overflow",SpockIR.i64max,some (SpockIR.i64max+1))])] do
    let es := Receiver.arms gs
    let g := graph [] (choice es)
    let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "guard prefix refused")
    let rows := st.typed.toList.filterMap fun (_,p,_) =>
      if 117 ≤ p.lo && p.hi ≤ 150 then some (p.lo,p.hi) else none
    unless rows == marks do throw (IO.userError s!"wrong guard write order {repr rows}")
    for lo in bases do
      let erased := {st with tyAt := st.tyAt.erase (0,lo,lo+4)}
      let .error _ := trFull erased | throw (IO.userError s!"receiver at {lo} was optional")
    localReads st [(161,"x"),(175,"x")]
    for (label,n,o) in cases do
      let expected := Receiver.labels o
      let ns := (Order.live expected).filter Fragment.i64
      let err := o.any fun i => !Fragment.i64 i
      unless es.mapM (Order.walkAt (some n) 15 2 [] []) == some expected &&
          (es.mapM (Order.walkAt (some n) 15 1 [] [])).isNone do
        throw (IO.userError s!"{label}: wrong receiver prefix or frame bound")
      let m ← check label g n ns err (report := false)
      let parts := expected.map fun x => (x.toList.filter Fragment.i64,x.any fun i => !Fragment.i64 i)
      checkLowered label 3 m parts err n

/-- Only the last literal changes. Exercise the accepted constrained
model and the program obtained by lowering its literal-true companion. -/
private def scalarReplay : IO Unit := do
  for (q,g,other) in [((2 : Int),letGraph true,1),(1,ScalarDemo.request 1,2)] do
    let some src := Fragment.bounded g "demo" | throw (IO.userError "invalid scalar graph")
    let .ok t := accept g "demo" | throw (IO.userError "scalar translation refused")
    let m := t.model.M
    unless src.invariant.path == ["S","safe"] && src.constraint.path == ["S","allowed"] &&
        t.invNames == ["safe"] && t.constraintNames == ["allowed"] && t.ignored.isEmpty &&
        t.propErrs.isEmpty && m.deadlock && m.terminal.isNone && m.invs.length == 1 do
      throw (IO.userError "changed scalar request")
    let [.boolLit true] := m.constraints | throw (IO.userError "scalar constraint changed")
    let plain := {m with constraints := []}
    unless (Pipeline.IR.lowerModel m 3).isNone && (Pipeline.IR.lowerModel plain 2).isNone do
      throw (IO.userError "scalar lowering lost the constraint or frame check")
    let some p := Pipeline.IR.lowerModel plain 3 | throw (IO.userError "scalar companion refused")
    let .ok c := SpockIR.Ctx.load p | throw (IO.userError "scalar IR load failed")
    unless p.model.invariants == [1] && p.model.deadlock && p.model.terminal.isNone &&
        c.initStates.toOption == some [.int 0] do
      throw (IO.userError "scalar IR reset or settings changed")
    for n in [0,q] do
      let _ ← check "scalar" g n [q] false (report := false)
      let x := SpockIR.Val.int n
      unless (c.stateIn x).toOption == some true && (c.inModel x (.int q)).toOption == some true &&
          (c.predicate 1 x).toOption == some (decide (n < 2)) &&
          (c.successors x).toOption == some [.int q] do
        throw (IO.userError s!"wrong scalar expansion or predicate at {n} for {q}")
    for n in [SpockIR.i64max - 1,SpockIR.i64max] do
      let _ ← check "shadow overflow" g n [] true (report := false)
      let .error (.undefined reason) := c.successors (.int n)
        | throw (IO.userError "overwritten initializer lost its error")
      unless reason == "integer overflow: 9223372036854775808" do
        throw (IO.userError "wrong scalar overflow")
    let tr := [TypedTLA.Val.int q,.int 0]
    unless Pipeline.Witness.clean m tr && Pipeline.isTraceCB m tr &&
        !Pipeline.isTraceCB m [.int other,.int 0] &&
        Pipeline.Witness.replayNamedInvC m tr 0 == (q == 2) &&
        Pipeline.refuteCB m 16 == (q == 2) && Pipeline.verifyCK m 16 == (q == 1) do
      throw (IO.userError s!"wrong scalar replay for {q}")

/-- capture__demo.json from #273 at 35d1704b. The two compact exports differ
only at byte 457, the shadowing literal. -/
private def scalarBytes (q : Int) : String :=
  r#"{"actions":[{"body":{"Yield":{"kind":{"Struct":[1,[{"kind":{"Int":0},"span":{"file":0,"hi":80,"lo":79},"# ++
  r#""ty":1}]]},"span":{"file":0,"hi":82,"lo":72},"ty":2}},"locals":[],"name":"S::start","params":0,"# ++
  r#""span":{"file":0,"hi":84,"lo":50}},{"body":{"Let":{"local":1,"then":{"Let":{"local":2,"# ++
  r#""then":{"Yield":{"kind":{"Struct":[1,[{"kind":{"Local":2},"span":{"file":0,"hi":176,"lo":175},"ty":1}]]},"# ++
  r#""span":{"file":0,"hi":178,"lo":168},"ty":2}},"value":{"kind":{"Int":"# ++
  toString q ++
  r#"},"span":{"file":0,"hi":154,"lo":153},"ty":1}}},"value":{"kind":{"Binary":["Add","# ++
  r#"{"kind":{"Binary":["Add",{"kind":{"Field":[{"kind":{"Local":0},"span":{"file":0,"hi":132,"lo":128},"# ++
  r#""ty":2},0]},"span":{"file":0,"hi":134,"lo":128},"ty":1},{"kind":{"Int":1},"span":{"file":0,"hi":138,"# ++
  r#""lo":137},"ty":1}]},"span":{"file":0,"hi":138,"lo":128},"ty":1},{"kind":{"Int":1},"span":{"file":0,"# ++
  r#""hi":142,"lo":141},"ty":1}]},"span":{"file":0,"hi":142,"lo":128},"ty":1}}},"locals":[{"name":"self","# ++
  r#""span":{"file":0,"hi":105,"lo":101},"ty":2},{"name":"x","span":{"file":0,"hi":123,"lo":122},"ty":1},"# ++
  r#"{"name":"x","span":{"file":0,"hi":150,"lo":149},"ty":1}],"name":"S::step","params":1,"span":{"file":0,"# ++
  r#""hi":233,"lo":89}}],"consts":[],"files":["capture.spock"],"fns":[{"body":{"kind":{"Bool":true},"# ++
  r#""span":{"file":0,"hi":269,"lo":265},"ty":0},"locals":[{"name":"self","span":{"file":0,"hi":253,"lo":249},"# ++
  r#""ty":2}],"name":"S::allowed","params":1,"recursive":false,"ret":0,"span":{"file":0,"hi":271,"lo":238}},"# ++
  r#"{"body":{"kind":{"Binary":["Lt",{"kind":{"Field":[{"kind":{"Local":0},"span":{"file":0,"hi":304,"# ++
  r#""lo":300},"ty":2},0]},"span":{"file":0,"hi":306,"lo":300},"ty":1},{"kind":{"Int":2},"span":{"file":0,"# ++
  r#""hi":310,"lo":309},"ty":1}]},"span":{"file":0,"hi":310,"lo":300},"ty":0},"locals":[{"name":"self","# ++
  r#""span":{"file":0,"hi":288,"lo":284},"ty":2}],"name":"S::safe","params":1,"recursive":false,"ret":0,"# ++
  r#""span":{"file":0,"hi":312,"lo":276}}],"model":{"assumptions":[],"constraints":[0],"deadlock":true,"# ++
  r#""fairness":[],"init":0,"invariants":[1],"name":"demo","next":1,"properties":[],"span":{"file":0,"hi":482,"# ++
  r#""lo":366},"step_constraints":[],"step_properties":[],"symmetry":[],"view":null},"state":1,"# ++
  r#""types":[{"kind":{"Variant":[{"fields":[],"name":"A","span":{"file":0,"hi":12,"lo":11}},{"fields":[],"# ++
  r#""name":"B","span":{"file":0,"hi":16,"lo":15}}]},"name":"E","span":{"file":0,"hi":16,"lo":0}},"# ++
  r#"{"kind":{"Struct":[{"name":"n","span":{"file":0,"hi":34,"lo":28},"ty":1}]},"name":"S","span":{"file":0,"# ++
  r#""hi":36,"lo":17}}],"tys":["Bool","Int",{"Def":1}]}"#

private def scalarExport : IO Unit := do
  for (q,g,other) in [((2 : Int),letGraph true,1),(1,ScalarDemo.request 1,2)] do
    let bytes := scalarBytes q
    unless ScalarDemo.Export.check bytes == some q do
      throw (IO.userError "scalar export differs from the recognized program")
    let p ← IO.ofExcept (ScalarDemo.Export.decode bytes)
    let .ok c := SpockIR.Ctx.load p | throw (IO.userError "export refused")
    let s := ScalarDemo.Export.state
    unless c.initStates.toOption == some [s 0] && p.model.constraints == [0] &&
        p.model.invariants == [1] && p.fns.toList.map (·.name) == ["S::allowed","S::safe"] do
      throw (IO.userError "export reset or named predicates changed")
    for n in [0,q] do
      let _ ← check "struct export" g n [q] false (report := false)
      unless (c.stateIn (s n)).toOption == some true && (c.inModel (s n) (s q)).toOption == some true &&
          (c.predicate 1 (s n)).toOption == some (decide (n < 2)) &&
          (c.successors (s n)).toOption == some [s q] do
        throw (IO.userError s!"wrong struct expansion or predicate at {n} for {q}")
    for n in [SpockIR.i64max - 1,SpockIR.i64max] do
      let .error (.undefined reason) := c.successors (s n)
        | throw (IO.userError "export skipped the shadowed initializer")
      unless reason == "integer overflow: 9223372036854775808" do
        throw (IO.userError "wrong export overflow")
    let _ ← check "other graph" (ScalarDemo.request other) 0 [other] false (report := false)
    if ScalarDemo.Export.check bytes == some other || (c.successors (s 0)).toOption == some [s other] then
      throw (IO.userError "swapped graph matched this export")
    let plain := bytes.replace r#""constraints":[0]"# r#""constraints":[]"#
    let dropped ← IO.ofExcept (ScalarDemo.Export.decode plain)
    unless dropped.model.constraints.isEmpty && (ScalarDemo.Export.literal dropped).isNone do
      throw (IO.userError "export without allowed passed the constrained check")
    let wrong := bytes.replace r#""ty":2},0]}"# r#""ty":2},1]}"#
    let bad ← IO.ofExcept (ScalarDemo.Export.decode wrong)
    let .ok d := SpockIR.Ctx.load bad | throw (IO.userError "wrong-field export refused at load")
    unless (ScalarDemo.Export.literal bad).isNone && d.initStates.toOption == some [s 0] do
      throw (IO.userError "wrong field escaped recognition or changed reset")
    let .error (.unsupported "no field 1") := d.predicate 1 (s 0)
      | throw (IO.userError "wrong field did not fail in safe")
    let .error (.unsupported "no field 1") := d.successors (s 0)
      | throw (IO.userError "wrong field did not fail in step")

/-- Keep membership, error-free expansion and named refutation separate.
These accepted models have exactly one invariant, at index zero. -/
private def checkReplay (label : String) (m : Pipeline.Model) (tr : List TypedTLA.Val)
    (expected : Bool × Bool × Bool) (report := false) : IO Unit := do
  let actual := (Pipeline.isTraceCB m tr, Pipeline.Witness.clean m tr,
    Pipeline.Witness.replayNamedInvC m tr 0)
  unless actual == expected do
    throw (IO.userError s!"{label}: expected (trace, clean, named) {repr expected}, got {repr actual}")
  if Pipeline.Witness.replayNamedInvC m tr 1 then
    throw (IO.userError s!"{label}: replayed a missing invariant")
  if report then IO.println s!"{label} (trace, clean, named) = {repr actual}"

open ScalarDemo.Sites in
/-- Use finite replay and reflection on the same accepted scalar request.
Each copy consumes a source edge, even when the label repeats. -/
example (q : Int) (fit : Fragment.i64 q = true) (bad : 2 ≤ q)
    (k : Nat) (positive : 0 < k) (room : k ≤ 1 ∨ q ≤ SpockIR.i64max-2) :
    ∃ src t r, Corresponds (ScalarDemo.request q) src (letWrites true) t ∧
      Pipeline.Witness.replayNamedInvC t.model.M
        (List.replicate k (.int q) ++ [.int 0]) 0 = true ∧
      ScalarDemo.admitted src (initial src) (row "n" 0) ∧
      Composed.Prog.Steps (sourceLine src) (row "n" 0) (List.replicate k (.int q)) r ∧
      predicate src.layout src.invariant r = some false := by
  obtain ⟨src,v⟩ := (ScalarDemo.valid_iff q).mpr fit
  have input : Fragment.Valid (original.atFile .standard 42 .standard .standard ⟨112,233⟩ q)
      "demo" src := v
  obtain ⟨t,p⟩ := preserve_file input
  obtain ⟨u,c,_,_,reflect⟩ := (ScalarDemo.trace q).reflect_named v
  obtain ⟨_,_,_,_,_,_,_,left,_⟩ := p.translated
  have ⟨_,_,_,_,_,_,_,right,_⟩ := c
  obtain rfl := Except.ok.inj (left.symm.trans right)
  have hit := (p.finite_replay k).2.2
  simp only [decide_eq_true room,decide_eq_true positive,decide_eq_true (Int.not_lt.mpr bad)] at hit
  obtain ⟨_,ls,r,rev,reset,path,failed⟩ := reflect _ 0 hit
  have labels : List.replicate k (TypedTLA.Val.int q) = ls := by simpa using rev
  exact ⟨src,t,r,c,hit,reset,labels.symm ▸ path,failed⟩

/-- Replay lists are newest first. A violation in the middle does not
justify a safe endpoint. Repetition needs a real source edge. -/
private def namedReflection : IO Unit := do
  let lexical := graph [] letChoice
  let m ← check "lexical reset" lexical 0 [2,1,2,1] false (report := false)
  for n in [(1 : Int),2] do
    let _ ← check "lexical repeat" lexical n [2,1,2,1] false (report := false)
  let many := [TypedTLA.Val.int 2,.int 1,.int 1,.int 0]
  checkReplay "ordered repeat" m many (true,true,true) (report := true)
  checkReplay "safe final" m [.int 1,.int 2,.int 0] (true,true,false) (report := true)
  checkReplay "reversed repeat" m many.reverse (false,true,false) (report := true)
  checkReplay "earlier violation" m [.int 2,.int 1,.int 2,.int 0] (true,true,true)
  checkReplay "unknown interior" m [.int 2,.int 3,.int 0] (false,true,false)
  let single ← check "only two" (graph [] (choice Origin.onlyTwo)) 0 [2] false (report := false)
  checkReplay "unjustified stutter" single [.int 2,.int 0,.int 0] (false,true,false)
  checkReplay "noninteger origin" single [.int 2,.bool false,.int 0] (false,true,false)
  checkReplay "noninteger reset" single [.int 2,.bool false] (false,true,false)
  checkReplay "noninteger endpoint" single [.bool true,.int 0] (false,true,false)

  -- Swapping two labels moves q from the endpoint to an origin.
  -- Even when q + 1 + 1 overflows, the sibling yielding 2 survives.
  let top := SpockIR.i64max
  for (q,err) in [(top-2,false),(top-1,true),(top,true)] do
    let g := graph [] (withSiblings (ScalarDemo.stmts q))
    let full := [q,1,2,1]
    let t ← check "before overflow" g 0 full false (report := false)
    let _ ← check "clean origin" g 2 full false (report := false)
    let _ ← check "expand q" g q (if err then [1,2,1] else full) err (report := false)
    checkReplay s!"endpoint {q}" t [.int q,.int 2,.int 0] (true,true,true) (report := true)
    checkReplay s!"interior {q}" t [.int 2,.int q,.int 0] (true,!err,!err) (report := true)
    checkReplay s!"repeat after {q}" t [.int 2,.int 2,.int q,.int 0] (true,!err,!err)

/-- The first edge only expands reset. Every further copy expands q,
including when the overwritten initializer overflows there. -/
private def finiteScalar (m : Pipeline.Model) (q : Int) (safe complete : Bool) : IO Unit := do
  for k in [0,1,2,3,7] do
    let tr := List.replicate k (TypedTLA.Val.int q) ++ [.int 0]
    let ok := k ≤ 1 || complete
    checkReplay s!"finite q={q} copies={k}" m tr (ok,ok,ok && k != 0 && !safe)
  if q == 2 then
    -- Clean expansion alone cannot certify a trace, even with a violating head.
    checkReplay "empty" m [] (false,true,false)
    checkReplay "reversed" m [.int 0,.int 2] (false,true,false)
    checkReplay "wrong interior" m [.int 2,.int 1,.int 0] (false,true,false)
    checkReplay "missing reset" m [.int 2,.int 2] (false,true,false)

/-- Only 1 and 2 come from captures. The other cases vary the literal
in the Lean graph and IR test string, with the same fixed spans. -/
private def scalarRange : IO Unit := do
  let top := SpockIR.i64max
  for q in [SpockIR.i64min-1,top+1] do
    if (Fragment.bounded (ScalarDemo.request q) "demo").isSome then
      throw (IO.userError s!"out-of-range request passed for {q}")
  for (q,safe,complete) in [(SpockIR.i64min,true,true),(-1,true,true),(0,true,true),
      (1,true,true),(2,false,true),(3,false,true),(top-2,false,true),
      (top-1,false,false),(top,false,false)] do
    let g := ScalarDemo.request q
    let m ← check "first scalar edge" g 0 [q] false (report := false)
    finiteScalar m q safe complete
    let _ ← check "endpoint scalar edge" g q (if complete then [q] else []) (!complete)
      (report := false)
    let path := [TypedTLA.Val.int q,.int 0]
    let longer := TypedTLA.Val.int q :: path
    unless Pipeline.Witness.clean m path && Pipeline.isTraceCB m path &&
        Pipeline.Witness.replayNamedInvC m path 0 == !safe &&
        Pipeline.Witness.clean m longer == complete && Pipeline.isTraceCB m longer == complete &&
        Pipeline.verifyCK m 16 == safe && Pipeline.refuteCB m 16 == !safe do
      throw (IO.userError s!"wrong scalar replay boundary for {q}")
    let p ← IO.ofExcept (ScalarDemo.Export.decode (scalarBytes q))
    let .ok c := SpockIR.Ctx.load p | throw (IO.userError "scalar boundary load failed")
    let s := ScalarDemo.Export.state
    unless ScalarDemo.Export.literal p == some q && c.initStates.toOption == some [s 0] &&
        (c.successors (s 0)).toOption == some [s q] && (c.inModel (s 0) (s q)).toOption == some true &&
        (c.predicate 1 (s q)).toOption == some safe do
      throw (IO.userError s!"wrong scalar IR reset, first edge or named predicate for {q}")
    if complete then
      unless (c.successors (s q)).toOption == some [s q] && (c.inModel (s q) (s q)).toOption == some true do
        throw (IO.userError s!"missing admitted scalar loop for {q}")
    else
      let .error (.undefined "integer overflow: 9223372036854775808") := c.successors (s q)
        | throw (IO.userError s!"expected exact endpoint overflow for {q}")

private def scalarAt (input : Int → Graph) : IO Unit := do
  let top := SpockIR.i64max
  for q in [SpockIR.i64min-1,top+1] do
    if (Fragment.bounded (input q) "demo").isSome then
      throw (IO.userError "relocation admitted an out-of-range literal")
  for (q,safe,complete) in [(SpockIR.i64min,true,true),(0,true,true),(1,true,true),
      (2,false,true),(top-2,false,true),(top-1,false,false),(top,false,false)] do
    let g := input q
    let m ← check "relocated scalar reset" g 0 [q] false (report := false)
    finiteScalar m q safe complete
    let _ ← check "relocated scalar endpoint" g q (if complete then [q] else []) (!complete)
      (report := false)
    let _ ← check "relocated scalar shadow" g 7 [q] false (report := false)
    let path := [TypedTLA.Val.int q,.int 0]
    let longer := TypedTLA.Val.int q :: path
    unless Pipeline.Witness.clean m path && Pipeline.isTraceCB m path &&
        Pipeline.Witness.replayNamedInvC m path 0 == !safe &&
        Pipeline.Witness.clean m longer == complete && Pipeline.isTraceCB m longer == complete do
      throw (IO.userError s!"wrong relocated scalar witness for {q}")

section
open TypedTLA (Val)
open Pipeline (isTraceCB)
open Pipeline.Witness (clean replayNamedInvC)
open SpockIR (i64max)
open ScalarDemo (request)

open LexicalGuard.ThreeArm.File.Scan (sourceEndpoint sourceHit irEndpoint)

/-- Keep bare membership and replay visible even when cleanliness rejects
the path. On an admitted path compare deadlock, expansion error and the
named violation separately, including simultaneous endpoint failures. -/
private def checkEnd (label : String) (g : Graph) (tr : List Val)
    (member complete bare : Bool) (expected : Option (Bool × Bool × Bool)) : IO Unit := do
  let some src := Fragment.bounded g "demo" | throw (IO.userError s!"{label} invalid source")
  let .ok t := accept g "demo" | throw (IO.userError s!"{label} translation refused")
  let m := t.model.M
  let observed := (sourceEndpoint src tr).map fun r =>
    let out := expansion (successors src r)
    (out == some [], out.isNone, predicate src.layout src.invariant r == some false)
  let checked := if clean m tr && isTraceCB m tr then
      tr.head?.map fun s =>
        let out := m.evA (Pipeline.Model.env s) m.next
        (!out.2 && out.1.isEmpty, out.2, replayNamedInvC m tr 0)
    else none
  let failure := observed.any fun (dead, err, bad) => dead || err || bad
  unless m.deadlock && m.terminal.isNone && observed == expected && checked == expected &&
      isTraceCB m tr == member && clean m tr == complete && Pipeline.replayC m tr == bare &&
      (clean m tr && Pipeline.replayC m tr) == failure do
    throw (IO.userError s!"{label} endpoint mismatch {repr observed}, {repr checked}")
  IO.println s!"endpoint {label} {repr observed} member={member} clean={complete} replay={bare}"

private def finiteDeadlock : IO Unit := do
  let once := guarded untilOne
  let dirty := graph [] (choice Origin.middle)
  checkEnd "enabled" once [.int 0] true true false (some (false,false,false))
  checkEnd "first dead" once [.int 1,.int 0] true true true (some (true,false,false))
  checkEnd "false stutter" once [.int 1,.int 1,.int 0] false true false none
  checkEnd "reversed" once [.int 0,.int 1] false true false none
  checkEnd "empty" once [] false true false none
  checkEnd "wrong head" once [.bool true,.int 0] false true false none
  checkEnd "dirty endpoint" dirty [.int 0] true true true (some (false,true,false))
  checkEnd "dirty origin" dirty [.int 2,.int 0] true false true none
  checkEnd "dirty interior" dirty [.int 1,.int 2,.int 0] true false true none
  checkEnd "repeat violation" (graph [] letChoice) [.int 2,.int 1,.int 1,.int 0]
    true true true (some (false,false,true))
  checkEnd "earlier violation" (graph [] letChoice) [.int 1,.int 2,.int 0]
    true true false (some (false,false,false))
  checkEnd "overflow" (request i64max) [.int i64max,.int 0] true true true (some (false,true,true))
  checkEnd "past overflow" (request i64max) [.int i64max,.int i64max,.int 0] false false false none

/-- Compare the same destination via a clean prefix and via a failed
origin. Terminal overrides below are negative controls on typed copies
only. The accepted scalar model always checks deadlock without exemption. -/
private def reachableFailure : IO Unit := do
  let requestAt := fun q => graph [] (choice (Receiver.arms (Receiver.nearLimit q)))
  let g := requestAt i64max
  let one := [Val.int 1,.int 0]
  let via := Val.int 2 :: one
  let _ ← check "before overflow" g 0 [4,1,2,1] false
  let failed ← check "surviving siblings" g 1 [1,2,1] true
  let healthy ← check "last fitting addition" (requestAt (i64max-1)) 1 [4,1,2,1] false
  let empty ← check "blocked after step" (guarded untilOne) 1 [] false
  checkEnd "failed at one" g one true true true (some (false,true,false))
  checkEnd "direct two" g [.int 2,.int 0] true true true (some (false,true,true))
  checkEnd "two via failure" g via true false true none
  checkEnd "repeat via failure" g (.int 1 :: one) true false true none
  checkEnd "invented reset" g [.int 1,.int 0,.int 0] false true false none
  checkEnd "last fitting origin" (requestAt (i64max-1)) one true true false
    (some (false,false,false))
  checkEnd "two via clean" (requestAt (i64max-1)) via true true true (some (false,true,true))
  checkEnd "repeat via clean" (requestAt (i64max-1)) (.int 1 :: one) true true false
    (some (false,false,false))
  checkEnd "two fits" (requestAt (i64max-2)) via true true true (some (false,false,true))
  unless replayNamedInvC failed [.int 2,.int 0] 0 && !replayNamedInvC failed via 0 &&
      replayNamedInvC healthy via 0 do
    throw (IO.userError "named replay crossed a failed origin or lost a clean path")
  for (label,m,expected) in [("failed",failed,(true,true,true,true)),
      ("enabled",healthy,(false,false,false,false)),("empty",empty,(true,false,true,false))] do
    let exempt := {m with terminal := some (.boolLit true)}
    let denied := {m with terminal := some (.boolLit false)}
    let off := {m with deadlock := false}
    let results := (Pipeline.replayC m one, Pipeline.replayC exempt one,
      Pipeline.replayC denied one, Pipeline.replayC off one)
    unless m.deadlock && m.terminal.isNone && results == expected &&
        [m,exempt,denied,off].all (fun a => isTraceCB a one && clean a one &&
          !replayNamedInvC a one 0) do
      throw (IO.userError s!"{label} policy mismatch {repr results}")
    IO.println s!"reachable {label} (actual, exempt, denied, off) = {repr results}"

/-- The positive proof uses reachability, never a successful search.
Here the executable verdicts and individual paths check the boundary. -/
private def scalarSafety : IO Unit := do
  let g := ChoiceList.model (ChoiceList.cycleArms 1)
  let changed := ChoiceList.model (ChoiceList.cycleArms 2)
  let good ← check "cycle reset" g 0 [0,1,1] false
  let _ ← check "cycle return" g 1 [0,1,1] false
  let _ ← check "cycle last fitting" g (i64max-2) [0,1,1] false
  let _ ← check "cycle second overflow" g (i64max-1) [] true
  let _ ← check "cycle first overflow" g i64max [] true
  let bad ← check "changed sibling" changed 0 [0,1,2] false
  let dirty ← check "reach gap" (graph [] mixed) 0 [1] true
  let blocked ← check "reachable empty" (guarded untilOne) 1 [] false
  checkEnd "real cycle" g [.int 0,.int 1,.int 1,.int 0] true true false (some (false,false,false))
  checkEnd "unreachable overflow" g [.int i64max,.int 0] false true false none
  checkEnd "unreachable violation" g [.int 2,.int 0] false true false none
  checkEnd "added violation" changed [.int 2,.int 0] true true true (some (false,false,true))
  checkEnd "survivor gap" (graph [] mixed) [.int 1,.int 0] true false true none
  let .ok states := Pipeline.searchC good 16 | throw (IO.userError "cycle search failed")
  unless states == [.int 0,.int 1] && Pipeline.succsC good (.int 1) == [.int 0,.int 1,.int 1] &&
      !Pipeline.localCB good (.int i64max) && !Pipeline.isTraceCB good [.int i64max,.int 0] do
    throw (IO.userError "cycle reachability or unreachable failure changed")
  for (label,m,expected) in [("cycle",good,true),("sibling",bad,false),
      ("survivor",dirty,false),("empty",blocked,false)] do
    let verified := Pipeline.verifyCK m 16
    let refuted := Pipeline.refuteCB m 16
    unless verified == expected && refuted == !expected do
      throw (IO.userError s!"{label} unexpected constrained checks {verified}, {refuted}")
    IO.println s!"safety {label} verify={verified} refute={refuted}"

private def nestedReturn (n : Nat) : SExpr :=
  (List.range n).foldl (fun e i => ChoiceList.anyAt ⟨149-i,161+i⟩ [e]) (result 150 1)

private def manyReturns (n : Nat) :=
  graph [] (choice ((List.range n).map fun i => result (115+10*i) (i : Int)))

private def directSafety : IO Unit := do
  let requestAt := fun q => graph [] (choice (DirectSafety.touching q))
  let good ← check "direct nested" (requestAt 0) 0 [0,1,0,1] false
  let _ ← check "direct no implicit let" (requestAt 0) i64max [0,1,0,1] false
  let bad ← check "direct changed sum" (requestAt 1) 0 [0,2,0,1] false
  let dirty ← check "direct overflow" (requestAt i64max) 0 [0,0,1] true
  let _ ← check "direct last fitting" (requestAt (i64max-1)) 1 [0,i64max,0,1] false
  checkEnd "direct invariant" (requestAt 1) [.int 2,.int 0] true true true (some (false,false,true))
  checkEnd "direct incomplete" (requestAt i64max) [.int 1,.int 0] true false true none
  for (label,m,expected) in [("closed",good,true),("unsafe",bad,false),("overflow",dirty,false)] do
    let verified := Pipeline.verifyCK m 16
    let refuted := Pipeline.refuteCB m 16
    unless verified == expected && refuted == !expected do
      throw (IO.userError s!"{label} direct safety mismatch")
    IO.println s!"direct {label} verify={verified} refute={refuted}"
  let exactDepth := graph [] (choice [nestedReturn 9])
  let _ ← check "direct depth 16" exactDepth 0 [1] false
  let _ ← check "direct eight arms" (manyReturns 8) 0 [0,1,2,3,4,5,6,7] false
  let deep := graph [] (choice [nestedReturn 10])
  let overlap := graph [] (choice ((DirectSafety.touching 0).set 2 (result 169 1)))
  let some short := Fragment.read exactDepth "demo" | throw (IO.userError "depth 16 unreadable")
  let some tall := Fragment.read deep "demo" | throw (IO.userError "depth 17 unreadable")
  let some shifted := Fragment.read overlap "demo" | throw (IO.userError "overlap unreadable")
  unless short.size.depth == 16 && tall.size.depth == 17 && tall.size.nodes ≤ 256 &&
      Fragment.wellFormed deep && (Fragment.bounded deep "demo").isNone &&
      shifted.size.depth ≤ 16 && shifted.size.nodes ≤ 256 && !Fragment.wellFormed overlap &&
      (Fragment.bounded overlap "demo").isNone && Fragment.wellFormed (manyReturns 9) &&
      (Fragment.read (manyReturns 9) "demo").isNone do
    throw (IO.userError "direct depth, overlap or arity discriminator failed")
  IO.println "direct rejected depth 17, overlapping sibling and ninth arm = true"

/-- Re-read the actual receiver on a reached state. Both complete reset
lists satisfy the invariant, including the one leading to underflow. -/
private def receiverSafety : IO Unit := do
  let low := SpockIR.i64min
  let graphAt := ReceiverSafety.request
  let good ← check "receiver reset" (graphAt 0 1) 0 [0,1] false
  let _ ← check "receiver duplicate" (graphAt 0 1) 1 [1,1] false
  let _ ← check "receiver signed reset" (graphAt low 1) 0 [low,1] false
  let under ← check "receiver reached underflow" (graphAt low 1) low [1] true
  let _ ← check "receiver lower edge" (graphAt (-1) 1) (low+1) [low,1] false
  let _ ← check "receiver below edge" (graphAt (-1) 1) low [1] true
  let _ ← check "receiver upper edge" (graphAt 1 1) (i64max-1) [i64max,1] false
  let _ ← check "receiver above edge" (graphAt 1 1) i64max [1] true
  let bad ← check "receiver bad sibling" (graphAt 0 2) 0 [0,2] false
  checkEnd "receiver second step" (graphAt 1 1) [.int 2,.int 1,.int 0]
    true true true (some (false,false,true))
  checkEnd "receiver failure" (graphAt low 1) [.int low,.int 0]
    true true true (some (false,true,false))
  checkEnd "receiver dirty survivor" (graphAt low 1) [.int 1,.int low,.int 0]
    true false false none
  for (label,m,expected) in [("stationary",good,true),("underflow",under,false),("sibling",bad,false)] do
    let verified := Pipeline.verifyCK m 16
    let refuted := Pipeline.refuteCB m 16
    unless verified == expected && refuted == !expected do
      throw (IO.userError s!"{label} receiver verdict mismatch")
    IO.println s!"receiver {label} verify={verified} refute={refuted}"
  let .ok st := Pipeline.Surface.Front.run (graphAt 0 1) "demo"
    | throw (IO.userError "receiver front refused")
  let cx := Fragment.Capture.stepCx st
  let some (.def_ owner) := cx.tyAtRec 0 ⟨128,132⟩ | throw (IO.userError "receiver not recorded")
  let some (.def_ recId) := cx.tyAtRec 0 ⟨121,159⟩ | throw (IO.userError "return not recorded")
  let some .int := cx.tyAtRec 0 ⟨128,134⟩ | throw (IO.userError "missing receiver projection")
  unless owner == recId do throw (IO.userError "receiver owner changed")
  let corrupt := { st with tyAt := st.tyAt.insert (0,128,132) .int }
  let .error _ := trFull corrupt | throw (IO.userError "integer receiver accepted")
  let wrong : SExpr := .mk (.binary .add
    (.mk (.field (.mk .selfValue ⟨128,132⟩) (Fragment.Witness.ident "m" 133)) ⟨128,134⟩)
    (.mk (.int 0) ⟨137,157⟩)) ⟨128,157⟩
  let badField := graph [] (choice [Fragment.Witness.ret 121 159 wrong,result 185 1])
  unless Fragment.wellFormed badField && (Fragment.bounded badField "demo").isNone do
    throw (IO.userError "wrong field discriminator failed")
  let .error _ := Pipeline.Surface.Front.run badField "demo"
    | throw (IO.userError "wrong receiver field checked")
  for q in [low-1,i64max+1] do
    for g in [graphAt q 1,graphAt 0 q] do
      unless Fragment.wellFormed g && (Fragment.bounded g "demo").isNone do
        throw (IO.userError "out-of-range receiver literal admitted")
  IO.println "receiver rejected corrupted owner, wrong field and out-of-range literals = true"

/-- Aggregation hides which branch failed. Inspect the retained actions before
combining them and check the concrete front-end visit sequence separately. -/
private def orderedReceiver : IO Unit := do
  let low := SpockIR.i64min
  let first := ReceiverSafety.ArmOrder.shiftFirst
  let last := ReceiverSafety.ArmOrder.literalFirst
  for (o,expected,sites) in [
      (first,[low+low,1],[(128,132),(128,134),(137,157),(128,157),(121,159),(192,193),(185,195)]),
      (last,[1,low+low],[(128,129),(121,131),(192,196),(192,198),(201,221),(192,221),(185,223)])] do
    let g := o.graphOf low 1
    let some src := Fragment.bounded g "demo" | throw (IO.userError "invalid ordered request")
    let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "ordered front refused")
    let writes := st.typed.toList.map fun (_,p,_) => (p.lo,p.hi)
    unless writes == [(79,80),(72,82)] ++ sites ++
        [(265,269),(300,304),(300,306),(309,310),(300,310)] do
      throw (IO.userError s!"ordered recordings changed {writes}")
    let .ok t := accept g "demo" | throw (IO.userError "ordered translation refused")
    let m := t.model.M
    let .any acts := m.next | throw (IO.userError "lost ordered choice")
    let a := (o.steps low 1).map (action src.layout true 15 (receiver "n" low))
    let b := acts.map (m.evA (targetEnv low))
    unless decide (a = expected.map Order.raw) && decide (b = expected.map Order.typed) do
      throw (IO.userError "wrong ordered branch outcomes")
    IO.println s!"ordered receiver {sites} errors={b.map Prod.snd}"
  let graphAt := last.graphOf
  let good ← check "literal first reset" (graphAt 0 1) 0 [1,0] false
  let _ ← check "literal first duplicate" (graphAt 0 1) 1 [1,1] false
  let _ ← check "literal first signed" (graphAt low 1) 0 [1,low] false
  let bad ← check "literal first underflow" (graphAt low 1) low [1] true
  let _ ← check "literal first upper edge" (graphAt 1 1) (i64max-1) [1,i64max] false
  let _ ← check "literal first overflow" (graphAt 1 1) i64max [1] true
  checkEnd "literal first failure" (graphAt low 1) [.int low,.int 0]
    true true true (some (false,true,false))
  checkEnd "literal first dirty survivor" (graphAt low 1) [.int 1,.int low,.int 0]
    true false false none
  unless Pipeline.verifyCK good 16 && Pipeline.refuteCB bad 16 do
    throw (IO.userError "literal first verdict mismatch")
  let .ok st := Pipeline.Surface.Front.run (graphAt 0 1) "demo"
    | throw (IO.userError "literal first front refused")
  let some (.def_ _) := (Fragment.Capture.stepCx st).tyAtRec 0 ⟨192,196⟩
    | throw (IO.userError "missing second receiver")
  let corrupt := { st with tyAt := st.tyAt.insert (0,192,196) .int }
  let .error _ := trFull corrupt | throw (IO.userError "integer second receiver accepted")
  let reversed := graph [] (choice (first.steps 0 1).reverse)
  unless (Fragment.read reversed "demo").isSome && !Fragment.wellFormed reversed &&
      (Fragment.bounded reversed "demo").isNone do
    throw (IO.userError "unrelocated reversal discriminator failed")
  IO.println "literal first verdicts, corrupted second receiver and reversed placement checked = true"

open ReceiverSafety.Flat in
private def flatReceiver : IO Unit := do
  let low := SpockIR.i64min
  let middleBad := middle low
  let eight := fun b => modelOf [.lit 115 1,.lit 125 0,.shift 135 0,.lit 173 1,
    .lit 183 0,.lit 193 1,.lit 203 1,.lit 219 b]
  let double : List ReceiverSafety.Flat.Arm :=
    [.lit 115 1,.shift 125 1,.lit 163 0,.shift 173 2,.lit 211 1]
  let _ ← check "flat singleton" (modelOf [.shift 191 0]) 1 [1] false
  let good ← check "flat eight" (eight 0) 0 [1,0,0,1,0,1,1,0] false
  let last ← check "flat eighth violation" (eight 2) 0 [1,0,0,1,0,1,1,2] false
  let bad ← check "flat middle reset" (modelOf middleBad) 0 [1,low,1] false
  let _ ← check "flat middle underflow" (modelOf middleBad) low [1,1] true
  let _ ← check "flat one overflow" (modelOf double) (i64max-1) [1,i64max,0,1] true
  let _ ← check "flat two overflows" (modelOf double) i64max [1,0,1] true
  for (xs,n,expected) in [(middleBad,low,[1,low+low,1]),
      (double,i64max-1,[1,i64max,0,i64max+1,1]),(double,i64max,[1,i64max+1,0,i64max+2,1])] do
    let g := modelOf xs
    let some src := Fragment.bounded g "demo" | throw (IO.userError "invalid flat request")
    let .ok t := accept g "demo" | throw (IO.userError "flat translation refused")
    let m := t.model.M
    let .any acts := m.next | throw (IO.userError "lost flat choice")
    let a := (xs.map ReceiverSafety.Flat.Arm.code).map (action src.layout true 15 (receiver "n" n))
    let b := acts.map (m.evA (targetEnv n))
    unless decide (a = expected.map Order.raw) && decide (b = expected.map Order.typed) do
      throw (IO.userError "flat error position mismatch")
    IO.println s!"flat n={n} errors={b.map Prod.snd}"
  checkEnd "flat middle failure" (modelOf middleBad) [.int low,.int 0]
    true true true (some (false,true,false))
  checkEnd "flat dirty duplicate" (modelOf middleBad) [.int 1,.int low,.int 0]
    true false false none
  for (label,m,expected) in [("eight",good,true),("eighth",last,false),("middle",bad,false)] do
    let verified := Pipeline.verifyCK m 16
    let refuted := Pipeline.refuteCB m 16
    unless verified == expected && refuted == !expected do
      throw (IO.userError s!"{label} flat verdict mismatch")
    IO.println s!"flat {label} verify={verified} refute={refuted}"
  let .ok st := Pipeline.Surface.Front.run (modelOf double) "demo"
    | throw (IO.userError "flat front refused")
  let writes := st.typed.toList.map fun (_,p,_) => (p.lo,p.hi)
  unless writes == [(79,80),(72,82),(122,123),(115,125),
      (132,136),(132,138),(141,161),(132,161),(125,163),(170,171),(163,173),
      (180,184),(180,186),(189,209),(180,209),(173,211),(218,219),(211,221),
      (265,269),(300,304),(300,306),(309,310),(300,310)] do
    throw (IO.userError s!"flat recording order mismatch {writes}")
  for p in [132,180] do
    let some (.def_ _) := (Fragment.Capture.stepCx st).tyAtRec 0 ⟨p,p+4⟩
      | throw (IO.userError "missing flat receiver")
    let corrupt := { st with tyAt := st.tyAt.insert (0,p,p+4) .int }
    let .error _ := trFull corrupt | throw (IO.userError "corrupt flat receiver translated")
  let nine := modelOf ((List.range 9).map fun i => .lit (115+10*i) 0)
  unless Fragment.wellFormed nine && (Fragment.bounded nine "demo").isNone do
    throw (IO.userError "flat arity bound failed")
  for g in [modelOf [.lit 115 0,.shift 124 1],modelOf [.shift 192 0]] do
    unless (Fragment.read g "demo").isSome && !Fragment.wellFormed g &&
        (Fragment.bounded g "demo").isNone do
      throw (IO.userError "flat placement bound failed")
  IO.println "flat ordered visits, both receiver hits, ninth arm, overlap and end checks = true"

private def receiverDepth : Nat → SExpr
  | 0 => ReceiverSafety.shifted 130 0
  | d+1 => ChoiceList.anyAt ⟨129-d,169+d⟩ [receiverDepth d]

open ChoiceList (anyAt) in
open ReceiverSafety (shifted) in
private def nestedReceiver : IO Unit := do
  let low := SpockIR.i64min
  let arms := ReceiverSafety.Flat.nested low
  let g := graph [] (choice arms)
  let bad ← check "nested receiver reset" g 0 [1,low,1,0] false
  let _ ← check "nested receiver reached" g low [1,1,0] true
  let some src := Fragment.bounded g "demo" | throw (IO.userError "nested source refused")
  let .any [a,.any [b,c],d] := bad.next | throw (IO.userError "inner choice lost")
  let before := ReceiverSafety.Flat.events src.layout low 15 arms
  let after := [a,b,c,d].map (bad.evA (targetEnv low))
  let expected := [1,low+low,1,0]
  unless decide (before = expected.map Order.raw) && decide (after = expected.map Order.typed) do
    throw (IO.userError "nested middle error displaced")
  IO.println s!"nested middle errors={after.map Prod.snd}"
  checkEnd "nested receiver failure" g [.int low,.int 0] true true true (some (false,true,false))
  checkEnd "nested dirty survivor" g [.int 1,.int low,.int 0] true false false none
  let double := [anyAt ⟨115,198⟩ [shifted 116 1,anyAt ⟨154,197⟩ [shifted 155 2]],result 198 1]
  let h := graph [] (choice double)
  let both ← check "nested one overflow" h (i64max-1) [i64max,1] true
  let _ ← check "nested two overflows" h i64max [1] true
  let some inner := Fragment.bounded h "demo" | throw (IO.userError "nested shifts refused")
  let .any [.any [x,.any [y]],z] := both.next | throw (IO.userError "second choice lost")
  for (n,values) in [(i64max-1,[i64max,i64max+1,1]),(i64max,[i64max+1,i64max+2,1])] do
    let leaves := [x,y,z].map (both.evA (targetEnv n))
    unless decide (ReceiverSafety.Flat.events inner.layout n 15 double = values.map Order.raw) &&
        decide (leaves = values.map Order.typed) do
      throw (IO.userError "nested shift errors displaced")
    IO.println s!"nested shifts n={n} errors={leaves.map Prod.snd}"
  let .ok st := Pipeline.Surface.Front.run h "demo" | throw (IO.userError "nested front refused")
  let writes := st.typed.toList.map fun (_,p,_) => (p.lo,p.hi)
  unless writes == [(79,80),(72,82),(123,127),(123,129),(132,152),(123,152),(116,154),
      (162,166),(162,168),(171,191),(162,191),(155,193),(205,206),(198,208),
      (265,269),(300,304),(300,306),(309,310),(300,310)] do
    throw (IO.userError s!"nested recording order mismatch {writes}")
  for p in [123,162] do
    let some (.def_ _) := (Fragment.Capture.stepCx st).tyAtRec 0 ⟨p,p+4⟩
      | throw (IO.userError "missing nested receiver")
    let corrupt := { st with tyAt := st.tyAt.insert (0,p,p+4) .int }
    let .error _ := trFull corrupt | throw (IO.userError "corrupt nested receiver translated")
  let chain := fun depth => graph [] (choice [receiverDepth depth])
  let deep ← check "nested depth limit" (chain 7) 1 [1] false
  let child := fun b => graph [] (choice [anyAt ⟨115,170⟩
    [anyAt ⟨116,158⟩ [shifted 117 0],result 158 b],shifted 170 0])
  let good ← check "nested safe" (child 1) 0 [0,1,0] false
  let last ← check "nested literal violation" (child 2) 0 [0,2,0] false
  for (label,m,safe) in [("steady",good,true),("literal",last,false),
      ("underflow",bad,false),("depth",deep,true)] do
    let verified := Pipeline.verifyCK m 16
    let refuted := Pipeline.refuteCB m 16
    unless verified == safe && refuted == !safe do
      throw (IO.userError s!"{label} nested verdict mismatch")
    IO.println s!"nested {label} verify={verified} refute={refuted}"
  let group := fun count => graph [] (choice [anyAt ⟨115,219⟩
    ((List.range count).map fun i => result (116+10*i) 0)])
  let _ ← check "nested eighth arm" (group 8) 0 [0,0,0,0,0,0,0,0] false
  for invalid in [chain 8,group 9] do
    unless Fragment.wellFormed invalid && (Fragment.bounded invalid "demo").isNone do
      throw (IO.userError "nested source budget admitted")
  let tight := graph [] (choice [anyAt ⟨115,154⟩ [shifted 116 0]])
  unless (Fragment.read tight "demo").isSome && !Fragment.wellFormed tight &&
      (Fragment.bounded tight "demo").isNone do
    throw (IO.userError "nested strict containment lost")
  IO.println "nested recordings, receiver hits, depth, arity and containment checked = true"

open ReceiverSafety.GuardedShift (modelOf steps) in
private def guardedShift : IO Unit := do
  let g := modelOf SpockIR.i64min
  let low ← check "guarded reset" g 0 [-3,1] false
  let _ ← check "guarded reached underflow" g (-3) [-3,1] true
  let _ ← check "guarded second addition" g (i64max-1) [-3,1] true
  let _ ← check "guarded first addition" g i64max [-3,1] true
  let some src := Fragment.bounded g "demo" | throw (IO.userError "guarded source refused")
  let .any [a,b,c] := low.next | throw (IO.userError "guarded arms lost")
  for (n,err) in [(0,false),(-3,true),(i64max-1,true),(i64max,true)] do
    let pre := (steps SpockIR.i64min).map (action src.layout true 15 (receiver "n" n))
    let post := [a,b,c].map (low.evA (targetEnv n))
    unless decide (pre = [([row "n" (-3)],false),([],err),([row "n" 1],false)]) &&
        decide (post = [([.int (-3)],false),([],err),([.int 1],false)]) do
      throw (IO.userError "guarded disabled or error arm displaced")
    IO.println s!"guarded n={n} errors={post.map Prod.snd}"
  checkEnd "guarded underflow" g [.int (-3),.int 0] true true true (some (false,true,false))
  checkEnd "guarded dirty survivor" g [.int 1,.int (-3),.int 0] true false false none
  let edge ← check "guarded safe duplicate" (modelOf 4) (-3) [-3,1,1] false
  let _ ← check "guarded false suppresses overflow" (modelOf i64max) 1 [-3,1] false
  let strict ← check "guarded strict equality" (modelOf 1) (-2) [-3,1] false
  checkEnd "guarded enabled then disabled" (modelOf 1) [.int (-2),.int (-3),.int 0]
    true true false (some (false,false,false))
  let bad ← check "guarded unsafe shift" (modelOf 5) (-3) [-3,2,1] false
  checkEnd "guarded named violation" (modelOf 5) [.int 2,.int (-3),.int 0]
    true true true (some (false,false,true))
  checkEnd "guarded no shortcut" (modelOf 5) [.int 2,.int 0] false true false none
  for (label,m,safe) in [("strict",strict,true),("upper",edge,true),
      ("violation",bad,false),("underflow",low,false)] do
    let verified := Pipeline.verifyCK m 16
    let refuted := Pipeline.refuteCB m 16
    unless verified == safe && refuted == !safe do
      throw (IO.userError s!"{label} guarded verdict mismatch")
    IO.println s!"guarded {label} verify={verified} refute={refuted}"
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "guarded front refused")
  let writes := st.typed.toList.map fun (_,p,_) => (p.lo,p.hi)
  unless writes == [(79,80),(72,82),(122,123),(115,125),(128,132),(128,134),(137,138),
      (141,142),(128,142),(145,146),(128,146),(160,164),(160,166),(169,189),(160,189),
      (153,191),(201,202),(194,204),(265,269),(300,304),(300,306),(309,310),(300,310)] do
    throw (IO.userError s!"guarded recording order mismatch {writes}")
  for p in [128,160] do
    let some (.def_ _) := (Fragment.Capture.stepCx st).tyAtRec 0 ⟨p,p+4⟩
      | throw (IO.userError "missing guarded receiver")
    let corrupt := { st with tyAt := st.tyAt.insert (0,p,p+4) .int }
    let .error _ := trFull corrupt | throw (IO.userError "corrupt guarded receiver translated")
  IO.println "guarded recordings and both receiver hits checked = true"

open ReceiverSafety.Flat.Gated (modelOf exampleTree sourceEvents targetEvents) in
open ReceiverSafety (shifted) in
private def gatedForest : IO Unit := do
  let low := SpockIR.i64min
  let es := exampleTree low
  let g := modelOf es
  let m ← check "gated forest reset" g 0 [-3,1] false
  let _ ← check "gated forest underflow" g (-3) [-3,1,1,1] true
  let _ ← check "gated forest second sum" g (i64max-1) [-3,1] true
  let _ ← check "gated forest first sum" g i64max [-3,1] true
  let some src := Fragment.bounded g "demo" | throw (IO.userError "gated source refused")
  let .any [a,.req guard (.any [x,.any [y,z]]),b] := m.next
    | throw (IO.userError "gated nesting lost")
  for (n,values) in [(0,[]),(-3,[1,low-3,1]),(i64max-1,[i64max+1]),(i64max,[i64max+1])] do
    let before := sourceEvents src.layout es n
    let after := targetEvents m.cfg guard [x,y,z] n
    unless decide (before = values.map Order.raw) && decide (after = values.map Order.typed) &&
        decide (m.evA (targetEnv n) a = ([.int (-3)],false)) &&
        decide (m.evA (targetEnv n) b = ([.int 1],false)) do
      throw (IO.userError s!"gated event mismatch at {n}")
    IO.println s!"gated n={n} events={after.length} errors={after.map Prod.snd} matched=true"
  checkEnd "gated forest failure" g [.int (-3),.int 0] true true true (some (false,true,false))
  checkEnd "gated forest dirty survivor" g [.int 1,.int (-3),.int 0] true false false none
  let safe ← check "gated forest duplicates" (modelOf (exampleTree 4)) (-3) [-3,1,1,1,1] false
  let strict := modelOf (exampleTree 1)
  let edge ← check "gated equality" strict (-2) [-3,1] false
  checkEnd "gated boundary" strict [.int (-2),.int (-3),.int 0] true true false
    (some (false,false,false))
  let .any [l,.req (.lt p q) body,r] := edge.next | throw (IO.userError "gated comparison lost")
  let changed := edge.evA (targetEnv (-2)) (.any [l,.req (.le p q) body,r])
  unless decide (changed = ([-3,1,-1,1,1].map Val.int,false)) do
    throw (IO.userError "gated comparison mutation missed")
  IO.println "gated non-strict mutation adds [1,-1,1] at -2 = true"
  let bad := modelOf (exampleTree 5)
  let high ← check "gated forest shift violation" bad (-3) [-3,1,2,1,1] false
  checkEnd "gated named violation" bad [.int 2,.int (-3),.int 0] true true true
    (some (false,false,true))
  let pair := fun b => modelOf [result 152 b,shifted 162 4]
  let again ← check "gated reentry" (pair (-5)) (-5) [-3,-5,-1,1] false
  checkEnd "gated leaf reentry" (pair (-5)) [.int (-1),.int (-5),.int (-3),.int 0]
    true true false (some (false,false,false))
  let lit ← check "gated literal violation" (pair 2) (-3) [-3,2,1,1] false
  for (label,t,ok) in [("repeat",again,true),("upper",safe,true),("literal",lit,false),
      ("shift",high,false),("error",m,false)] do
    let verified := Pipeline.verifyCK t 16
    let refuted := Pipeline.refuteCB t 16
    unless verified == ok && refuted == !ok do
      throw (IO.userError s!"{label} gated verdict mismatch")
    IO.println s!"gated {label} verify={verified} refute={refuted}"
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "gated front refused")
  let writes := st.typed.toList.map fun (_,p,_) => (p.lo,p.hi)
  unless writes == [(79,80),(72,82),(122,123),(115,125),(128,132),(128,134),(137,138),
      (141,142),(128,142),(145,146),(128,146),(159,160),(152,162),(170,174),(170,176),
      (179,199),(170,199),(163,201),(208,209),(201,211),(226,227),(219,229),
      (265,269),(300,304),(300,306),(309,310),(300,310)] do
    throw (IO.userError s!"gated recordings mismatch {writes}")
  for p in [128,170] do
    let some (.def_ _) := (Fragment.Capture.stepCx st).tyAtRec 0 ⟨p,p+4⟩
      | throw (IO.userError "missing gated receiver")
    let corrupt := { st with tyAt := st.tyAt.insert (0,p,p+4) .int }
    let .error _ := trFull corrupt | throw (IO.userError "corrupt gated receiver translated")
  for invalid in [modelOf [result 152 1,shifted 161 4],modelOf [shifted 180 4]] do
    unless (Fragment.read invalid "demo").isSome && !Fragment.wellFormed invalid &&
        (Fragment.bounded invalid "demo").isNone do
      throw (IO.userError "gated overlap or endpoint admitted")
  IO.println "gated recordings, both receivers, overlap and strict containment checked = true"

open ReceiverSafety.Flat.Gated (modelOf twins sourceEvents targetEvents) in
open ReceiverSafety (shifted shiftSite) in
private def twinShifts : IO Unit := do
  let low := SpockIR.i64min
  let g := modelOf (twins low)
  let m ← check "twins reset" g 0 [-3,1] false
  let _ ← check "twins underflow" g (-3) [-3,1,1] true
  let _ ← check "twins second sum" g (i64max-1) [-3,1] true
  let _ ← check "twins first sum" g i64max [-3,1] true
  let events := fun (es : List Expr) (t : Pipeline.Model) (n : Int) (values : List Int) => do
    let some src := Fragment.bounded (modelOf es) "demo" | throw (IO.userError "twins source refused")
    let .any [_,.req guard (.any arms),_] := t.next | throw (IO.userError "twins guard lost")
    let leaves := match arms with
      | [x,.any [y]] => [x,y]
      | _ => arms
    let before := sourceEvents src.layout es n
    let after := targetEvents t.cfg guard leaves n
    unless decide (before = values.map Order.raw) && decide (after = values.map Order.typed) do
      throw (IO.userError s!"twins event mismatch at {n}")
    IO.println s!"twins n={n} events={after.length} errors={after.map Prod.snd} matched=true"
  let .any [_,.req _ (.any [_,.any [_]]),_] := m.next | throw (IO.userError "twins nesting lost")
  events (twins low) m 0 []
  events (twins low) m (-3) [1,low-3]
  events (twins low) m (i64max-1) [i64max+1]
  let reverseOrder := [shifted 152 low,shiftSite 190 0 4]
  let rev ← check "twins reversed" (modelOf reverseOrder) (-3) [-3,1,1] true
  events reverseOrder rev (-3) [low-3,1]
  let three := [shiftSite 152 1 (-1),shiftSite 172 1 (-2),shiftSite 192 0 4]
  let many ← check "twins two failures" (modelOf three) low [-3,low+4,1] true
  events three many low [low-1,low-2,low+4]
  checkEnd "twins failure" g [.int (-3),.int 0] true true true (some (false,true,false))
  checkEnd "twins dirty survivor" g [.int 1,.int (-3),.int 0] true false false none
  let safe ← check "twins duplicates" (modelOf (twins 4)) (-3) [-3,1,1,1] false
  let strict := modelOf (twins 1)
  let edge ← check "twins equality" strict (-2) [-3,1] false
  checkEnd "twins boundary" strict [.int (-2),.int (-3),.int 0] true true false
    (some (false,false,false))
  let .any [l,.req (.lt p q) body,r] := edge.next | throw (IO.userError "twins comparison lost")
  let changed := edge.evA (targetEnv (-2)) (.any [l,.req (.le p q) body,r])
  unless decide (changed = ([-3,2,-1,1].map Val.int,false)) do
    throw (IO.userError "twins comparison mutation missed")
  IO.println "twins non-strict mutation adds [2,-1] at -2 = true"
  let bad := modelOf (twins 5)
  let high ← check "twins violation" bad (-3) [-3,1,2,1] false
  checkEnd "twins named violation" bad [.int 2,.int (-3),.int 0] true true true
    (some (false,false,true))
  for (label,t,ok) in [("upper",safe,true),("shift",high,false),("error",m,false)] do
    let verified := Pipeline.verifyCK t 16
    let refuted := Pipeline.refuteCB t 16
    unless verified == ok && refuted == !ok do
      throw (IO.userError s!"{label} twins verdict mismatch")
    IO.println s!"twins {label} verify={verified} refute={refuted}"
  let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "twins front refused")
  let writes := st.typed.toList.map fun (_,p,_) => (p.lo,p.hi)
  unless writes == [(79,80),(72,82),(122,123),(115,125),(128,132),(128,134),(137,138),
      (141,142),(128,142),(145,146),(128,146),(159,163),(159,165),(168,169),(159,169),
      (152,171),(179,183),(179,185),(188,208),(179,208),(172,210),(226,227),(219,229),
      (265,269),(300,304),(300,306),(309,310),(300,310)] do
    throw (IO.userError s!"twins recordings mismatch {writes}")
  for p in [128,159,179] do
    let some (.def_ _) := (Fragment.Capture.stepCx st).tyAtRec 0 ⟨p,p+4⟩
      | throw (IO.userError "missing twins receiver")
    let corrupt := { st with tyAt := st.tyAt.insert (0,p,p+4) .int }
    let .error _ := trFull corrupt | throw (IO.userError "corrupt twins receiver translated")
  for invalid in [modelOf [shifted 152 low,shiftSite 189 0 4],
      modelOf [shifted 152 low,shifted 190 4]] do
    unless (Fragment.read invalid "demo").isSome && !Fragment.wellFormed invalid &&
        (Fragment.bounded invalid "demo").isNone do
      throw (IO.userError "twins overlap or fixed widths admitted")
  IO.println "twins recordings, three receivers, overlap and fixed widths checked = true"

open ReceiverSafety.Flat.Recursive (nest exampleGraph exampleArms sourceEvents targetEvents) in
private def recursiveGuards : IO Unit := do
  let low := SpockIR.i64min
  let bad := exampleGraph (-2)
  let good := exampleGraph (-3)
  let m ← check "recursive reset" bad 0 [-3,1] false
  let _ ← check "recursive enabled" bad (-3) [-3,1,1,1] true
  let safe ← check "recursive disabled" good (-3) [-3,1,1,1] false
  let _ ← check "recursive unreachable" good (-4) [-3,1,1,1] true
  let _ ← check "recursive outer blocks true inner" (exampleGraph 1) 0 [-3,1] false
  let events := fun (b n : Int) (t : Pipeline.Model) (values : List Int) => do
    let some src := Fragment.bounded (exampleGraph b) "demo" | throw (IO.userError "recursive refusal")
    let .any arms := t.next | throw (IO.userError "recursive choice lost")
    let before := sourceEvents src.layout n 15 (exampleArms b)
    let after := targetEvents t.cfg n 15 arms
    unless decide (before = values.map Order.raw) && decide (after = values.map Order.typed) do
      throw (IO.userError s!"recursive event mismatch at {b}, {n}")
    IO.println s!"recursive b={b} n={n} errors={after.map Prod.snd} matched=true"
  events (-2) 0 m [-3,1]
  events (-2) (-3) m [-3,1,low-3,1,1]
  events (-3) (-3) safe [-3,1,1,1]
  events (-3) (-4) safe [-3,1,low-4,1,1]
  checkEnd "recursive underflow" bad [.int (-3),.int 0] true true true (some (false,true,false))
  checkEnd "recursive dirty survivor" bad [.int 1,.int (-3),.int 0] true false false none
  checkEnd "recursive clean survivor" good [.int 1,.int (-3),.int 0] true true false
    (some (false,false,false))
  checkEnd "recursive unreachable error" good [.int (-4),.int 0] false true false none
  let .any [l,.req (.lt u v) (.any [x,.req (.lt p q) body,y]),r] := safe.next
    | throw (IO.userError "recursive nesting lost")
  let changed := safe.evA (targetEnv (-3)) (.any [l,.req (.lt u v) (.any [x,.req (.le p q) body,y]),r])
  unless decide (changed = ([-3,1,1,1].map Val.int,true)) do
    throw (IO.userError "recursive inner comparison mutation missed")
  let outer := safe.evA (targetEnv 0) (.any [l,.req (.le u v) (.any [x,.req (.lt p q) body,y]),r])
  unless decide (outer = ([-3,1,1,1].map Val.int,false)) do
    throw (IO.userError "recursive outer comparison mutation missed")
  IO.println "recursive inner mutation changes only error, outer adds duplicates = true"
  let empty := graph [] (choice [nest 115 228 1 [nest 131 226 0 [result 147 2]]])
  let dead ← check "recursive deadlock" empty 0 [] false
  checkEnd "recursive no enabled arm" empty [.int 0] true true true (some (true,false,false))
  let more := graph [] (choice [nest 115 228 1 [nest 131 226 1 [result 147 2]]])
  let deep ← check "recursive two enabled" more 0 [2] false
  checkEnd "recursive named violation" more [.int 2,.int 0] true true true (some (true,false,true))
  for (label,t,ok) in [("disabled",safe,true),("enabled",m,false),("deadlock",dead,false),
      ("deep",deep,false)] do
    let verified := Pipeline.verifyCK t 16
    let refuted := Pipeline.refuteCB t 16
    unless verified == ok && refuted == !ok do
      throw (IO.userError s!"{label} recursive verdict mismatch")
    IO.println s!"recursive {label} verify={verified} refute={refuted}"
  let .ok st := Pipeline.Surface.Front.run bad "demo" | throw (IO.userError "recursive front refused")
  let writes := st.typed.toList.map fun (_,p,_) => (p.lo,p.hi)
  unless writes == [(79,80),(72,82),(122,123),(115,125),(127,131),(127,133),(136,138),
      (127,138),(148,149),(141,151),(153,157),(153,159),(162,164),(153,164),(174,178),
      (174,180),(183,203),(174,203),(167,205),(214,215),(207,217),(226,227),(219,229),
      (265,269),(300,304),(300,306),(309,310),(300,310)] do
    throw (IO.userError s!"recursive recordings mismatch {writes}")
  for p in [127,153,174] do
    let some (.def_ _) := (Fragment.Capture.stepCx st).tyAtRec 0 ⟨p,p+4⟩
      | throw (IO.userError "missing recursive receiver")
    let corrupt := { st with tyAt := st.tyAt.insert (0,p,p+4) .int }
    let .error _ := trFull corrupt | throw (IO.userError "corrupt recursive receiver translated")
  let overlap := graph [] (choice [nest 115 228 1 [nest 131 226 1 [result 146 2]]])
  let tooDeep := graph [] (choice [nest 115 228 1 [nest 131 226 1 [nest 147 224 1 [result 163 2]]]])
  let some deepSrc := Fragment.read tooDeep "demo" | throw (IO.userError "recursive depth unreadable")
  let some liveSrc := Fragment.bounded bad "demo" | throw (IO.userError "recursive example refused")
  IO.println s!"recursive nested depth={liveSrc.size.depth} third depth={deepSrc.size.depth}"
  unless deepSrc.size.depth > 16 && deepSrc.size.nodes ≤ 256 &&
      (Fragment.read overlap "demo").isSome && !Fragment.wellFormed overlap && Fragment.wellFormed tooDeep &&
      Fragment.wellFormed (exampleGraph (low-1)) &&
      [overlap,tooDeep,exampleGraph (low-1)].all (fun g => (Fragment.bounded g "demo").isNone) do
    throw (IO.userError "recursive placement, depth or literal boundary missed")
  IO.println "recursive recordings, receiver hits, placement, depth and range checked = true"

open ReceiverSafety.Flat.Recursive (nest guardedAt arithmeticGraph arithmeticArms sourceEvents targetEvents) in
private def arithmeticGuards : IO Unit := do
  let high := SpockIR.i64max
  let low := SpockIR.i64min
  let bad := arithmeticGraph high
  let good := arithmeticGraph (high-1)
  let m ← check "guard reset" bad 0 [1,1,1] false
  let _ ← check "guard overflow" bad 1 [1,1,1] true
  let safe ← check "guard fits" good 1 [1,1,1] false
  let _ ← check "guard outer blocks overflow" bad 2 [1,1] false
  let live ← check "guard takes body" (arithmeticGraph (-1)) 0 [1,1,2,3,1] false
  let _ ← check "guard equality" (arithmeticGraph (-1)) 1 [1,1,1] false
  let under ← check "guard underflow" (arithmeticGraph low) (-1) [1,1,1] true
  let events := fun (b n : Int) (t : Pipeline.Model) (values : List Int) => do
    let some src := Fragment.bounded (arithmeticGraph b) "demo" | throw (IO.userError "arithmetic refusal")
    let .any arms := t.next | throw (IO.userError "arithmetic choice lost")
    let before := sourceEvents src.layout n 15 (arithmeticArms b)
    let after := targetEvents t.cfg n 15 arms
    unless decide (before = values.map Order.raw) && decide (after = values.map Order.typed) do
      throw (IO.userError s!"arithmetic event mismatch at {b}, {n}")
    IO.println s!"arithmetic b={b} n={n} errors={after.map Prod.snd} matched=true"
  events high 0 m [1,1,1]
  events high 1 m [1,1,high+1,1]
  events high 2 m [1,1]
  events (high-1) 1 safe [1,1,1]
  events (-1) 0 live [1,1,2,3,1]
  events low (-1) under [1,1,low-1,1]
  checkEnd "guard failed at first successor" bad [.int 1,.int 0] true true true (some (false,true,false))
  checkEnd "guard dirty survivor" bad [.int 1,.int 1,.int 0] true false true none
  checkEnd "guard clean survivor" good [.int 1,.int 1,.int 0] true true false (some (false,false,false))
  checkEnd "guard named violation" (arithmeticGraph (-1)) [.int 2,.int 0] true true true
    (some (false,false,true))
  let .any [l,.req outer (.any [x,.req (.lt p q) body]),r] := live.next
    | throw (IO.userError "arithmetic nesting lost")
  let changed := live.evA (targetEnv 1) (.any [l,.req outer (.any [x,.req (.le p q) body]),r])
  unless decide (changed = ([1,1,2,3,1].map Val.int,false)) do
    throw (IO.userError "arithmetic strict mutation missed")
  IO.println "arithmetic equality mutation enables both children = true"
  for (label,t,ok) in [("fits",safe,true),("overflow",m,false),("live",live,false)] do
    let verified := Pipeline.verifyCK t 16
    let refuted := Pipeline.refuteCB t 16
    unless verified == ok && refuted == !ok do
      throw (IO.userError s!"{label} arithmetic verdict mismatch")
    IO.println s!"arithmetic {label} verify={verified} refute={refuted}"
  let .ok st := Pipeline.Surface.Front.run bad "demo" | throw (IO.userError "arithmetic front refused")
  let writes := st.typed.toList.map fun (_,p,_) => (p.lo,p.hi)
  unless writes == [(79,80),(72,82),(122,123),(115,125),(127,131),(127,133),(136,138),
      (127,138),(148,149),(141,151),(158,162),(158,164),(167,187),(158,187),(190,191),
      (158,191),(201,202),(194,204),(211,212),(204,214),(226,227),(219,229),(265,269),
      (300,304),(300,306),(309,310),(300,310)] do
    throw (IO.userError s!"arithmetic recordings mismatch {writes}")
  for p in [127,158] do
    let some (.def_ _) := (Fragment.Capture.stepCx st).tyAtRec 0 ⟨p,p+4⟩
      | throw (IO.userError "missing arithmetic receiver")
    let corrupt := { st with tyAt := st.tyAt.insert (0,p,p+4) .int }
    let .error _ := trFull corrupt | throw (IO.userError "corrupt arithmetic receiver translated")
  let overlap := graph [] (choice [result 115 1,nest 125 218 2 [result 141 1,
    guardedAt 151 217 (.add high 0) [result 194 2,result 204 3]],result 219 1])
  unless (Fragment.read overlap "demo").isSome && !Fragment.wellFormed overlap &&
      Fragment.wellFormed (arithmeticGraph (high+1)) &&
      [overlap,arithmeticGraph (high+1)].all (fun g => (Fragment.bounded g "demo").isNone) do
    throw (IO.userError "arithmetic placement or offset boundary missed")
  IO.println "arithmetic recordings, receiver hits, placement and offset range checked = true"

open ReceiverSafety.Flat.Recursive (differenceGraph siblingArms sourceEvents targetEvents) in
private def subtractionGuards : IO Unit := do
  let high := SpockIR.i64max
  let low := SpockIR.i64min
  let bad := differenceGraph high
  let good := differenceGraph (high-1)
  let edge := graph [] (choice (siblingArms (-2) (.sub low 0)))
  let enabled := graph [] (choice (siblingArms (-2) (.sub 1 0)))
  let m ← check "subtract reset" bad 0 [-2,-2,-2] false
  let _ ← check "subtract underflow" bad (-2) [-2,-2,-2] true
  let safe ← check "subtract exactly MIN" good (-2) [-2,-2,-2] false
  let rhs ← check "subtract MIN fits" edge (-1) [-2,-2,-2] false
  let _ ← check "subtract MIN fails" edge 0 [-2,-2,-2] true
  let _ ← check "subtract MIN skipped" edge 2 [-2,-2] false
  let live ← check "subtract enabled" enabled 0 [-2,-2,2,3,-2] false
  let events := fun (q b n : Int) (t : Pipeline.Model) (values : List Int) => do
    let es := siblingArms (-2) (.sub q b)
    let some src := Fragment.bounded (graph [] (choice es)) "demo" | throw (IO.userError "subtraction refused")
    let .any arms := t.next | throw (IO.userError "subtraction choice lost")
    let before := sourceEvents src.layout n 15 es
    let after := targetEvents t.cfg n 15 arms
    unless decide (before = values.map Order.raw) && decide (after = values.map Order.typed) do
      throw (IO.userError s!"subtraction event mismatch at {q}, {n}")
    IO.println s!"subtract q={q} n={n} errors={after.map Prod.snd} matched=true"
  events high low (-2) m [-2,-2,low-1,-2]
  events (high-1) low (-2) safe [-2,-2,-2]
  events low 0 (-1) rhs [-2,-2,-2]
  events low 0 0 rhs [-2,-2,high+1,-2]
  events 1 0 0 live [-2,-2,2,3,-2]
  checkEnd "subtract reached failure" bad [.int (-2),.int 0] true true true (some (false,true,false))
  checkEnd "subtract dirty repeat" bad [.int (-2),.int (-2),.int 0] true false true none
  checkEnd "subtract clean repeat" good [.int (-2),.int (-2),.int 0] true true false
    (some (false,false,false))
  checkEnd "subtract named violation" enabled [.int 2,.int 0] true true true (some (false,false,true))
  let mutate := fun (t : Pipeline.Model) (n : Int) (op : TypedTLA.Expr → TypedTLA.Expr → TypedTLA.Expr)
      (result : List Int) (err : Bool) => do
    let .any [l,.req outer (.any [x,.req (.lt (.sub u v) b) body]),r] := t.next
      | throw (IO.userError "subtraction shape lost")
    let changed := t.evA (targetEnv n) (.any [l,.req outer (.any [x,.req (.lt (op u v) b) body]),r])
    unless decide (changed = (result.map Val.int,err)) do
      throw (IO.userError "subtraction mutation missed")
  mutate live 0 (fun u v => .sub v u) [-2,-2,-2] false
  mutate m (-2) .add [-2,-2,-2] false
  mutate rhs (-1) (fun u v => .add u (.sub (.intLit 0) v)) [-2,-2,-2] true
  IO.println "subtract reversed operands, addition and negated MIN distinguished = true"
  for (label,t,ok) in [("boundary",safe,true),("underflow",m,false),("minimum",rhs,false)] do
    let verified := Pipeline.verifyCK t 16
    let refuted := Pipeline.refuteCB t 16
    unless verified == ok && refuted == !ok do
      throw (IO.userError s!"{label} subtraction verdict mismatch")
    IO.println s!"subtract {label} verify={verified} refute={refuted}"
  let .ok st := Pipeline.Surface.Front.run bad "demo" | throw (IO.userError "subtraction front refused")
  let writes := st.typed.toList.map fun (_,p,_) => (p.lo,p.hi)
  unless writes == [(79,80),(72,82),(122,123),(115,125),(127,131),(127,133),(136,138),
      (127,138),(148,149),(141,151),(158,162),(158,164),(167,187),(158,187),(190,191),
      (158,191),(201,202),(194,204),(211,212),(204,214),(226,227),(219,229),(265,269),
      (300,304),(300,306),(309,310),(300,310)] do
    throw (IO.userError s!"subtraction recordings mismatch {writes}")
  for p in [127,158] do
    let some (.def_ _) := (Fragment.Capture.stepCx st).tyAtRec 0 ⟨p,p+4⟩
      | throw (IO.userError "missing subtraction receiver")
    let corrupt := { st with tyAt := st.tyAt.insert (0,p,p+4) .int }
    let .error _ := trFull corrupt | throw (IO.userError "corrupt subtraction receiver translated")
  for g in [differenceGraph (high+1),graph [] (choice (siblingArms (-2) (.sub low (low-1))))] do
    unless Fragment.wellFormed g && (Fragment.bounded g "demo").isNone do
      throw (IO.userError "invalid subtraction literal admitted")
  IO.println "subtract recordings, receiver hits and both literal bounds checked = true"

open ReceiverSafety.Flat.Recursive (cancel cancelGraph siblingArms sourceEvents targetEvents Limit) in
private def nestedCalculations : IO Unit := do
  let high := SpockIR.i64max
  let bad := cancelGraph false high
  let flat := cancelGraph true high
  let good := cancelGraph false (high-1)
  let enabled := cancelGraph false 0
  let m ← check "nested reset" bad 0 [1,1,1] false
  let _ ← check "nested intermediate overflow" bad 1 [1,1,1] true
  let _ ← check "nested skipped" bad 2 [1,1] false
  let chain ← check "nested flat prefix overflow" flat 1 [1,1,1] true
  let safe ← check "nested disabled" good 1 [1,1,1] false
  let live ← check "nested enabled" enabled 0 [1,1,2,3,1] false
  let _ ← check "nested equality" enabled 1 [1,1,1] false
  let reverse : Limit := .nested 41 ⟨.op false ⟨155,185⟩ (.lit 1 ⟨155,156⟩)
    (.op true ⟨158,185⟩ (.field 158) (.lit 0 ⟨166,185⟩)),.lit 0 ⟨190,191⟩,⟨155,191⟩⟩
  let _ ← check "nested reversed" (graph [] (choice (siblingArms 1 reverse))) 0 [1,1,1] false
  let events := fun (flatten : Bool) (q n : Int) (t : Pipeline.Model) (values : List Int) => do
    let es := siblingArms 1 (cancel flatten q)
    let some src := Fragment.bounded (graph [] (choice es)) "demo" | throw (IO.userError "nested refused")
    let .any arms := t.next | throw (IO.userError "nested choice lost")
    let before := sourceEvents src.layout n 15 es
    let after := targetEvents t.cfg n 15 arms
    unless decide (before = values.map Order.raw) && decide (after = values.map Order.typed) do
      throw (IO.userError s!"nested event mismatch flat={flatten} q={q} n={n}")
    IO.println s!"nested flat={flatten} q={q} n={n} errors={after.map Prod.snd} matched=true"
  events false high 1 m [1,1,high+1,1]
  events true high 1 chain [1,1,high+1,1]
  events false (high-1) 1 safe [1,1,1]
  events false 0 0 live [1,1,2,3,1]
  checkEnd "nested reached failure" bad [.int 1,.int 0] true true true (some (false,true,false))
  checkEnd "nested dirty repeat" bad [.int 1,.int 1,.int 0] true false true none
  checkEnd "nested clean repeat" good [.int 1,.int 1,.int 0] true true false (some (false,false,false))
  checkEnd "nested named violation" enabled [.int 2,.int 0] true true true (some (false,false,true))
  let .any [l,.req outer (.any [x,.req (.lt (.sub (.add u v) y) b) body]),r] := m.next
    | throw (IO.userError "lost arithmetic structure")
  let reassociated := m.evA (targetEnv 1)
    (.any [l,.req outer (.any [x,.req (.lt (.add u (.sub v y)) b) body]),r])
  unless decide (reassociated = ([.int 1,.int 1,.int 1],false)) do
    throw (IO.userError "undetected reassociation")
  IO.println "nested reassociation loses the intermediate error = true"
  for (label,t,ok) in [("disabled",safe,true),("mixed",m,false),("flat",chain,false)] do
    let verified := Pipeline.verifyCK t 16
    let refuted := Pipeline.refuteCB t 16
    unless verified == ok && refuted == !ok do
      throw (IO.userError s!"{label} nested verdict mismatch")
    IO.println s!"nested {label} verify={verified} refute={refuted}"
  for (g,mid) in [(bad,[(158,185)]),(flat,[])] do
    let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "nested front refused")
    let writes := st.typed.toList.map fun (_,p,_) => (p.lo,p.hi)
    unless writes == [(79,80),(72,82),(122,123),(115,125),(127,131),(127,133),(136,138),
        (127,138),(148,149),(141,151),(158,162),(158,164),(166,185)] ++ mid ++
        [(186,188),(158,188),(190,191),(158,191),(201,202),(194,204),(211,212),(204,214),
        (226,227),(219,229),(265,269),(300,304),(300,306),(309,310),(300,310)] do
      throw (IO.userError s!"nested recordings mismatch {writes}")
    let corrupt := { st with tyAt := st.tyAt.insert (0,158,162) .int }
    let .error _ := trFull corrupt | throw (IO.userError "corrupt nested receiver translated")
  let invalid := cancelGraph false (high+1)
  unless Fragment.wellFormed invalid && (Fragment.bounded invalid "demo").isNone do
    throw (IO.userError "invalid nested literal admitted")
  IO.println "nested mixed and flat writes, receiver and literal range checked = true"

open LexicalGuard (actionArms pureArms) in
private def lexicalGuards : IO Unit := do
  let high := SpockIR.i64max
  let bad := ChoiceList.model (actionArms (high-2) 2)
  let good := ChoiceList.model (actionArms (-1) 2)
  let inside := ChoiceList.model (pureArms (-1) 2)
  let strict := ChoiceList.model (pureArms (high-2) 2)
  let a ← check "lexical shadow" good 0 [1,1,2] false
  let _ ← check "lexical equality" good 1 [1,3] false
  let b ← check "lexical disabled" bad 0 [1,2] false
  let _ ← check "lexical failed" bad 1 [1,3] true
  let _ ← check "lexical outer" bad high [] true
  let c ← check "lexical block restore" inside 0 [1,2,2] false
  let _ ← check "lexical block equality" inside 1 [1,3] false
  let d ← check "lexical block overflow" strict 1 [1,3] true
  let events := fun (label : String) es n (t : Pipeline.Model) (want : List (List Int × Bool)) => do
    let some src := Fragment.bounded (ChoiceList.model es) "demo"
      | throw (IO.userError "lexical source refused")
    let left := LexicalGuard.before src.layout es n
    let right := LexicalGuard.after t.cfg n t.next
    unless decide (left = want.map fun (ns,e) => (ns.map (row "n"),e)) &&
        decide (right = some (want.map fun (ns,e) => (ns.map Val.int,e))) do
      throw (IO.userError s!"lexical {label} event mismatch")
    IO.println s!"lexical events {label} n={n} errors={want.map Prod.snd} matched=true"
  let dirty : List (List Int × Bool) := [([1],false),([],true),([3],false)]
  events "action" (actionArms (-1) 2) 0 a [([1],false),([1],false),([2],false)]
  events "block" (pureArms (-1) 2) 0 c [([1],false),([2],false),([2],false)]
  events "equality" (actionArms (-1) 2) 1 a [([1],false),([],false),([3],false)]
  events "failed" (actionArms (high-2) 2) 1 b dirty
  events "inner" (pureArms (high-2) 2) 1 d dirty
  events "outer" (actionArms (high-2) 2) high b [([],true)]
  checkEnd "lexical reached failure" bad [.int 1,.int 0] true true true (some (false,true,false))
  checkEnd "lexical dirty repeat" bad [.int 1,.int 1,.int 0] true false true none
  checkEnd "lexical clean repeat" good [.int 1,.int 1,.int 0] true true false (some (false,false,false))
  checkEnd "lexical named violation" good [.int 2,.int 0] true true true (some (false,false,true))
  let .letAct x init (.any [l,.letAct y v body,r]) := a.next
    | throw (IO.userError "lexical shape lost")
  let stale := a.evA (targetEnv 0) (.letAct x init (.any [l,.letAct "unused" v body,r]))
  let leak := a.evA (targetEnv 0) (.letAct x init (.any [l,.letAct y v (.any [body,r])]))
  unless decide (stale = ([.int 1,.int 2],false)) && decide (leak = ([.int 1,.int 1,.int 1],false)) do
    throw (IO.userError "lexical mutation missed")
  IO.println "lexical stale guard and leaked shadow distinguished = true"
  for (g,mid) in [(good,[(182,183),(179,183)]),(inside,[(154,181),(182,183),(154,183)])] do
    let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "lexical front refused")
    let writes := st.typed.toList.map fun (_,p,_) => (p.lo,p.hi)
    unless writes == [(79,80),(72,82),(128,132),(128,134),(137,138),(141,142),(128,142),
        (150,151),(143,153),(156,157),(158,177),(156,177),(179,180)] ++ mid ++
        [(192,193),(185,195),(205,206),(198,208),(265,269),(300,304),(300,306),(309,310),(300,310)] do
      throw (IO.userError s!"lexical recordings mismatch {writes}")
    for pos in [156,179,192,205] do
      let some (.local_ "x") := st.resAt.get? (0,pos,pos+1)
        | throw (IO.userError s!"lexical resolution missing {pos}")
      let corrupt := {st with resAt := st.resAt.erase (0,pos,pos+1)}
      let .error _ := trFull corrupt | throw (IO.userError s!"lexical unresolved read translated {pos}")
  for arms in [actionArms,pureArms] do
    let invalid := ChoiceList.model (arms (high+1) 2)
    unless Fragment.wellFormed invalid && (Fragment.bounded invalid "demo").isNone do
      throw (IO.userError "invalid lexical literal admitted")
  IO.println "lexical action and block writes, local hits and range checked = true"

open LexicalGuard (actionArms pureArms) in
private def pureGuards : IO Unit := do
  let good := ChoiceList.model (pureArms 1 4)
  let bad := ChoiceList.model (pureArms (i64max-2) 2)
  let m ← check "pure restored" good 0 [1,2,2] false
  let _ ← check "pure lifted" (ChoiceList.model (actionArms 1 4)) 0 [1,3,2] false
  let _ ← check "pure equality" good 1 [1,3] false
  let _ ← check "pure before overflow" bad 0 [1,2] false
  let t ← check "pure reached overflow" bad 1 [1,3] true
  let _ ← check "pure outer overflow" bad i64max [] true
  checkEnd "pure inner error" bad [.int 1,.int 0] true true true (some (false,true,false))
  checkEnd "pure survivor" bad [.int 3,.int 1,.int 0] true false true none
  checkEnd "pure clean sibling" good [.int 3,.int 1,.int 0] true true true (some (false,false,true))
  checkEnd "pure simultaneous" bad [.int 2,.int 0] true true true (some (false,true,true))
  let .letAct x init (.any [l,.req (.lt (.letIn y rhs read) limit) ret,r]) := m.next
    | throw (IO.userError "pure operand not retained")
  let lifted := m.evA (targetEnv 0) (.letAct x init (.any [l,.letAct y rhs (.req (.lt read limit) ret),r]))
  let stale := m.evA (targetEnv 1) (.letAct x init (.any [l,.req (.lt read limit) ret,r]))
  unless decide (lifted = ([.int 1,.int 3,.int 2],false)) &&
      decide (stale = ([.int 1,.int 3,.int 3],false)) do
    throw (IO.userError "pure lifetime discriminators missed")
  IO.println "pure lifted let and stale read change different returns = true"
  let some src := Fragment.bounded bad "demo" | throw (IO.userError "pure invalid")
  let es := pureArms (i64max-2) 2
  unless decide (LexicalGuard.before src.layout es 1 =
      [([row "n" 1],false),([],true),([row "n" 3],false)]) &&
      decide (LexicalGuard.after t.cfg 1 t.next =
        some [([.int 1],false),([],true),([.int 3],false)]) do
    throw (IO.userError "pure error position lost")
  let .ok full := accept bad "demo" | throw (IO.userError "pure refused")
  unless full.invNames == ["safe"] && replayNamedInvC t [.int 2,.int 0] 0 &&
      !replayNamedInvC t [.int 2,.int 0] 1 do
    throw (IO.userError "pure named property mismatch")
  IO.println "pure ordered error and exact named index = true"
  let .ok st := Pipeline.Surface.Front.run good "demo" | throw (IO.userError "pure checker refused")
  for (lo,hi) in [(128,132),(143,153),(185,195),(198,208)] do
    let corrupt := {st with tyAt := st.tyAt.erase (0,lo,hi)}
    let .error _ := trFull corrupt | throw (IO.userError s!"pure missing record translated {lo}")
  IO.println "pure receiver and all return hits required = true"

open LexicalGuard (adjustedModel) in
private def pureSafety : IO Unit := do
  let good := adjustedModel (-1) 1 4
  let bad := adjustedModel 0 1 4
  let _ ← check "restoring reset" good 0 [1,0,0] false
  let m ← check "restoring loop" good 1 [1,1,1] false
  let _ ← check "restoring unreachable MAX" good i64max [] true
  let _ ← check "neighbor reset" bad 0 [1,1,1] false
  let _ ← check "neighbor step" bad 1 [1,2,2] false
  let u ← check "neighbor violation" bad 2 [1,3] false
  checkEnd "restoring loop" good [.int 1,.int 1,.int 0] true true false (some (false,false,false))
  checkEnd "restoring excluded" good [.int 2,.int 1,.int 0] false true false none
  checkEnd "neighbor violation" bad [.int 2,.int 1,.int 0] true true true (some (false,false,true))
  let .letAct x init (.any [l,.req (.lt (.letIn y rhs read) limit) ret,r]) := m.next
    | throw (IO.userError "restoring shape changed")
  let lifted := {m with next := .letAct x init (.any [l,.letAct y rhs (.req (.lt read limit) ret),r])}
  let tr := [Val.int 2,.int 1,.int 0]
  unless decide (lifted.evA (targetEnv 1) lifted.next = ([.int 1,.int 2,.int 1],false)) &&
      !replayNamedInvC m tr 0 && replayNamedInvC lifted tr 0 && replayNamedInvC u tr 0 &&
      !replayNamedInvC u tr 1 do
    throw (IO.userError "restoration failed to discriminate named replay")
  IO.println "restoring lifted let introduces named violation = true"
  unless Pipeline.localCB m (.int 0) && Pipeline.localCB m (.int 1) &&
      !Pipeline.localCB m (.int i64max) && !Pipeline.localCB u (.int 2) &&
      decide (LexicalGuard.after m.cfg 0 m.next =
        some [([.int 1],false),([.int 0],false),([.int 0],false)]) &&
      decide (LexicalGuard.after m.cfg 1 m.next =
        some [([.int 1],false),([.int 1],false),([.int 1],false)]) do
    throw (IO.userError "restoring enabled events or reachable checks changed")
  IO.println "restoring both reachable origins complete with enabled middle arm = true"

open LexicalGuard.GuardSites (moved) in
private def movedOperand : IO Unit := do
  let safe := moved.model (-1) 1 4
  let bad := moved.model 0 1 4
  let fail := moved.model 1 (i64max-2) 2
  let _ ← check "moved shadow reset" safe 0 [1,0,0] false
  let _ ← check "moved shadow loop" safe 1 [1,1,1] false
  let _ ← check "moved shadow neighbor" bad 1 [1,2,2] false
  let _ ← check "moved shadow disabled" bad 2 [1,3] false
  let t ← check "moved shadow overflow" fail 1 [1,3] true
  checkEnd "moved shadow loop" safe [.int 1,.int 1,.int 0] true true false (some (false,false,false))
  checkEnd "moved shadow violation" bad [.int 2,.int 1,.int 0] true true true (some (false,false,true))
  unless decide (LexicalGuard.after t.cfg 1 t.next =
      some [([.int 1],false),([],true),([.int 3],false)]) do
    throw (IO.userError "moved shadow lost error position")
  IO.println "moved shadow ordered error = true"
  let .ok st := Pipeline.Surface.Front.run safe "demo" | throw (IO.userError "moved shadow refused")
  let cx := Fragment.Capture.stepCx st
  let some .bool := cx.tyAtRec 0 ⟨155,181⟩ | throw (IO.userError "moved comparison missing")
  for (lo,hi) in [(160,161),(161,169),(160,169),(174,175),(155,177),(177,181)] do
    let some .int := cx.tyAtRec 0 ⟨lo,hi⟩ | throw (IO.userError s!"missing moved type {lo} {hi}")
  for (lo,hi) in [(156,157),(158,177),(156,177),(179,180),(154,181),(182,183),(154,183)] do
    unless (cx.tyAtRec 0 ⟨lo,hi⟩).isNone do throw (IO.userError "stale moved type")
  for (pos,old) in [(160,156),(174,179)] do
    let some (.local_ "x") := cx.resAtRec 0 ⟨pos,pos+1⟩ | throw (IO.userError "moved lookup missing")
    unless (cx.resAtRec 0 ⟨old,old+1⟩).isNone do throw (IO.userError "stale moved lookup")
    let erased := st.resAt.erase (0,pos,pos+1)
    let stale := {st with resAt := erased.insert (0,old,old+1) (.local_ "x")}
    let .error _ := trFull stale | throw (IO.userError "stale moved resolution translated")
  IO.println "moved shadow seven types and two resolutions relocated = true"
  for p in [{moved with addend := ⟨160,169⟩},{moved with bound := ⟨176,181⟩},
      {moved with req := ⟨155,186⟩}] do
    unless (Fragment.bounded (p.model (-1) 1 4) "demo").isNone do
      throw (IO.userError "overlap passed independent validity")
  IO.println "moved shadow rejected three overlapping layouts = true"

open LexicalGuard.ActionSites (relocated tight) in
private def movedAction : IO Unit := do
  let good := relocated.model (-1) 1 4
  let bad := relocated.model 0 1 4
  let _ ← check "action sites reset" good 0 [1,0,0] false
  let _ ← check "action sites restored" good 1 [1,1,1] false
  let _ ← check "action sites outer overflow" good i64max [] true
  let _ ← check "action sites witness" bad 1 [1,2,2] false
  let _ ← check "action sites disabled" bad 2 [1,3] false
  let t ← check "action sites inner overflow" (relocated.model 1 (i64max-2) 2) 1 [1,3] true
  unless decide (LexicalGuard.after t.cfg 1 t.next =
      some [([.int 1],false),([],true),([.int 3],false)]) do
    throw (IO.userError "action sites error out of order")
  IO.println "action sites error between surviving returns = true"
  checkEnd "action sites loop" good [.int 1,.int 1,.int 0] true true false (some (false,false,false))
  checkEnd "action sites violation" bad [.int 2,.int 1,.int 0] true true true (some (false,false,true))
  let _ ← check "action sites tight loop" (tight.model (-1) 1 4) 1 [1,1,1] false
  let _ ← check "action sites tight violation" (tight.model 0 1 4) 1 [1,2,2] false
  let .ok st := Pipeline.Surface.Front.run good "demo" | throw (IO.userError "action sites refused")
  let cx := Fragment.Capture.stepCx st
  let some (.def_ owner) := cx.tyAtRec 0 ⟨123,127⟩ | throw (IO.userError "action sites missing self")
  for (lo,hi) in [(144,154),(184,194),(196,206)] do
    let some (.def_ id) := cx.tyAtRec 0 ⟨lo,hi⟩ | throw (IO.userError "action sites missing record")
    unless id == owner do throw (IO.userError "action sites wrong record owner")
    let .error _ := trFull {st with tyAt := st.tyAt.erase (0,lo,hi)}
      | throw (IO.userError "action sites skipped record")
  for (lo,hi) in [(123,129),(129,130),(130,139),(123,139),(151,152),(191,192),(203,204)] do
    let some .int := cx.tyAtRec 0 ⟨lo,hi⟩ | throw (IO.userError s!"action sites missing integer {lo}")
  for (lo,hi) in [(123,130),(128,132),(128,134),(137,138),(141,142),(128,142),
      (143,153),(150,151),(185,195),(192,193),(198,208),(205,206)] do
    unless (cx.tyAtRec 0 ⟨lo,hi⟩).isNone do throw (IO.userError "action sites unexpected type")
  for (pos,old) in [(191,192),(203,205)] do
    let some (.local_ "x") := cx.resAtRec 0 ⟨pos,pos+1⟩ | throw (IO.userError "action sites lost x")
    unless (cx.resAtRec 0 ⟨old,old+1⟩).isNone do throw (IO.userError "action sites stale lookup")
    let erased := st.resAt.erase (0,pos,pos+1)
    let stale := {st with resAt := erased.insert (0,old,old+1) (.local_ "x")}
    let .error _ := trFull stale | throw (IO.userError "action sites accepted stale return")
  IO.println "action sites flattened sum and three return recordings = true"
  for p in [{relocated with offset := ⟨129,139⟩},{relocated with first := 145},
      {tight with restored := 182},{relocated with last := 195},{tight with last := 220}] do
    unless (Fragment.bounded (p.model (-1) 1 4) "demo").isNone do
      throw (IO.userError "action sites invalid boundary admitted")
  IO.println "action sites five invalid boundaries rejected = true"

open LexicalGuard.Returns (spread compact) in
private def variedReturns : IO Unit := do
  let good := spread.model .relocated (-1) 1 4
  let bad := spread.model .relocated 0 1 4
  let _ ← check "wide returns reset" good 0 [1,0,0] false
  let _ ← check "wide returns restored" good 1 [1,1,1] false
  let _ ← check "wide returns witness" bad 1 [1,2,2] false
  let _ ← check "wide returns disabled" bad 2 [1,3] false
  let t ← check "wide returns overflow" (spread.model .relocated 1 (i64max-2) 2) 1 [1,3] true
  unless decide (LexicalGuard.after t.cfg 1 t.next =
      some [([.int 1],false),([],true),([.int 3],false)]) do
    throw (IO.userError "wide returns error out of order")
  IO.println "wide returns error between surviving records = true"
  checkEnd "wide returns loop" good [.int 1,.int 1,.int 0] true true false (some (false,false,false))
  checkEnd "wide returns violation" bad [.int 2,.int 1,.int 0] true true true (some (false,false,true))
  let _ ← check "compact returns loop" (compact.model .tight (-1) 1 4) 1 [1,1,1] false
  let _ ← check "compact returns witness" (compact.model .tight 0 1 4) 1 [1,2,2] false
  let _ ← check "compact returns MAX" (compact.model .tight (-1) 1 4) i64max [] true
  let .ok st := Pipeline.Surface.Front.run good "demo" | throw (IO.userError "wide returns refused")
  let cx := Fragment.Capture.stepCx st
  let some (.def_ owner) := cx.tyAtRec 0 ⟨123,127⟩ | throw (IO.userError "wide returns missing self")
  for (lo,hi) in [(144,153),(184,195),(196,229)] do
    let some (.def_ id) := cx.tyAtRec 0 ⟨lo,hi⟩ | throw (IO.userError "wide returns missing record")
    unless id == owner && (cx.tyAtRec 0 ⟨lo,lo+10⟩).isNone do
      throw (IO.userError "wide returns wrong record or stale type")
    let stale := (st.tyAt.erase (0,lo,hi)).insert (0,lo,lo+10) (.def_ owner)
    let .error _ := trFull {st with tyAt := stale} | throw (IO.userError "accepted stale record")
  for (lo,hi) in [(148,152),(193,194),(222,223)] do
    let some .int := cx.tyAtRec 0 ⟨lo,hi⟩ | throw (IO.userError s!"missing return value {lo}")
  for old in [151,191,203] do
    unless (cx.tyAtRec 0 ⟨old,old+1⟩).isNone do throw (IO.userError "stale return value")
  for (pos,old) in [(193,191),(222,203)] do
    let some (.local_ "x") := cx.resAtRec 0 ⟨pos,pos+1⟩ | throw (IO.userError "missing return x")
    unless (cx.resAtRec 0 ⟨old,old+1⟩).isNone do throw (IO.userError "stale return lookup")
    let erased := st.resAt.erase (0,pos,pos+1)
    let stale := {st with resAt := erased.insert (0,old,old+1) (.local_ "x")}
    let .error _ := trFull stale | throw (IO.userError "accepted stale return path")
  IO.println "wide returns relocated all records and both local reads = true"
  for r in [{spread with literal := ⟨147,152⟩},{spread with restored := 188},
      {spread with sibling := 205},{spread with first.hi := 155},
      {spread with middle.hi := 196},{spread with last.hi := 230}] do
    unless (Fragment.bounded (r.model .relocated (-1) 1 4) "demo").isNone do
      throw (IO.userError "invalid return placement admitted")
  IO.println "wide returns six invalid placements rejected = true"

open LexicalGuard.Returns (wide narrow early late) in
private def movedChoice : IO Unit := do
  let good := wide.atSpan ⟨140,232⟩ early (-1) 1 4
  let bad := wide.atSpan ⟨140,232⟩ early 0 1 4
  let loop := narrow.atSpan ⟨145,225⟩ late (-1) 1 4
  let fail := narrow.atSpan ⟨145,225⟩ late 0 1 4
  let _ ← check "early choice reset" good 0 [1,0,0] false
  let _ ← check "early choice restored" good 1 [1,1,1] false
  let _ ← check "early choice violation" bad 1 [1,2,2] false
  let _ ← check "early choice disabled" bad 2 [1,3] false
  let _ ← check "late choice restored" loop 1 [1,1,1] false
  let _ ← check "late choice violation" fail 1 [1,2,2] false
  let _ ← check "late choice MAX" loop i64max [] true
  let t ← check "late choice overflow" (narrow.atSpan ⟨145,225⟩ late 1 (i64max-2) 2) 1 [1,3] true
  unless decide (LexicalGuard.after t.cfg 1 t.next =
      some [([.int 1],false),([],true),([.int 3],false)]) do
    throw (IO.userError "late choice misplaced error")
  IO.println "late choice error between survivors = true"
  checkEnd "early choice loop" good [.int 1,.int 1,.int 0] true true false (some (false,false,false))
  checkEnd "late choice witness" fail [.int 2,.int 1,.int 0] true true true (some (false,false,true))
  let .ok st := Pipeline.Surface.Front.run good "demo" | throw (IO.userError "early choice refused")
  let cx := Fragment.Capture.stepCx st
  let some (.def_ owner) := cx.tyAtRec 0 ⟨123,127⟩ | throw (IO.userError "early choice missing self")
  for (lo,hi) in [(141,153),(196,231)] do
    let some (.def_ id) := cx.tyAtRec 0 ⟨lo,hi⟩ | throw (IO.userError "early choice missing record")
    unless id == owner do throw (IO.userError "early choice wrong owner")
    let stale := (st.tyAt.erase (0,lo,hi)).insert (0,142,230) (.def_ owner)
    let .error _ := trFull {st with tyAt := stale} | throw (IO.userError "accepted stale choice key")
  let .ok last := Pipeline.Surface.Front.run loop "demo" | throw (IO.userError "late choice refused")
  for (lo,hi) in [(123,144),(130,144)] do
    let some .int := (Fragment.Capture.stepCx last).tyAtRec 0 ⟨lo,hi⟩
      | throw (IO.userError "late choice missing initializer")
  IO.println "choice records past old boundaries = true"
  for g in [wide.atSpan ⟨139,232⟩ early 0 1 4, wide.atSpan ⟨141,232⟩ early 0 1 4,
      wide.atSpan ⟨140,231⟩ early 0 1 4, wide.atSpan ⟨140,233⟩ early 0 1 4,
      wide.model early 0 1 4, narrow.model late 0 1 4] do
    unless (Fragment.bounded g "demo").isNone do throw (IO.userError "invalid choice span admitted")
  IO.println "choice six invalid extents rejected = true"

open LexicalGuard.Returns (near wide late narrow) in
private def movedBody : IO Unit := do
  let good := wide.atBody ⟨111,233⟩ ⟨140,232⟩ near (-1) 1 4
  let bad := wide.atBody ⟨111,233⟩ ⟨140,232⟩ near 0 1 4
  let loop := narrow.atBody ⟨115,226⟩ ⟨145,225⟩ late (-1) 1 4
  let fail := narrow.atBody ⟨115,226⟩ ⟨145,225⟩ late 0 1 4
  let _ ← check "full body reset" good 0 [1,0,0] false
  let _ ← check "full body restored" good 1 [1,1,1] false
  let _ ← check "full body violation" bad 1 [1,2,2] false
  let _ ← check "short body restored" loop 1 [1,1,1] false
  let _ ← check "short body violation" fail 1 [1,2,2] false
  let _ ← check "short body disabled" fail 2 [1,3] false
  let _ ← check "short body MAX" loop i64max [] true
  let dirty := narrow.atBody ⟨115,226⟩ ⟨145,225⟩ late 1 (i64max-2) 2
  let t ← check "short body overflow" dirty 1 [1,3] true
  unless decide (LexicalGuard.after t.cfg 1 t.next =
      some [([.int 1],false),([],true),([.int 3],false)]) do
    throw (IO.userError "short body misplaced error")
  IO.println "short body ordered error = true"
  checkEnd "short body loop" loop [.int 1,.int 1,.int 0] true true false (some (false,false,false))
  checkEnd "full body witness" bad [.int 2,.int 1,.int 0] true true true (some (false,false,true))
  let .ok st := Pipeline.Surface.Front.run loop "demo" | throw (IO.userError "short body refused")
  let cx := Fragment.Capture.stepCx st
  for pos in [186,221] do
    let some (.local_ "x") := cx.resAtRec 0 ⟨pos,pos+1⟩ | throw (IO.userError "short body missing x")
    let stale := (st.resAt.erase (0,pos,pos+1)).insert (0,112,233) (.local_ "x")
    let .error _ := trFull {st with resAt := stale} | throw (IO.userError "accepted stale body lookup")
  IO.println "short body both return lookups required = true"
  for g in [wide.atBody ⟨110,233⟩ ⟨140,232⟩ near 0 1 4, wide.atSpan ⟨140,232⟩ near 0 1 4,
      wide.atBody ⟨111,232⟩ ⟨140,232⟩ near 0 1 4, wide.atBody ⟨111,234⟩ ⟨140,232⟩ near 0 1 4,
      narrow.atBody ⟨116,226⟩ ⟨145,225⟩ late 0 1 4, narrow.atBody ⟨115,225⟩ ⟨145,225⟩ late 0 1 4] do
    unless (Fragment.bounded g "demo").isNone do throw (IO.userError "invalid method body admitted")
  IO.println "six invalid method bodies rejected = true"

open LexicalGuard.Returns (near extended stretched late narrow snug) in
private def movedDecl : IO Unit := do
  let long := fun c q b => extended.atDecl stretched ⟨93,238⟩ ⟨140,237⟩ near c q b
  let good := long (-1) 1 4
  let bad := long 0 1 4
  let loop := narrow.atDecl snug ⟨115,226⟩ ⟨145,225⟩ late (-1) 1 4
  let fail := narrow.atDecl snug ⟨115,226⟩ ⟨145,225⟩ late 0 1 4
  let _ ← check "wide method reset" good 0 [1,0,0] false
  let _ ← check "wide method restored" good 1 [1,1,1] false
  let _ ← check "wide method violation" bad 1 [1,2,2] false
  let _ ← check "tight method restored" loop 1 [1,1,1] false
  let _ ← check "tight method violation" fail 1 [1,2,2] false
  let _ ← check "wide method disabled" bad 2 [1,3] false
  let _ ← check "wide method MAX" good i64max [] true
  let dirty := long 1 (i64max-2) 2
  let t ← check "wide method overflow" dirty 1 [1,3] true
  unless decide (LexicalGuard.after t.cfg 1 t.next =
      some [([.int 1],false),([],true),([.int 3],false)]) do
    throw (IO.userError "wide method misplaced error")
  IO.println "wide method ordered error = true"
  checkEnd "tight method loop" loop [.int 1,.int 1,.int 0] true true false (some (false,false,false))
  checkEnd "wide method witness" bad [.int 2,.int 1,.int 0] true true true (some (false,false,true))
  let .ok st := Pipeline.Surface.Front.run good "demo" | throw (IO.userError "wide method refused")
  let cx := Fragment.Capture.stepCx st
  for pos in [193,234] do
    let some (.local_ "x") := cx.resAtRec 0 ⟨pos,pos+1⟩ | throw (IO.userError "wide method missing x")
    let stale := (st.resAt.erase (0,pos,pos+1)).insert (0,222,223) (.local_ "x")
    let .error _ := trFull {st with resAt := stale} | throw (IO.userError "accepted stale method lookup")
  IO.println "wide method both return lookups required = true"
  for m in [{stretched with extent.lo := 83}, {stretched with extent.hi := 239},
      {stretched with receiver := 87}, {stretched with result := 91}, {stretched with result := 93}] do
    let g := extended.atDecl m ⟨93,238⟩ ⟨140,237⟩ near 0 1 4
    unless (Fragment.bounded g "demo").isNone do throw (IO.userError "invalid wide method admitted")
  for m in [{snug with extent.lo := 97}, {snug with extent.hi := 225}] do
    let g := narrow.atDecl m ⟨115,226⟩ ⟨145,225⟩ late 0 1 4
    unless (Fragment.bounded g "demo").isNone do throw (IO.userError "invalid tight method admitted")
  IO.println "seven invalid declarations rejected = true"

open LexicalGuard.Returns (near beyond) in
private def movedSurround : IO Unit := do
  let file := ScalarDemo.Sites.extended
  let h := ScalarDemo.Sites.spread
  let m := ScalarDemo.Sites.across
  let graphAt := fun d o h m c q b => beyond.atFile d o h m ⟨73,250⟩ ⟨140,249⟩ near c q b
  let moved := fun o => graphAt file o {h with extent := ⟨14,340⟩} m
  let good := moved 14 (-1) 1 4
  let bad := moved 14 0 1 4
  let _ ← check "surround original restored" (graphAt .standard 42 h m (-1) 1 4) 1 [1,1,1] false
  let _ ← check "surround original violation" (graphAt .standard 42 h m 0 1 4) 1 [1,2,2] false
  let _ ← check "surround last owner" (moved 42 0 1 4) 1 [1,2,2] false
  let _ ← check "surround reset" good 0 [1,0,0] false
  let _ ← check "surround restored" good 1 [1,1,1] false
  let _ ← check "surround disabled" bad 2 [1,3] false
  let _ ← check "surround MAX" good i64max [] true
  let t ← check "surround overflow" (moved 14 1 (i64max-2) 2) 1 [1,3] true
  unless decide (LexicalGuard.after t.cfg 1 t.next =
      some [([.int 1],false),([],true),([.int 3],false)]) do
    throw (IO.userError "surround misplaced error")
  IO.println "surround ordered error = true"
  checkEnd "surround loop" good [.int 1,.int 1,.int 0] true true false (some (false,false,false))
  checkEnd "surround witness" bad [.int 2,.int 1,.int 0] true true true (some (false,false,true))
  let .ok st := Pipeline.Surface.Front.run good "demo" | throw (IO.userError "moved file refused")
  let cx := Fragment.Capture.stepCx st
  let some (.local_ "x") := cx.resAtRec 0 ⟨246,247⟩ | throw (IO.userError "lost final x")
  let stale := (st.resAt.erase (0,246,247)).insert (0,234,235) (.local_ "x")
  let .error _ := trFull {st with resAt := stale} | throw (IO.userError "stale final x accepted")
  let some (.def_ id) := st.stateTy | throw (IO.userError "missing state type")
  let old := BlockAt.Surround.standard
  for (site,key) in [(h.record,old.record),(h.base,old.base)] do
    let some (.def_ owner) := cx.tyAtRec 0 site | throw (IO.userError "missing surrounding type")
    unless owner == id do throw (IO.userError "wrong surrounding owner")
    let table := (st.tyAt.erase (0,site.lo,site.hi)).insert (0,key.lo,key.hi) (.def_ id)
    let .error _ := trFull {st with tyAt := table} | throw (IO.userError "stale surrounding type accepted")
  IO.println "surround reset, invariant and local recordings required = true"
  for g in [moved 13 0 1 4, moved 43 0 1 4,
      graphAt file 14 {h with extent := ⟨13,340⟩} m 0 1 4,
      graphAt file 14 {h with extent := ⟨14,341⟩} m 0 1 4,
      graphAt .standard 42 h {m with extent.lo := 63} 0 1 4,
      graphAt .standard 42 h {m with extent.hi := 251} 0 1 4] do
    unless (Fragment.bounded g "demo").isNone do throw (IO.userError "invalid surrounding layout admitted")
  IO.println "surround six invalid boundaries rejected = true"

open LexicalGuard.Returns (near beyond) in
private def thresholdChecks : IO Unit := do
  let g := fun k c q b => beyond.atThreshold k .standard 42 ScalarDemo.Sites.spread
    ScalarDemo.Sites.across ⟨73,250⟩ ⟨140,249⟩ near c q b
  let loopAt := fun k => g k (-1) 1 4
  let crossAt := fun k => g k 0 1 4
  let loopPath := [Val.int 1,.int 1,.int 0]
  let crossPath := [Val.int 2,.int 1,.int 0]
  checkEnd "bound loop one" (loopAt 1) loopPath true true true (some (false,false,true))
  checkEnd "bound loop two" (loopAt 2) loopPath true true false (some (false,false,false))
  checkEnd "bound cross two" (crossAt 2) crossPath true true true (some (false,false,true))
  checkEnd "bound cross three" (crossAt 3) crossPath true true false (some (false,false,false))
  checkEnd "bound reset zero" (loopAt 0) [.int 0] true true true (some (false,false,true))
  let _ ← checkBound 1 "bound duplicate" (loopAt 1) 1 [1,1,1] false
  let _ ← checkBound 3 "bound disabled" (crossAt 3) 2 [1,3] false
  let _ ← checkBound SpockIR.i64min "bound MIN" (loopAt SpockIR.i64min) 0 [1,0,0] false
  let _ ← checkBound i64max "bound MAX" (loopAt i64max) 2 [1,2,2] false
  let _ ← checkBound i64max "bound strict" (loopAt i64max) i64max [] true
  let t ← checkBound 3 "bound mixed" (g 3 1 (i64max-2) 2) 1 [1,3] true
  unless decide (LexicalGuard.after t.cfg 1 t.next =
      some [([.int 1],false),([],true),([.int 3],false)]) do
    throw (IO.userError "bound misplaced error")
  IO.println "bound error between siblings = true"
  for k in [SpockIR.i64min-1,i64max+1] do
    unless (Fragment.bounded (loopAt k) "demo").isNone do
      throw (IO.userError "bound outside Int64 admitted")
  IO.println "bound invalid neighbors rejected = true"


open LexicalGuard.Returns (near beyond) in
private def crossingChecks : IO Unit := do
  let g := fun k => beyond.atThreshold k .standard 42 ScalarDemo.Sites.spread
    ScalarDemo.Sites.across ⟨73,250⟩ ⟨140,249⟩ near 0 1 4
  let twoSteps := [Val.int 2,.int 1,.int 0]
  checkEnd "cross prefix" (g 3) twoSteps true true false (some (false,false,false))
  checkEnd "cross advance" (g 3) (.int 3 :: twoSteps) true true true (some (false,false,true))
  checkEnd "cross raised" (g 4) (.int 3 :: twoSteps) true true false (some (false,false,false))
  checkEnd "cross revisit" (g 3) (.int 1 :: .int 3 :: twoSteps) true true false (some (false,false,false))
  let last := i64max-1
  let top := g i64max
  checkEnd "cross invalid jump" top [.int last,.int 0] false true false none
  let _ ← checkBound last "cross equal" (g last) last [1,i64max] true
  let _ ← checkBound i64max "cross before" top (last-1) [1,last] false
  let m ← checkBound i64max "cross guard" top last [1,i64max] true
  let _ ← checkBound i64max "cross outer" top i64max [] true
  unless decide (LexicalGuard.after m.cfg last m.next =
      some [([.int 1],false),([],true),([.int i64max],false)]) do
    throw (IO.userError "cross guard error position changed")
  IO.println "cross ordered guard failure = true"
  unless Pipeline.localCB m (.int (last-1)) && !Pipeline.localCB m (.int last) &&
      decide (Pipeline.succsC m (.int last) = [.int 1,.int i64max]) &&
      (Pipeline.succsC m (.int i64max)).isEmpty do
    throw (IO.userError "cross constrained boundary changed")
  IO.println "cross failed origin retains typed candidates = true"

open LexicalGuard.Returns (near beyond firstFailure) in
private def offsetChecks : IO Unit := do
  let g := fun q b => beyond.atThreshold i64max .standard 42 ScalarDemo.Sites.spread
    ScalarDemo.Sites.across ⟨73,250⟩ ⟨140,249⟩ near 0 q b
  let low := SpockIR.i64min
  let last := i64max-1
  let early := g i64max i64max
  let next := g last i64max
  checkEnd "offset at reset" early [.int 0] true true true (some (false,true,false))
  checkEnd "offset dirty edge" early [.int 1,.int 0] true false true none
  checkEnd "offset before" next [.int 0] true true false (some (false,false,false))
  checkEnd "offset first" next [.int 1,.int 0] true true true (some (false,true,false))
  checkEnd "offset beyond" next [.int 2,.int 1,.int 0] true false true none
  let _ ← checkBound i64max "offset equal" (g low (low+1)) 0 [1,1] false
  let _ ← checkBound i64max "offset enabled" (g low (low+2)) 0 [1,1,1] false
  let _ ← checkBound i64max "offset negative" (g (-1) i64max) last [1,i64max,i64max] false
  let _ ← checkBound i64max "offset zero" (g 0 i64max) last [1,i64max] false
  let _ ← checkBound i64max "offset outer" (g low low) i64max [] true
  let _ ← checkBound i64max "offset disabled" next 0 [1,1] false
  let m ← checkBound i64max "offset overflow" early 0 [1,1] true
  unless decide (LexicalGuard.after m.cfg 0 m.next =
      some [([.int 1],false),([],true),([.int 1],false)]) do
    throw (IO.userError "offset guard order changed")
  IO.println "offset error between duplicates = true"
  unless firstFailure low == i64max && firstFailure 0 == i64max &&
      firstFailure last == 1 && firstFailure i64max == 0 do
    throw (IO.userError "offset first failure changed")
  IO.println "offset signed endpoints = true"
  for bad in [g (low-1) 0,g (i64max+1) 0,g 0 (low-1),g 0 (i64max+1)] do
    if (Fragment.bounded bad "demo").isSome then
      throw (IO.userError "offset invalid literal admitted")
  IO.println "offset invalid neighbors rejected = true"

open LexicalGuard.Returns (near beyond) in
private def strideChecks : IO Unit := do
  let g := fun k c q b => beyond.atThreshold k .standard 42 ScalarDemo.Sites.spread
    ScalarDemo.Sites.across ⟨73,250⟩ ⟨140,249⟩ near c q b
  let low := SpockIR.i64min
  let stable := g 2 (-1) 0 1
  let hot := g 2 (-1) i64max 0
  let down := g 2 low 0 0
  let up := g 2 (i64max-1) 0 0
  let splitGuard := g 2 (-2) low 0
  let edge := [Val.int 1,.int 0]
  checkEnd "stride repeated" stable (.int 1 :: edge) true true false (some (false,false,false))
  checkEnd "stride named" (g 1 (-1) 0 1) edge true true true (some (false,false,true))
  checkEnd "stride neighbor" (g 2 (-1) (i64max-1) 0) edge true true false (some (false,false,false))
  checkEnd "stride guard" hot edge true true true (some (false,true,false))
  checkEnd "stride dirty" hot (.int 1 :: edge) true false true none
  checkEnd "stride descend" down [.int (low+1),.int 0] true true true (some (false,true,false))
  checkEnd "stride ascend" up [.int i64max,.int 0] true true true (some (false,true,true))
  checkEnd "stride gap" up [.int 2,.int 0] false true false none
  let _ ← check "stride restored" stable 0 [1,0,0] false
  let _ ← check "stride disabled" stable 1 [1,1] false
  let _ ← check "stride overflow" hot 1 [1,1] true
  let _ ← check "stride intermediate" stable i64max [] true
  let _ ← check "stride negative" (g 2 (-2) 0 0) 0 [1,-1,-1] false
  let _ ← check "stride minimum" down (low+1) [] true
  let _ ← check "stride maximum" (g 2 i64max 0 0) 0 [] true
  let m ← check "stride underflow" splitGuard 0 [1,-1] true
  unless decide (LexicalGuard.after m.cfg 0 m.next =
      some [([.int 1],false),([],true),([.int (-1)],false)]) &&
      decide (Pipeline.succsC m (.int 0) = [.int 1,.int (-1)]) && !Pipeline.localCB m (.int 0) do
    throw (IO.userError "stride ordered guard underflow changed")
  IO.println "stride underflow preserves typed candidates = true"
  for c in [low-1,i64max+1] do
    if (Fragment.bounded (g 2 c 0 0) "demo").isSome then
      throw (IO.userError "stride invalid initializer admitted")
  IO.println "stride invalid neighbors rejected = true"

open LexicalGuard.ThreeArm (input program) in
open ScalarDemo.Export (state) in
private def liftChecks : IO Unit := do
  let m ← check "lift enabled" input 0 [1,0,0] false
  let _ ← check "lift disabled" input 1 [1,1] false
  let load : SpockIR.Program → IO SpockIR.Ctx := fun p => do
    let .ok ctx := SpockIR.Ctx.load p | throw (IO.userError "lift context refused")
    pure ctx
  let strict ← load (program true)
  let mutant ← load (program false)
  let stripped ← load {program true with model := {(program true).model with constraints := []}}
  unless Pipeline.Lowering.checkLowering strict m do
    throw (IO.userError "lift refused the accepted three-arm model")
  IO.println "lift constrained three-arm model passed = true"
  if Pipeline.Lowering.checkLowering mutant m then
    throw (IO.userError "lift accepted a non-strict guard")
  IO.println "lift non-strict guard refused = true"
  if Pipeline.Lowering.checkLowering stripped m then
    throw (IO.userError "lift lost the retained constraint")
  IO.println "lift dropped constraint refused = true"
  for c in [strict,mutant] do
    unless decide (c.initStates.toOption = some [state 0]) &&
        decide ((c.successors (state 0)).toOption = some [state 1,state 0,state 0]) &&
        (c.stateIn (state 0)).toOption == some true &&
        (c.inModel (state 0) (state 1)).toOption == some true do
      throw (IO.userError "lift reset path changed")
  IO.println "lift both IR paths reach one in order = true"
  unless decide ((strict.successors (state 1)).toOption = some [state 1,state 1]) &&
      decide ((mutant.successors (state 1)).toOption = some [state 1,state 1,state 1]) do
    throw (IO.userError "lift guard multiplicity changed")
  IO.println "lift reachable IR multiplicity differs = true"

open LexicalGuard.ThreeArm (input program) in
open LexicalGuard.ThreeArm.Dump (bytes operator recognize) in
open ScalarDemo.Export (state decode) in
private def exportChecks : IO Unit := do
  let m ← check "export enabled" input 0 [1,0,0] false
  let _ ← check "export disabled" input 1 [1,1] false
  for strict in [true,false] do
    let raw := bytes strict
    let .ok p := decode raw | throw (IO.userError "export decoder refused")
    let op : SpockIR.BinOp := if strict then .lt else .le
    unless decide (recognize raw = some op) && decide (operator p = some op) &&
        (operator (program strict)).isNone do
      throw (IO.userError "export shape changed")
    let .ok c := SpockIR.Ctx.load p | throw (IO.userError "export context refused")
    unless Pipeline.Lowering.checkLowering c m == strict do
      throw (IO.userError "export lowering disagrees")
    let ys := if strict then [state 1,state 1] else [state 1,state 1,state 1]
    unless decide (c.initStates.toOption = some [state 0]) &&
        decide ((c.successors (state 0)).toOption = some [state 1,state 0,state 0]) &&
        (c.stateIn (state 0)).toOption == some true &&
        (c.inModel (state 0) (state 1)).toOption == some true &&
        decide ((c.successors (state 1)).toOption = some ys) do
      throw (IO.userError "export ordered path changed")
    IO.println s!"export strict={strict} recognized, checked and replayed = true"
  let raw := bytes true
  for bad in [raw.replace "\"constraints\":[0]" "\"constraints\":[]",
      raw.replace "\"Local\":1" "\"Local\":2",
      raw.replace "\"name\":\"n\"" "\"name\":\"m\"",
      raw.replace "\"demo\"" "\"other\""] do
    unless (decode bad).isOk && (recognize bad).isNone do
      throw (IO.userError "export structural control failed")
  unless (recognize (raw ++ "?")).isNone do
    throw (IO.userError "export accepted trailing garbage")
  IO.println "export rejected constraint, slot, field, model and syntax substitutions = true"

/-- Exact ast_dump --inventory outputs. Only the guard operator differs. -/
private def graphBytes (strict : Bool) : String :=
  r##"{"entry":"capture.spock","files":[{"ast":{"items":[{"Type":{"def":{"Variant":[{"name":{"span":{"hi":"## ++
  r##"12,"lo":11},"text":"A"},"payload":"None","span":{"hi":12,"lo":11}},{"name":{"span":{"hi":16,"lo":15}"## ++
  r##","text":"B"},"payload":"None","span":{"hi":16,"lo":15}}]},"name":{"span":{"hi":6,"lo":5},"text":"E"}"## ++
  r##","span":{"hi":16,"lo":0},"type_params":[]}},{"Struct":{"derived":[],"fields":[{"name":{"span":{"hi":"## ++
  r##"29,"lo":28},"text":"n"},"span":{"hi":34,"lo":28},"ty":{"kind":{"Path":[{"segments":[{"span":{"hi":34"## ++
  r##","lo":31},"text":"Int"}],"span":{"hi":34,"lo":31}},[]]},"span":{"hi":34,"lo":31}}}],"name":{"span":{"## ++
  r##""hi":25,"lo":24},"text":"S"},"span":{"hi":36,"lo":17},"type_params":[]}},{"Impl":{"items":[{"body":{"## ++
  r##""span":{"hi":84,"lo":70},"stmts":[],"tail":{"kind":{"Struct":{"base":null,"fields":[[{"span":{"hi":7"## ++
  r##"7,"lo":76},"text":"n"},{"kind":{"Int":0},"span":{"hi":80,"lo":79}}]],"path":{"segments":[{"span":{"h"## ++
  r##"i":73,"lo":72},"text":"S"}],"span":{"hi":73,"lo":72}},"type_args":[]}},"span":{"hi":82,"lo":72}}},"i"## ++
  r##"s_spec":false,"kind":"Action","name":{"span":{"hi":62,"lo":57},"text":"start"},"params":[],"ret":{"k"## ++
  r##"ind":{"Path":[{"segments":[{"span":{"hi":69,"lo":68},"text":"S"}],"span":{"hi":69,"lo":68}},[]]},"sp"## ++
  r##"an":{"hi":69,"lo":68}},"self_param":null,"span":{"hi":84,"lo":50},"type_params":[]},{"body":{"span":{"hi":286,"lo":11"## ++
  r##"2},"stmts":[{"Let":{"pattern":{"kind":{"Path":{"segments":[{"span":{"hi":127,"lo":126},"text":"x"}],"## ++
  r##""span":{"hi":127,"lo":126}}},"span":{"hi":127,"lo":126}},"span":{"hi":146,"lo":122},"ty":null,"value"## ++
  r##"":{"kind":{"Binary":{"lhs":{"kind":{"Binary":{"lhs":{"kind":{"Field":{"base":{"kind":"SelfValue","sp"## ++
  r##"an":{"hi":134,"lo":130}},"field":{"span":{"hi":136,"lo":135},"text":"n"}}},"span":{"hi":136,"lo":130"## ++
  r##"}},"op":"Add","rhs":{"kind":{"Int":1},"span":{"hi":140,"lo":139}}}},"span":{"hi":140,"lo":130}},"op""## ++
  r##":"Add","rhs":{"kind":{"Unary":{"op":"Neg","operand":{"kind":{"Int":1},"span":{"hi":145,"lo":144}}}},"## ++
  r##""span":{"hi":145,"lo":143}}}},"span":{"hi":145,"lo":130}}}}],"tail":{"kind":{"Any":{"binders":[],"bo"## ++
  r##"dy":{"Arms":[{"kind":{"Struct":{"base":null,"fields":[[{"span":{"hi":178,"lo":177},"text":"n"},{"kin"## ++
  r##"d":{"Int":1},"span":{"hi":181,"lo":180}}]],"path":{"segments":[{"span":{"hi":174,"lo":173},"text":"S"## ++
  r##""}],"span":{"hi":174,"lo":173}},"type_args":[]}},"span":{"hi":183,"lo":173}},{"kind":{"Block":{"span"## ++
  r##"":{"hi":245,"lo":197},"stmts":[{"Require":{"cond":{"kind":{"Binary":{"lhs":{"kind":{"Block":{"span":"## ++
  r##"{"hi":227,"lo":207},"stmts":[{"Let":{"pattern":{"kind":{"Path":{"segments":[{"span":{"hi":214,"lo":2"## ++
  r##"13},"text":"x"}],"span":{"hi":214,"lo":213}}},"span":{"hi":214,"lo":213}},"span":{"hi":223,"lo":209}"## ++
  r##","ty":null,"value":{"kind":{"Binary":{"lhs":{"kind":{"Path":{"segments":[{"span":{"hi":218,"lo":217}"## ++
  r##","text":"x"}],"span":{"hi":218,"lo":217}}},"span":{"hi":218,"lo":217}},"op":"Add","rhs":{"kind":{"In"## ++
  r##"t":1},"span":{"hi":222,"lo":221}}}},"span":{"hi":222,"lo":217}}}}],"tail":{"kind":{"Path":{"segments"## ++
  r##"":[{"span":{"hi":225,"lo":224},"text":"x"}],"span":{"hi":225,"lo":224}}},"span":{"hi":225,"lo":224}}"## ++
  r##"}},"span":{"hi":227,"lo":207}},"op":"## ++
  (if strict then "\"Lt\"" else "\"Le\"") ++
  r##","rhs":{"kind":{"Int":2},"span":{"hi":231,"lo":230}}}},"span":{"hi":231,"lo":207}},"span":{"hi":232,"## ++
  r##""lo":199}}}],"tail":{"kind":{"Struct":{"base":null,"fields":[[{"span":{"hi":238,"lo":237},"text":"n""## ++
  r##"},{"kind":{"Path":{"segments":[{"span":{"hi":241,"lo":240},"text":"x"}],"span":{"hi":241,"lo":240}}}"## ++
  r##","span":{"hi":241,"lo":240}}]],"path":{"segments":[{"span":{"hi":234,"lo":233},"text":"S"}],"span":{"## ++
  r##""hi":234,"lo":233}},"type_args":[]}},"span":{"hi":243,"lo":233}}}},"span":{"hi":245,"lo":197}},{"kin"## ++
  r##"d":{"Struct":{"base":null,"fields":[[{"span":{"hi":264,"lo":263},"text":"n"},{"kind":{"Path":{"segme"## ++
  r##"nts":[{"span":{"hi":267,"lo":266},"text":"x"}],"span":{"hi":267,"lo":266}}},"span":{"hi":267,"lo":26"## ++
  r##"6}}]],"path":{"segments":[{"span":{"hi":260,"lo":259},"text":"S"}],"span":{"hi":260,"lo":259}},"type"## ++
  r##"_args":[]}},"span":{"hi":269,"lo":259}}]}}},"span":{"hi":280,"lo":155}}},"is_spec":false,"kind":"Act"## ++
  r##"ion","name":{"span":{"hi":100,"lo":96},"text":"step"},"params":[],"ret":{"kind":{"Path":[{"segments""## ++
  r##":[{"span":{"hi":111,"lo":110},"text":"S"}],"span":{"hi":111,"lo":110}},[]]},"span":{"hi":111,"lo":11"## ++
  r##"0}},"self_param":{"mode":"Move","span":{"hi":105,"lo":101}},"span":{"hi":286,"lo":89},"type_params":[]},{"body":{"spa"## ++
  r##"n":{"hi":324,"lo":316},"stmts":[],"tail":{"kind":{"Bool":true},"span":{"hi":322,"lo":318}}},"is_spec"## ++
  r##"":false,"kind":"Fn","name":{"span":{"hi":301,"lo":294},"text":"allowed"},"params":[],"ret":{"kind":{"## ++
  r##""Path":[{"segments":[{"span":{"hi":315,"lo":311},"text":"Bool"}],"span":{"hi":315,"lo":311}},[]]},"s"## ++
  r##"pan":{"hi":315,"lo":311}},"self_param":{"mode":"Move","span":{"hi":306,"lo":302}},"span":{"hi":324,""## ++
  r##"lo":291},"type_params":[]},{"body":{"span":{"hi":365,"lo":351},"stmts":[],"tail":{"kind":{"Binary":{"lhs":{"kind":{"F"## ++
  r##"ield":{"base":{"kind":"SelfValue","span":{"hi":357,"lo":353}},"field":{"span":{"hi":359,"lo":358},"t"## ++
  r##"ext":"n"}}},"span":{"hi":359,"lo":353}},"op":"Lt","rhs":{"kind":{"Int":2},"span":{"hi":363,"lo":362}"## ++
  r##"}}},"span":{"hi":363,"lo":353}}},"is_spec":false,"kind":"Fn","name":{"span":{"hi":336,"lo":332},"tex"## ++
  r##"t":"safe"},"params":[],"ret":{"kind":{"Path":[{"segments":[{"span":{"hi":350,"lo":346},"text":"Bool""## ++
  r##"}],"span":{"hi":350,"lo":346}},[]]},"span":{"hi":350,"lo":346}},"self_param":{"mode":"Move","span":{"## ++
  r##""hi":341,"lo":337}},"span":{"hi":365,"lo":329},"type_params":[]}],"span":{"hi":367,"lo":37},"trait_args":[],"trait_pa"## ++
  r##"th":null,"ty":{"span":{"hi":43,"lo":42},"text":"S"},"ty_args":[],"type_params":[]}},{"Spec":{"entrie"## ++
  r##"s":[{"Set":{"key":{"span":{"hi":388,"lo":384},"text":"init"},"span":{"hi":400,"lo":384},"value":{"ki"## ++
  r##"nd":{"Path":{"segments":[{"span":{"hi":392,"lo":391},"text":"S"},{"span":{"hi":399,"lo":394},"text":"## ++
  r##""start"}],"span":{"hi":399,"lo":391}}},"span":{"hi":399,"lo":391}}}},{"Set":{"key":{"span":{"hi":405"## ++
  r##","lo":401},"text":"next"},"span":{"hi":416,"lo":401},"value":{"kind":{"Path":{"segments":[{"span":{""## ++
  r##"hi":409,"lo":408},"text":"S"},{"span":{"hi":415,"lo":411},"text":"step"}],"span":{"hi":415,"lo":408}"## ++
  r##"}},"span":{"hi":415,"lo":408}}}}],"name":{"span":{"hi":381,"lo":373},"text":"behavior"},"span":{"hi""## ++
  r##":418,"lo":368}}},{"Model":{"base":null,"entries":[{"Spec":{"span":{"hi":452,"lo":436},"spec":{"segme"## ++
  r##"nts":[{"span":{"hi":451,"lo":443},"text":"behavior"}],"span":{"hi":451,"lo":443}}}},{"Set":{"key":{""## ++
  r##"span":{"hi":468,"lo":457},"text":"constraints"},"span":{"hi":484,"lo":457},"value":{"kind":{"Seq":[{"## ++
  r##""kind":{"Path":{"segments":[{"span":{"hi":473,"lo":472},"text":"S"},{"span":{"hi":482,"lo":475},"tex"## ++
  r##"t":"allowed"}],"span":{"hi":482,"lo":472}}},"span":{"hi":482,"lo":472}}]},"span":{"hi":483,"lo":471}"## ++
  r##"}}},{"Set":{"key":{"span":{"hi":499,"lo":489},"text":"invariants"},"span":{"hi":512,"lo":489},"value"## ++
  r##"":{"kind":{"Seq":[{"kind":{"Path":{"segments":[{"span":{"hi":504,"lo":503},"text":"S"},{"span":{"hi""## ++
  r##":510,"lo":506},"text":"safe"}],"span":{"hi":510,"lo":503}}},"span":{"hi":510,"lo":503}}]},"span":{"h"## ++
  r##"i":511,"lo":502}}}},{"Set":{"key":{"span":{"hi":525,"lo":517},"text":"deadlock"},"span":{"hi":533,"l"## ++
  r##"o":517},"value":{"kind":{"Bool":true},"span":{"hi":532,"lo":528}}}}],"name":{"span":{"hi":429,"lo":4"## ++
  r##"25},"text":"demo"},"span":{"hi":535,"lo":419}}}]},"module":"capture","path":"capture.spock"}],"inven"## ++
  r##"tory":[{"fairness":0,"invariant":["S::safe"],"model":"demo","refinement":[],"step_property":[],"temp"## ++
  r##"oral":[]}],"lowered":{"demo":null},"models":["demo"],"root":"."}
"##

private def graphInventory : Lean.Json :=
  Lean.toJson [Lean.Json.mkObj [("fairness", Lean.toJson 0), ("invariant", Lean.toJson ["S::safe"]),
    ("model", .str "demo"), ("refinement", Lean.toJson ([] : List String)),
    ("step_property", Lean.toJson ([] : List String)), ("temporal", Lean.toJson ([] : List String))]]

open LexicalGuard.ThreeArm in
private def graphChecks : IO Unit := do
  let .ok j := Lean.Json.parse (graphBytes true) | throw (IO.userError "strict graph JSON")
  let .ok g := decodeGraph j | throw (IO.userError "strict graph decode")
  let expected := encGraph File.graph
  unless encGraph g == expected && j == expected.setObjVal! "inventory" graphInventory &&
      encGraph input != expected do
    throw (IO.userError "export graph or inventory mismatch")
  let some src := Fragment.bounded g "demo" | throw (IO.userError "strict graph invalid")
  unless src.size.nodes == 74 && src.size.depth == 14 do
    throw (IO.userError "export graph size mismatch")
  IO.println "strict graph matches complete capture and inventory = true"
  let m ← check "file enabled" g 0 [1,0,0] false
  let _ ← check "file disabled" g 1 [1,1] false
  let _ ← check "file initializer overflow" g SpockIR.i64max [] true
  let .ok other := Lean.Json.parse (graphBytes false) >>= decodeGraph
    | throw (IO.userError "changed graph decode")
  let .ok t := accept other "demo" | throw (IO.userError "changed graph rejected")
  unless (Fragment.bounded other "demo").isNone && encGraph other != expected do
    throw (IO.userError "changed graph entered the strict fragment")
  for strict in [true,false] do
    let .ok p := ScalarDemo.Export.decode (Dump.bytes strict) | throw (IO.userError "file IR decode")
    let .ok c := SpockIR.Ctx.load p | throw (IO.userError "file IR load")
    unless Pipeline.Lowering.checkLowering c m == strict &&
        Pipeline.Lowering.checkLowering c t.model.M == !strict do
      throw (IO.userError "file lowering pair mismatch")
  IO.println "file matched pairs passed and both crossed guards refused = true"

open LexicalGuard.ThreeArm in
private def unaryChecks : IO Unit := do
  let top := SpockIR.i64max
  for k in [0,1,2,top] do
    let g := File.family k
    let some src := Fragment.bounded g "demo" | throw (IO.userError "unary validity")
    let .ok t := accept g "demo" | throw (IO.userError "unary acceptance")
    let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "unary checker")
    let some (.def_ id) := st.stateTy | throw (IO.userError "unary state")
    let cx := Fragment.Capture.stepCx st
    for (p,mark) in File.writes do
      unless cx.tyAtRec 0 p == some (mark.ty id) do throw (IO.userError "unary type recording")
    for pos in [217,224,240,266] do
      let some (.local_ "x") := cx.resAtRec 0 ⟨pos,pos+1⟩
        | throw (IO.userError "unary local resolution")
    unless src.size.nodes == 74 && src.size.depth == 14 && t.invNames == ["safe"] &&
        (cx.tyAtRec 0 ⟨130,140⟩).isNone &&
        (encGraph g == encGraph File.graph) == (k == 1) &&
        Pipeline.Lowering.checkLowering (Dump.ctx .lt) t.model.M == (k == 1) &&
        !(Pipeline.Lowering.checkLowering (Dump.ctx .le) t.model.M) do
      throw (IO.userError "unary identity or lowering")
  for k in [-1,top+1,SpockIR.i64min] do
    unless (Fragment.bounded (File.family k) "demo").isNone do
      throw (IO.userError "unary operand outside range")
  IO.println "unary range, recordings and strict-only capture match = true"
  let g := File.family 2
  let _ ← check "unary restored" g 0 [1,-1,-1] false
  let _ ← check "unary disabled" g 2 [1,1] false
  let _ ← check "unary intermediate" g top [] true
  let _ ← check "unary underflow" g SpockIR.i64min [] true
  let _ ← check "unary guard overflow" (File.family 0) (top-1) [1,top] true
  let _ ← check "unary largest operand" (File.family top) 0 [1,1-top,1-top] false
  let _ ← check "unary reachable failure" (File.family top) (1-top) [] true
  pure ()

/-- The k = 2 exports differ from the strict k = 1 files by exactly one
digit each. Keep the original spans, inventory and model settings. -/
private def descentGraph : String :=
  (graphBytes true).replace r#"{"op":"Neg","operand":{"kind":{"Int":1}"#
    r#"{"op":"Neg","operand":{"kind":{"Int":2}"#

private def descentIR : String :=
  (LexicalGuard.ThreeArm.Dump.bytes true).replace r#"["Neg",{"kind":{"Int":1}"#
    r#"["Neg",{"kind":{"Int":2}"#

open LexicalGuard.ThreeArm in
open ScalarDemo.Export (state decode) in
open Pipeline.Lowering in
private def descentChecks : IO Unit := do
  let .ok j := Lean.Json.parse descentGraph | throw (IO.userError "descent graph JSON")
  let .ok g := decodeGraph j | throw (IO.userError "descent graph decode")
  let expected := encGraph (File.family 2)
  unless encGraph g == expected && j == expected.setObjVal! "inventory" graphInventory &&
      encGraph g != encGraph File.graph do throw (IO.userError "descent graph or inventory")
  let .ok t := accept g "demo" | throw (IO.userError "descent acceptance")
  let .ok u := accept File.graph "demo" | throw (IO.userError "strict acceptance")
  let .ok p := decode descentIR | throw (IO.userError "descent IR decode")
  let .ok c := SpockIR.Ctx.load p | throw (IO.userError "descent IR load")
  unless t.invNames == ["safe"] && Dump.Descent.matchesIR p && (Dump.operator p).isNone &&
      !(Dump.Descent.matchesIR (Dump.tree .lt)) && !(Dump.Descent.matchesIR (Dump.tree .le)) do
    throw (IO.userError "descent identity")
  unless checkLowering c t.model.M && checkLowering (Dump.ctx .lt) u.model.M &&
      !(checkLowering c u.model.M) && !(checkLowering (Dump.ctx .lt) t.model.M) do
    throw (IO.userError "descent lowering pairs")
  IO.println "descent graph, IR, aligned and crossed lowering pairs = true"
  let lo := SpockIR.i64min
  unless decide (c.initStates.toOption = some [state 0]) do throw (IO.userError "descent reset")
  for (n,ns) in [(0,[1,-1,-1]),(1,[1,0,0]),(lo+1,[1,lo,lo])] do
    let _ ← check "descent" g n ns false
    let .ok xs := c.successors (state n) | throw (IO.userError "descent IR step")
    unless decide (xs = ns.map state) && (c.stateIn (state n)).toOption == some true &&
        (c.predicate 1 (state n)).toOption == some true &&
        xs.all (fun v => (c.inModel (state n) v).toOption == some true) do
      throw (IO.userError "descent IR outcomes")
  let _ ← check "descent" g lo [] true
  let .error (.undefined msg) := c.successors (state lo) | throw (IO.userError "descent IR failure")
  unless msg == "integer overflow: -9223372036854775809" &&
      (c.stateIn (state lo)).toOption == some true && (c.predicate 1 (state lo)).toOption == some true &&
      (c.predicate 1 (state 2)).toOption == some false do
    throw (IO.userError "descent boundary or invariant")
  IO.println "descent IR underflow at MIN with invariant true, false at 2 = true"

/- Parameterized IR terms, independent of the two byte fixtures above.
A false guard skips one return. An overflowing guard still emits an
ordered error between two returns and prevents a complete expansion. -/
open LexicalGuard.ThreeArm in
open ScalarDemo.Export (state) in
open Pipeline.Lowering in
private def parameterChecks : IO Unit := do
  let top := SpockIR.i64max
  let operands := [0,1,2,3,top]
  for k in operands do
    let .ok c := SpockIR.Ctx.load (Dump.Unary.program k) | throw (IO.userError "parameter load")
    for j in operands do
      let .ok t := accept (File.family j) "demo" | throw (IO.userError "parameter acceptance")
      unless t.invNames == ["safe"] && checkLowering c t.model.M == (j == k) do
        throw (IO.userError "parameter lowering matrix")
  IO.println "parameter five aligned, twenty crossed = true"
  for (k,n,ns) in [(0,0,[1,1]),(0,1,[1,2]),(3,0,[1,-2,-2]),(top,0,[1,1-top,1-top])] do
    let _ ← check s!"parameter {k}" (File.family k) n ns false
    let c := Dump.Unary.run k
    let .ok xs := c.successors (state n) | throw (IO.userError "parameter step")
    unless decide (xs = ns.map state) && xs.all (fun v =>
        (c.inModel (state n) v).toOption == some true) do throw (IO.userError "parameter outcomes")
  let z := Dump.Unary.run 0
  unless (z.predicate 1 (state 2)).toOption == some false do
    throw (IO.userError "parameter violation")
  let _ ← check "parameter mixed" (File.family 0) (top-1) [1,top] true
  let [some (.ok () a),some (.err (.undefined msg) _),some (.ok () b)] :=
    SpockIR.outs (SpockIR.actionProg z SpockIR.maxDepth z.prog.model.next [state (top-1)])
    | throw (IO.userError "parameter mixed stream")
  let .error (.undefined guardMsg) := z.successors (state (top-1))
    | throw (IO.userError "parameter mixed collection")
  unless decide (a = state 1 ∧ b = state top) && msg == "integer overflow: 9223372036854775808" &&
      guardMsg == msg do throw (IO.userError "parameter mixed order or error")
  let _ ← check "parameter initializer" (File.family top) (1-top) [] true
  let c := Dump.Unary.run top
  let .error (.undefined initMsg) := c.successors (state (1-top))
    | throw (IO.userError "parameter initializer failure")
  unless initMsg == s!"integer overflow: {2-top-top}" &&
      (c.predicate 1 (state (1-top))).toOption == some true do
    throw (IO.userError "parameter initializer or predicate")
  IO.println "parameter zero violates at 2, MAX underflows with invariant true = true"

/- Exercise incoming edges at the boundary. The long prefix to MAX-1
is proved by induction in File.zero_boundary. -/
open LexicalGuard.ThreeArm in
open ScalarDemo.Export (state) in
private def reflectChecks : IO Unit := do
  let top := SpockIR.i64max
  let g := File.family 0
  let some src := Fragment.bounded g "demo" | throw (IO.userError "reflection validity")
  let c := Dump.Unary.run 0
  for (n,ns,err) in [(top-2,[1,top-1],false),(top-1,[1,top],true),(top,[],true)] do
    let m ← check "reflection" g n ns err
    let raw := successors src (row "n" n)
    let typed := m.evA (targetEnv n) m.next
    let ir := c.successors (state n)
    match ir with
    | .ok xs =>
      unless !err && decide (xs = ns.map state) do throw (IO.userError "reflection list")
    | .error (.undefined msg) =>
      unless err && msg == "integer overflow: 9223372036854775808" do
        throw (IO.userError "reflection overflow")
    | _ => throw (IO.userError "reflection IR error")
    for j in [1,top-1,top] do
      let srcEdge := (expansion raw).any (fun rs => decide (row "n" j ∈ rs)) &&
        predicate src.layout src.constraint (row "n" j) == some true
      let irEdge := ir.toOption.any (fun xs => xs.any (fun v => decide (v = state j))) &&
        (c.inModel (state n) (state j)).toOption == some true
      let typedEdge := decide (TypedTLA.Val.int j ∈ typed.1) && m.inModel (.int n) (.int j) == some true
      unless srcEdge == irEdge && irEdge == (!err && ns.contains j) &&
          typedEdge == ns.contains j do throw (IO.userError "reflection edge mismatch")
  IO.println "reflection MAX-1 shared, MAX typed only with no raw successor = true"

open LexicalGuard.ThreeArm in
open ScalarDemo.Export (state) in
private def checkUnaryTrace (label : String) (k : Int) (tr : List Val)
    (expected : Option Int) (failed := false) : IO Unit := do
  let g := File.family k
  let some src := Fragment.bounded g "demo" | throw (IO.userError "trace validity")
  let .ok t := accept g "demo" | throw (IO.userError "trace acceptance")
  let m := t.model.M
  let .ok c := SpockIR.Ctx.load (Dump.Unary.program k) | throw (IO.userError "trace load")
  let typed := if clean m tr && isTraceCB m tr then tr.head? else none
  unless sourceEndpoint src tr == expected.map (row "n") &&
      irEndpoint c tr == expected && typed == expected.map Val.int do
    throw (IO.userError s!"unary trace {label} path mismatch")
  if let some n := expected then
    let srcErr := (expansion (successors src (row "n" n))).isNone
    let typedErr := (m.evA (targetEnv n) m.next).2
    let irErr ← match c.successors (state n) with
      | .ok _ => pure false
      | .error (.undefined _) => pure true
      | _ => throw (IO.userError "trace unexpected IR error")
    unless srcErr == failed && typedErr == failed && irErr == failed do
      throw (IO.userError s!"unary trace {label} failure mismatch")
  IO.println s!"unary trace {label} endpoint={repr expected} admitted={expected.isSome} failure={repr (expected.map fun _ => failed)}"

private def unaryTraces : IO Unit := do
  checkUnaryTrace "reset" 0 [.int 0] (some 0)
  checkUnaryTrace "repeat" 1 [.int 1,.int 1,.int 0] (some 1)
  checkUnaryTrace "ordered" 3 [.int 1,.int (-4),.int (-2),.int 0] (some 1)
  checkUnaryTrace "skipped" 3 [.int 1,.int (-4),.int 0] none
  checkUnaryTrace "false repeat" 3 [.int 0,.int 0] none
  checkUnaryTrace "malformed" 0 [.int 1,.bool true,.int 0] none
  checkUnaryTrace "backwards" 0 [.int 0,.int 1] none
  checkUnaryTrace "empty" 1 [] none
  checkUnaryTrace "final overflow" i64max [.int (1-i64max),.int 0] (some (1-i64max)) true
  checkUnaryTrace "blocked" i64max [.int 1,.int (1-i64max),.int 0] none
  checkUnaryTrace "alternate" i64max [.int 1,.int 0] (some 1)

open LexicalGuard.ThreeArm in
open ScalarDemo.Export (state) in
private def checkUnaryNamed (label : String) (k : Int) (tr : List Val)
    (expected : Option (Bool × Bool)) : IO Unit := do
  let g := File.family k
  let some src := Fragment.bounded g "demo" | throw (IO.userError "named validity")
  let .ok t := accept g "demo" | throw (IO.userError "named acceptance")
  let m := t.model.M
  let .ok c := SpockIR.Ctx.load (Dump.Unary.program k) | throw (IO.userError "named load")
  unless Pipeline.Lowering.checkLowering c m && src.invariant.path == ["S","safe"] &&
      t.invNames == ["safe"] && c.prog.model.invariants == [1] &&
      c.prog.fns.toList.map (·.name) == ["S::allowed","S::safe"] do
    throw (IO.userError s!"unary named {label} selection mismatch")
  let some f := c.prog.model.invariants[0]? | throw (IO.userError "missing IR invariant")
  let some p := m.invs[0]? | throw (IO.userError "missing typed invariant")
  let source := (sourceEndpoint src tr).bind fun r =>
    (predicate src.layout src.invariant r).map (·, (expansion (successors src r)).isNone)
  let typed := (if clean m tr && isTraceCB m tr then tr.head? else none).bind fun s =>
    match m.ev (Pipeline.Model.env s) p with
    | .ok (.bool b) => some (b, (m.evA (Pipeline.Model.env s) m.next).2)
    | _ => none
  let ir ← match irEndpoint c tr with
    | none => pure none
    | some n => do
      let .ok b := c.predicate f (state n) | throw (IO.userError "IR predicate error")
      match c.successors (state n) with
      | .ok _ => pure (some (b,false))
      | .error (.undefined _) => pure (some (b,true))
      | _ => throw (IO.userError "unexpected IR expansion error")
  unless source == expected && typed == expected && ir == expected do
    throw (IO.userError s!"unary named {label} result mismatch")
  let violation := expected.any fun pair => !pair.1
  unless sourceHit src tr 0 == violation && replayNamedInvC m tr 0 == violation &&
      !(sourceHit src tr 1) && !(replayNamedInvC m tr 1) && c.prog.model.invariants[1]?.isNone do
    throw (IO.userError s!"unary named {label} index mismatch")
  IO.println s!"unary named {label} (holds, error)={repr expected} witness={violation} wrongIndex=false"

private def unaryNamed : IO Unit := do
  let bad := [Val.int 2,.int 1,.int 0]
  checkUnaryNamed "violation" 0 bad (some (false,false))
  checkUnaryNamed "crossed" 1 bad none
  checkUnaryNamed "skipped" 0 [.int 2,.int 0] none
  checkUnaryNamed "returned" 0 (.int 1 :: bad) (some (true,false))
  checkUnaryNamed "repeat" 0 [.int 2,.int 1,.int 1,.int 0] (some (false,false))
  checkUnaryNamed "stutter" 1 [.int 1,.int 1,.int 0] (some (true,false))
  checkUnaryNamed "overflow" i64max [.int (1-i64max),.int 0] (some (true,true))
  checkUnaryNamed "escape" i64max [.int 2,.int (1-i64max),.int 0] none

open LexicalGuard.ThreeArm in
open ScalarDemo.Export (state) in
private def checkUnaryEnd (label : String) (k : Int) (tr : List Val)
    (member complete bare : Bool) (expected : Option (Bool × Bool × Bool)) : IO Unit := do
  let .ok c := SpockIR.Ctx.load (Dump.Unary.program k) | throw (IO.userError "end load")
  unless c.prog.model.deadlock && c.prog.model.terminal.isNone do
    throw (IO.userError "unary end policy")
  let observed ← match irEndpoint c tr with
    | none => pure none
    | some n => do
      let .ok holds := c.predicate 1 (state n) | throw (IO.userError "end predicate")
      match c.successors (state n) with
      | .ok xs =>
        unless (c.inModel (state n) (state 1)).toOption == some true &&
            decide (xs.head? = some (state 1)) do throw (IO.userError "unary end first return")
        pure (some (xs.isEmpty,false,!holds))
      | .error (.undefined _) => pure (some (false,true,!holds))
      | _ => throw (IO.userError "unexpected end failure")
  unless observed == expected do throw (IO.userError s!"unary end {label} IR mismatch")
  checkEnd ("unary " ++ label) (File.family k) tr member complete bare expected

open LexicalGuard.ThreeArm in
open ScalarDemo.Export (state) in
private def unaryEnds : IO Unit := do
  checkUnaryEnd "live" 1 [.int 1,.int 0] true true false (some (false,false,false))
  checkUnaryEnd "violating" 0 [.int 2,.int 1,.int 0] true true true (some (false,false,true))
  checkUnaryEnd "failed" i64max [.int (1-i64max),.int 0] true true true (some (false,true,false))
  checkUnaryEnd "blocked" i64max [.int 1,.int (1-i64max),.int 0] false false false none
  checkUnaryEnd "crossed" 1 [.int 2,.int 1,.int 0] false true false none
  -- Evaluate the long-prefix endpoints directly. File.raw_endpoints proves reachability.
  for (k,n,ns,outside) in [(0,i64max-1,[1,i64max],i64max+1),
      (2,SpockIR.i64min,[],SpockIR.i64min-1)] do
    let g := File.family k
    let some src := Fragment.bounded g "demo" | throw (IO.userError "raw end validity")
    let .ok t := accept g "demo" | throw (IO.userError "raw end acceptance")
    let m := t.model.M
    let c := Dump.Unary.run k
    let raw := successors src (row "n" n)
    let vals := m.evA (targetEnv n) m.next
    let .error (.undefined msg) := c.successors (state n) | throw (IO.userError "raw end IR")
    unless raw == (ns.map (row "n"),true) && vals == (ns.map Val.int,true) &&
        (expansion raw).isNone && !(Pipeline.localCB m (.int n)) &&
        msg == s!"integer overflow: {outside}" do
      throw (IO.userError s!"raw end mismatch at {n}")
    IO.println s!"unary end n={n} raw={repr ns} error={vals.2} deadlock={!vals.2 && vals.1.isEmpty}"

/-- With stride 2^62 the second decrement lands exactly on MIN.
Increasing the stride by one moves the failure back one edge. -/
private def unaryFaults : IO Unit := do
  let d : Int := 4611686018427387904
  let first := [Val.int (-d),.int 0]
  let second := Val.int SpockIR.i64min :: first
  let larger := [Val.int (-d-1),.int 0]
  let live := some (false,false,false)
  let failed := some (false,true,false)
  checkUnaryEnd "fits MIN" (d+1) first true true false live
  checkUnaryEnd "from MIN" (d+1) second true true true failed
  checkUnaryEnd "early underflow" (d+2) larger true true true failed
  checkUnaryEnd "wrong stride" (d+2) first false true false none
  checkUnaryEnd "past failure" (d+2) (.int 1 :: larger) false false false none
  checkUnaryEnd "other arm" (d+2) [.int 1,.int 0] true true false live
  checkUnaryEnd "reset repeat" 1 [.int 0,.int 0] true true false live
  checkUnaryEnd "named only" 0 [.int 3,.int 2,.int 1,.int 0] true true true (some (false,false,true))

/-- Check every nonempty chronological prefix with the same three
evaluators as the final endpoint. Expected pairs are (holds, error). -/
private def checkPrefixes (label : String) (k : Int) (tr : List Val)
    (earlier : List (Bool × Bool)) (last : Option (Bool × Bool)) : IO Unit := do
  unless tr.length == earlier.length + 1 do throw (IO.userError "prefix count")
  for i in [:earlier.length] do
    let pre := tr.drop (tr.length - (i+1))
    checkUnaryNamed s!"{label} prefix {i+1}" k pre earlier[i]?
  checkUnaryNamed s!"{label} final" k tr last

open LexicalGuard.ThreeArm in
open ScalarDemo.Export (state) in
private def unaryPrefixes : IO Unit := do
  let good := (true,false)
  let bad := (false,false)
  let err := (true,true)
  let d : Int := 4611686018427387904
  let path := [Val.int SpockIR.i64min,.int (-d),.int 0]
  checkPrefixes "through MIN" (d+1) path [good,good] (some err)
  checkPrefixes "blocked after MIN" (d+1) (.int 1 :: path) [good,good,err] none
  checkPrefixes "overlap precursor" 0 [.int 3,.int 2,.int 1,.int 0] [good,good,bad] (some bad)
  checkPrefixes "returned twice" 0 [.int 1,.int 1,.int 2,.int 1,.int 0]
    [good,good,bad,good] (some good)
  checkPrefixes "loop" 1 [.int 0,.int 0] [good] (some good)
  -- Check the last edge directly. File.zero_predecessor handles the long prefix.
  let c := Dump.Unary.run 0
  let prev := state (i64max-2)
  let dst := state (i64max-1)
  let .ok xs := c.successors prev | throw (IO.userError "predecessor failed")
  let .error (.undefined _) := c.successors dst | throw (IO.userError "expected guard error")
  unless (c.predicate 1 prev).toOption == some false && xs.any (fun s => decide (s = dst)) &&
      (c.inModel prev dst).toOption == some true do throw (IO.userError "missing earlier violation")
  IO.println "unary prefix MAX-2 violates safe before the guard error at MAX-1"

/- Scan chronological prefixes of the supplied newest-first lists.
Check the visits themselves, including any repeats before the first hit. -/
open LexicalGuard.ThreeArm in
private def checkFirst (label : String) (k : Int) (tr : List Val)
    (expected : Option (List Val)) (last : Option (Bool × Bool)) : IO Unit := do
  checkUnaryNamed ("first " ++ label) k tr last
  let some src := Fragment.bounded (File.family k) "demo" | throw (IO.userError "first validity")
  let .ok t := accept (File.family k) "demo" | throw (IO.userError "first acceptance")
  let c := Dump.Unary.run k
  let source := File.Scan.scan tr fun p => sourceHit src p 0
  let typed := File.Scan.scan tr fun p => replayNamedInvC t.model.M p 0
  let ir := File.Scan.scan tr (File.Scan.irHit c)
  unless source == expected && typed == expected && ir == expected do
    throw (IO.userError s!"earliest {label} mismatch")
  IO.println s!"unary earliest {label} found={expected.isSome} length={repr (expected.map List.length)}"

private def unaryFirst : IO Unit := do
  let hit := [Val.int 2,.int 1,.int 0]
  let delayed := [Val.int 2,.int 1,.int 1,.int 0]
  let bad := some (false,false)
  let good := some (true,false)
  checkFirst "exact" 0 hit (some hit) bad
  checkFirst "multiple" 0 (.int 3 :: hit) (some hit) bad
  checkFirst "repeated" 0 (.int 2 :: .int 1 :: delayed) (some delayed) bad
  checkFirst "return" 0 (.int 1 :: hit) (some hit) good
  checkFirst "crossed" 1 hit none none
  checkFirst "stable" 1 [.int 0,.int 0] none good
  checkFirst "fault" i64max [.int (1-i64max),.int 0] none (some (true,true))
  checkFirst "reset only" 0 [.int 0] none good
  checkFirst "delayed" 0 delayed (some delayed) bad
  checkFirst "late recovery" 0 [.int 1,.int 3,.int 2,.int 1,.int 1,.int 0] (some delayed) good
  checkFirst "broken tail" 0 (.bool false :: hit) (some hit) none
  checkFirst "gap" 0 [.int 2,.int 0] none none
  checkFirst "fault escape" i64max [.int 2,.int (1-i64max),.int 0] none none
  checkFirst "empty" 0 [] none none

/- Compare ordinary replay of the returned visits with ordinary replay
of the entire admitted path. Recovery and endpoint faults separate them. -/
open LexicalGuard.ThreeArm in
open ScalarDemo.Export (state) in
private def checkWitness (label : String) (k : Int) (tr : List Val)
    (expected : Option (List Val)) (last fault : Bool) : IO Unit := do
  let some src := Fragment.bounded (File.family k) "demo" | throw (IO.userError "witness validity")
  let .ok t := accept (File.family k) "demo" | throw (IO.userError "witness acceptance")
  let m := t.model.M
  let c := Dump.Unary.run k
  let some r := sourceEndpoint src tr | throw (IO.userError s!"witness {label} source path")
  unless clean m tr && isTraceCB m tr && (irEndpoint c tr).isSome &&
      Pipeline.replayC m tr == last && (expansion (successors src r)).isNone == fault do
    throw (IO.userError s!"witness {label} endpoint")
  let named := File.Scan.scan tr fun p => sourceHit src p 0
  let ordinary := File.Scan.scan tr (Pipeline.replayC m)
  unless named == expected && ordinary == (if named.isNone && fault then some tr else named) do
    throw (IO.userError s!"witness {label} selection")
  if let some pre := named then
    unless clean m pre && isTraceCB m pre && Pipeline.replayC m pre &&
        replayNamedInvC m pre 0 && !replayNamedInvC m pre 1 && File.Scan.irHit c pre &&
        File.Scan.scan pre (fun p => replayNamedInvC m p 0) == some pre do
      throw (IO.userError s!"witness {label} replay")
    let some dst := sourceEndpoint src pre | throw (IO.userError "witness source endpoint")
    let some s := pre.head? | throw (IO.userError "witness empty")
    let .ok xs := c.successors (state 2) | throw (IO.userError "witness IR expansion")
    unless dst == row "n" 2 && s == .int 2 && irEndpoint c pre == some 2 &&
        successors src dst == ([1,3].map (row "n"),false) &&
        m.evA (Pipeline.Model.env s) m.next == ([.int 1,.int 3],false) &&
        decide (xs = [state 1,state 3]) do
      throw (IO.userError s!"witness {label} ordered expansion")
    for i in [1:pre.length] do
      let p := pre.drop (pre.length - i)
      unless clean m p && isTraceCB m p && !Pipeline.replayC m p &&
          p.head?.any (Pipeline.localCB m) do
        throw (IO.userError s!"witness {label} prior visit {i}")
  IO.println s!"unary witness {label} named={named.isSome} ordinary={ordinary.isSome} last={last} fault={fault}"

private def unaryWitness : IO Unit := do
  let hit := [Val.int 2,.int 1,.int 0]
  let repeated := [Val.int 2,.int 1,.int 1,.int 0]
  checkWitness "recovery" 0 (.int 1 :: hit) (some hit) false false
  checkWitness "revisit" 0 (.int 2 :: .int 1 :: repeated) (some repeated) true false
  checkWitness "at end" 0 hit (some hit) true false
  checkWitness "stutter" 1 [.int 1,.int 1,.int 0] none false false
  checkWitness "expansion only" i64max [.int (1-i64max),.int 0] none true true
  checkWitness "reset" 0 [.int 0] none false false

/- Enumerate replayable prefixes longest first, independently of the
chronological scan. Every indexed witness must contain the same first cut. -/
open LexicalGuard.ThreeArm in
private def checkConverse (label : String) (k : Int) (tr : List Val)
    (lengths : List Nat) (last : Bool) : IO Unit := do
  let some src := Fragment.bounded (File.family k) "demo" | throw (IO.userError "converse validity")
  let .ok t := accept (File.family k) "demo" | throw (IO.userError "converse acceptance")
  let m := t.model.M
  let c := Dump.Unary.run k
  unless clean m tr && isTraceCB m tr && (sourceEndpoint src tr).isSome &&
      (irEndpoint c tr).isSome && Pipeline.replayC m tr == last do
    throw (IO.userError s!"converse {label} admission")
  let visits := (List.range tr.length).map fun j => tr.drop j
  let named := fun p => replayNamedInvC m p 0
  let source := fun p => sourceHit src p 0
  let ir := File.Scan.irHit c
  let hits := visits.filter named
  unless hits.map List.length == lengths && visits.filter source == hits &&
      visits.filter ir == hits && !visits.any (fun p => replayNamedInvC m p 1) do
    throw (IO.userError s!"converse {label} witnesses")
  let cut := hits.getLast?
  let same := fun p => File.Scan.scan p source == cut && File.Scan.scan p named == cut &&
    File.Scan.scan p ir == cut
  unless same tr do throw (IO.userError s!"converse {label} full scan")
  for p in hits do
    unless cut.any (fun first => first.isSuffixOf p) && same p do
      throw (IO.userError s!"converse {label} least prefix")
  IO.println s!"unary converse {label} lengths={repr lengths} found={cut.isSome} last={last}"

private def unaryConverse : IO Unit := do
  let hit := [Val.int 2,.int 1,.int 0]
  checkConverse "same endpoint" 0 (.int 2 :: .int 1 :: hit) [5,3] true
  checkConverse "consecutive" 0 (.int 4 :: .int 3 :: hit) [5,4,3] true
  checkConverse "recovered" 0 ([1,4,3,2,1,3,2,1,1,0].map Val.int) [9,8,7,5,4] false
  checkConverse "only final" 0 hit [3] true
  checkConverse "stutter" 1 [.int 1,.int 1,.int 1,.int 0] [] false
  checkConverse "only fault" i64max [.int (2-i64max),.int 1,.int 0] [] true

/- Check each obligation independently. All three scans may miss even
when a supplied set omits a successor or contains a failed origin. -/
open LexicalGuard.ThreeArm in
private def checkCoverCase (label : String) (k : Int) (paths : List (List Val))
    (expected : Bool × Bool × Bool × Bool × Bool × Bool) : IO Unit := do
  let some src := Fragment.bounded (File.family k) "demo" | throw (IO.userError "cover validity")
  let .ok t := accept (File.family k) "demo" | throw (IO.userError "cover acceptance")
  let m := t.model.M
  let c := Dump.Unary.run k
  let xs := File.Scan.endpoints paths
  let admitted := paths.all fun p => clean m p && isTraceCB m p
  let miss := paths.all fun p =>
    (File.Scan.scan p (fun q => sourceHit src q 0)).isNone &&
    (File.Scan.scan p (fun q => replayNamedInvC m q 0)).isNone &&
    (File.Scan.scan p (File.Scan.irHit c)).isNone
  let expanded := xs.all fun x => (c.successors x).toOption.isSome
  let holds := xs.all fun x => (c.predicate 1 x).toOption == some true
  let closed := File.Scan.closed c xs
  let pass := File.Scan.checkCover src m k paths
  unless (admitted,miss,expanded,holds,closed,pass) == expected do
    throw (IO.userError s!"cover {label} mismatch {admitted} {miss} {expanded} {holds} {closed} {pass}")
  IO.println s!"unary cover {label} admitted={admitted} miss={miss} expanded={expanded} holds={holds} closed={closed} pass={pass}"

private def unaryCover : IO Unit := do
  let start := [Val.int 0]
  let next := Val.int 1 :: start
  let complete := (true,true,true,true,true,true)
  let partialSet := (true,true,true,true,false,false)
  checkCoverCase "cycle" 1 [start,next] complete
  checkCoverCase "reordered repeat" 1 [.int 1 :: next,start,next] complete
  checkCoverCase "empty set" 1 [] partialSet
  checkCoverCase "missing reset" 1 [next] partialSet
  checkCoverCase "missing successor" 1 [start] partialSet
  checkCoverCase "empty path" 1 [start,next,[]] (false,true,true,true,true,false)
  checkCoverCase "bad edge" 1 [start,next,[.int 0,.int 1,.int 0]] (false,true,true,true,true,false)
  checkCoverCase "same sample" 0 [start,next] partialSet
  checkCoverCase "named" 0 [start,next,.int 2 :: next] (true,false,true,false,false,false)
  checkCoverCase "fault" i64max [start,next,.int (1-i64max) :: start,.int (2-i64max) :: next]
    (true,true,false,true,false,false)

/- Check the budget before any large allocation. Missing evidence occurs
on both sides of the safety boundary. All returned traces are replayed. -/
open LexicalGuard.ThreeArm in
private def checkDual (label : String) (k : Int) (budget count : Nat)
    (full covered : Bool) (expected : Option (List Int)) : IO Unit := do
  let some src := Fragment.bounded (File.family k) "demo" | throw (IO.userError "dual validity")
  let .ok t := accept (File.family k) "demo" | throw (IO.userError "dual acceptance")
  let m := t.model.M
  let c := Dump.Unary.run k
  let paths : List (List Val) := if full then [[.int 0],[.int 1,.int 0]] else [[.int 0]]
  let cert := File.Scan.checkCover src m k paths
  let edges := File.Scan.edgeCount k
  let out := File.Scan.counterPath k budget
  unless cert == covered && edges == count && out == expected.map (List.map Val.int) &&
      !(cert && out.isSome) do throw (IO.userError s!"dual {label} selection")
  if let some tr := out then
    let some (.int n) := tr.head? | throw (IO.userError "dual head")
    let named := k == 0
    let fault := decide (1 < k)
    let ir := ScalarDemo.Export.state n
    unless tr.length == count + 1 && count ≤ budget && clean m tr && isTraceCB m tr &&
        Pipeline.replayC m tr && replayNamedInvC m tr 0 == named &&
        !replayNamedInvC m tr 1 && sourceHit src tr 0 == named && File.Scan.irHit c tr == named &&
        sourceEndpoint src tr == some (row "n" n) && irEndpoint c tr == some n &&
        (expansion (successors src (row "n" n))).isNone == fault &&
        (m.evA (Pipeline.Model.env (.int n)) m.next).2 == fault &&
        (c.successors ir).toOption.isNone == fault do
      throw (IO.userError s!"dual {label} replay")
  IO.println s!"unary dual {label} edges={edges} budget={budget} cover={cert} witness={out.isSome}"

private def unaryDual : IO Unit := do
  checkDual "safe" 1 0 0 true true none
  checkDual "safe incomplete" 1 3 0 false false none
  checkDual "named short" 0 1 2 true false none
  checkDual "named exact" 0 2 2 true false (some [2,1,0])
  checkDual "symbolic bound" 2 3 9223372036854775808 true false none
  checkDual "MAX" i64max 1 1 true false (some [1-i64max,0])
  let d : Int := 4611686018427387904
  checkDual "MIN short" (d+1) 1 2 true false none
  checkDual "MIN exact" (d+1) 2 2 true false (some [SpockIR.i64min,-d,0])
  checkDual "past MIN" (d+2) 2 1 true false (some [-d-1,0])
  let r : Int := 3074457345618258602
  checkDual "remainder" (r+1) 4 3 true false (some [-3*r,-2*r,-r,0])

/-- Compare the source condition and named replay on the very same supplied trace.
Membership can survive an error, and cleanliness alone cannot establish a path. -/
private def checkNamedIff (g : Graph) (label : String) (tr : List Val) (i : Nat)
    (membership complete named : Bool) : IO Unit := do
  let some src := Fragment.bounded g "demo" | throw (IO.userError s!"{label} not bounded")
  let .ok t := accept g "demo" | throw (IO.userError s!"{label} not accepted")
  unless t.invNames == ["safe"] && src.invariant.path == ["S","safe"] do
    throw (IO.userError s!"{label} changed property")
  let m := t.model.M
  let actual := (sourceHit src tr i,isTraceCB m tr,clean m tr,replayNamedInvC m tr i)
  unless actual == (named,membership,complete,named) do
    throw (IO.userError s!"{label} unexpected {repr actual}")
  IO.println s!"iff {label} {repr actual}"

private def namedEquivalence : IO Unit := do
  let lexical := graph [] letChoice
  let ordered := graph [] (choice Origin.onlyTwo)
  let one := [Val.int 2,.int 0]
  let many := [Val.int 2,.int 1,.int 1,.int 0]
  checkNamedIff ordered "direct" one 0 true true true
  checkNamedIff lexical "ordered repeated" many 0 true true true
  checkNamedIff lexical "earlier violation" [.int 2,.int 1,.int 2,.int 0] 0 true true true
  checkNamedIff lexical "same labels different endpoint" [.int 1,.int 1,.int 2,.int 0] 0 true true false
  checkNamedIff lexical "safe final" [.int 1,.int 2,.int 0] 0 true true false
  checkNamedIff lexical "index" many 1 true true false
  checkNamedIff lexical "empty" [] 0 false true false
  checkNamedIff lexical "reset" [.int 0] 0 true true false
  checkNamedIff lexical "missing reset" [.int 2,.int 1] 0 false true false
  checkNamedIff lexical "wrong direction" many.reverse 0 false true false
  checkNamedIff lexical "unknown state" [.int 2,.int 3,.int 0] 0 false true false
  checkNamedIff ordered "unjustified stutter" [.int 2,.int 0,.int 0] 0 false true false
  checkNamedIff ordered "spurious later reset" [.int 2,.int 0,.int 2,.int 0] 0 false true false
  checkNamedIff ordered "real self-edge" [.int 2,.int 2,.int 0] 0 true true true
  checkNamedIff ordered "non-integer origin" [.int 2,.bool false,.int 0] 0 false true false
  checkNamedIff ordered "non-integer reset" [.int 2,.bool false] 0 false true false
  checkNamedIff ordered "non-integer head" [.bool true,.int 0] 0 false true false
  checkNamedIff (graph [] (choice Origin.twoFirst)) "partial candidate first" one 0 true false false
  checkNamedIff (graph [] (choice Origin.overflowFirst)) "partial error first" one 0 true false false
  checkNamedIff (graph [] (choice Origin.middle)) "partial repeated" many 0 true false false
  checkNamedIff (graph [] (choice Origin.middle)) "partial single" one 0 true false false
  checkNamedIff (request i64max) "first sum endpoint" [.int i64max,.int 0] 0 true true true
  checkNamedIff (request i64max) "first sum origin" [.int i64max,.int i64max,.int 0] 0 false false false
  checkNamedIff (request (i64max-1)) "second sum endpoint" [.int (i64max-1),.int 0] 0 true true true
  checkNamedIff (request (i64max-1)) "second sum origin" [.int (i64max-1),.int (i64max-1),.int 0] 0 false false false
  checkNamedIff (request (i64max-2)) "last valid repeat" [.int (i64max-2),.int (i64max-2),.int 0] 0 true true true

end

/-- Walk chronological source destinations, including duplicates. Check admission,
endpoint failure, typed trace membership, cleanliness and named replay separately. -/
private def forwardCase (label : String) (g : Graph) (ns : List Int) (i : Nat)
    (expected : Bool × Bool × Bool × Bool × Bool) : IO Unit := do
  let some src := Fragment.bounded g "demo" | throw (IO.userError s!"{label} invalid source")
  let .ok t := accept g "demo" | throw (IO.userError s!"{label} refused")
  unless t.invNames == ["safe"] && src.invariant.path == ["S","safe"] do
    throw (IO.userError s!"{label} incorrect property")
  let mut r := row "n" 0
  unless expansion (initial src) == some [r] && predicate src.layout src.constraint r == some true do
    throw (IO.userError s!"{label} incorrect reset")
  let mut admitted := true
  for n in ns do
    let dst := row "n" n
    let xs := expansion (successors src r)
    admitted := admitted && xs.any (fun rows => rows.contains dst) &&
      predicate src.layout src.constraint dst == some true
    r := dst
  let some holds := predicate src.layout src.invariant r | throw (IO.userError s!"{label} undefined invariant")
  let tr := ((0 :: ns).map TypedTLA.Val.int).reverse
  let m := t.model.M
  let observed := (admitted, !holds, Pipeline.isTraceCB m tr,
    Pipeline.Witness.clean m tr, Pipeline.Witness.replayNamedInvC m tr i)
  unless observed == expected do throw (IO.userError s!"{label} unexpected {repr observed}")
  IO.println s!"forward {label} {repr observed}"

open ScalarDemo (request) in
open SpockIR (i64max) in
private def namedForward : IO Unit := do
  let g := graph [] letChoice
  let only := graph [] (choice Origin.onlyTwo)
  forwardCase "reset" g [] 0 (true,false,true,true,false)
  forwardCase "single" only [2] 0 (true,true,true,true,true)
  forwardCase "repeat" only [2,2] 0 (true,true,true,true,true)
  forwardCase "branch" g [1,1,2] 0 (true,true,true,true,true)
  forwardCase "safe last" g [2,1,1] 0 (true,false,true,true,false)
  forwardCase "past violation" g [2,1,2] 0 (true,true,true,true,true)
  forwardCase "wrong index" g [1,1,2] 1 (true,true,true,true,false)
  forwardCase "missing edge" g [3,2] 0 (false,true,false,true,false)
  forwardCase "free stutter" only [0,2] 0 (false,true,false,true,false)
  forwardCase "mixed first" (graph [] (choice Origin.overflowFirst)) [2] 0 (false,true,true,false,false)
  forwardCase "mixed last" (graph [] (choice Origin.twoFirst)) [2] 0 (false,true,true,false,false)
  forwardCase "mixed middle" (graph [] (choice Origin.middle)) [2] 0 (false,true,true,false,false)
  forwardCase "overflow one" (request i64max) [i64max] 0 (true,true,true,true,true)
  forwardCase "overflow one extended" (request i64max) [i64max,i64max] 0 (false,true,false,false,false)
  forwardCase "overflow two" (request (i64max-1)) [i64max-1] 0 (true,true,true,true,true)
  forwardCase "overflow two extended" (request (i64max-1)) [i64max-1,i64max-1] 0 (false,true,false,false,false)
  forwardCase "last repeat" (request (i64max-2)) [i64max-2,i64max-2] 0 (true,true,true,true,true)

open ScalarDemo.Sites ScalarDemo.Sites.Comparison in
private def invariantMove : IO Unit := do
  let build := fun (c : Comparison) => original.atFile .standard 42 (c.put .standard) .standard ⟨112,233⟩
  let shift := atBytes 301 310
  let touch := atBytes 298 304
  let wide : Comparison := ⟨⟨300,303⟩,303,⟨299,305⟩,⟨305,307⟩,⟨298,311⟩⟩
  for (label,c) in [("shift",shift),("touch",touch),("wide",wide)] do
    let g := build c 2
    let some s := Fragment.bounded g "demo" | throw (IO.userError "missing source")
    unless invariantSpan s == c.root && s.invariant.path == ["S","safe"] do
      throw (IO.userError "stale selected invariant")
    let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "front refused")
    let cx := Fragment.Capture.predCx st "safe"
    let some (.def_ id) := st.stateTy | throw (IO.userError "no state type")
    let some (.def_ owner) := cx.tyAtRec 0 c.base | throw (IO.userError "no receiver")
    let some .int := cx.tyAtRec 0 c.projection | throw (IO.userError "no field")
    let some .int := cx.tyAtRec 0 c.two | throw (IO.userError "no literal")
    let some .bool := cx.tyAtRec 0 c.root | throw (IO.userError "no lt")
    unless id == owner do throw (IO.userError "wrong receiver")
    for stale in [(⟨300,304⟩ : Span),⟨300,306⟩,⟨309,310⟩,⟨300,310⟩] do
      unless (cx.tyAtRec 0 stale).isNone do throw (IO.userError "stale comparison key")
    let .ok t := trFull st | throw (IO.userError "trFull failed")
    unless t.invNames == ["safe"] do throw (IO.userError "wrong invariant")
    let rest := st.tyAt.erase (0,c.base.lo,c.base.hi)
    let .error _ := trFull {st with tyAt := rest.insert (0,300,304) (.def_ id)}
      | throw (IO.userError "stale receiver key accepted")
    let .error _ := trFull {st with tyAt := rest.insert (0,c.base.lo,c.base.hi) .int}
      | throw (IO.userError "wrong receiver accepted")
    scalarAt (build c)
    let sp := invariantSpan s
    IO.println s!"invariant {label} [{sp.lo},{sp.hi})"
  for (label,c) in [("early",atBytes 297 304),("overlap",atBytes 301 306),("close",atBytes 301 311),
      ("empty base",{shift with base := ⟨301,301⟩}),("field inside receiver",{shift with field := 304}),
      ("short projection",{shift with projection := ⟨301,306⟩}),("empty literal",{shift with two := ⟨310,310⟩}),
      ("short comparison",{shift with root := ⟨301,310⟩}),("late projection",{shift with projection := ⟨302,307⟩}),
      ("late comparison",{shift with root := ⟨302,311⟩})] do
    let g := build c 2
    unless (Fragment.read g "demo").isSome && !Fragment.wellFormed g &&
        (Fragment.bounded g "demo").isNone do
      throw (IO.userError s!"{label} expected structural rejection")

/-- Move the step without changing its meaning. The old local key
lies inside the new literal. It cannot replace the new return key. -/
private def scalarLayouts : IO Unit := do
  let a := ScalarDemo.Sites.moved
  let old := ScalarDemo.Sites.original
  for bad in [{a with second := ⟨150,186⟩}, {a with record := ⟨206,233⟩}] do
    let g := bad.input 2
    unless (Fragment.read g "demo").isSome && !Fragment.wellFormed g &&
        (Fragment.bounded g "demo").isNone do
      throw (IO.userError "expected scalar placement rejection")
  let .ok st := Pipeline.Surface.Front.run (a.input 2) "demo"
    | throw (IO.userError "relocated scalar front failed")
  let cx := Fragment.Capture.stepCx st
  localReads st [(a.useAt,"x")]
  let some (.def_ id) := cx.tyAtRec 0 a.base | throw (IO.userError "missing relocated self")
  let some (.def_ owner) := cx.tyAtRec 0 a.record | throw (IO.userError "missing relocated record")
  let some .int := cx.tyAtRec 0 a.literal | throw (IO.userError "missing relocated literal")
  unless id == owner && (cx.tyAtRec 0 a.inner).isNone && (cx.resAtRec 0 old.readSpan).isNone do
    throw (IO.userError "unexpected scalar span hits")
  let erased := st.resAt.erase (0,a.readSpan.lo,a.readSpan.hi)
  let stale := {st with resAt := erased.insert (0,old.readSpan.lo,old.readSpan.hi) (.local_ "x")}
  let .error _ := trFull stale | throw (IO.userError "stale return key accepted")
  let broken := {st with tyAt := st.tyAt.insert (0,a.base.lo,a.base.hi) .int}
  let .error _ := trFull broken | throw (IO.userError "wrong relocated receiver accepted")
  -- Each neighbor still passes the independent type walk. It must
  -- fail specifically at the structural walk for this graph.
  for (sites,b) in [(old,(⟨119,179⟩ : Span)),(old,⟨118,178⟩),(a,⟨110,233⟩),(a,⟨111,234⟩)] do
    let g := sites.atBlock b 2
    unless (Fragment.read g "demo").isSome && !Fragment.wellFormed g &&
        (Fragment.bounded g "demo").isNone do
      throw (IO.userError s!"expected block rejection at [{b.lo},{b.hi})")
  for (a,b) in [(a,(⟨112,233⟩ : Span)),(old,⟨118,179⟩),(a,⟨111,233⟩)] do
    scalarAt (a.atBlock b)

/-- The old [89,233) recording range cannot cover the wide method. -/
private def scalarMethods : IO Unit := do
  let a := ScalarDemo.Sites.beyond
  let wide := ScalarDemo.Sites.wide
  let b : Span := ⟨93,238⟩
  for bad in [{wide with extent := ⟨83,238⟩}, {wide with extent := ⟨84,239⟩},
      {wide with name := 83}, {wide with receiver := 87}, {wide with result := 91},
      {wide with result := 93}, {wide with extent := ⟨84,237⟩}] do
    let g := a.atMethod bad b 2
    unless (Fragment.read g "demo").isSome && !Fragment.wellFormed g &&
        (Fragment.bounded g "demo").isNone do
      throw (IO.userError "expected method placement rejection")
  let .ok st := Pipeline.Surface.Front.run (a.atMethod wide b 2) "demo"
    | throw (IO.userError "wide scalar front failed")
  localReads st [(235,"x")]
  let cx := Fragment.Capture.stepCx st
  let some .int := cx.tyAtRec 0 ⟨235,236⟩ | throw (IO.userError "missing wide return type")
  unless (cx.resAtRec 0 ScalarDemo.Sites.moved.readSpan).isNone do
    throw (IO.userError "stale resolution inside the former extent")
  let erased := st.resAt.erase (0,235,236)
  let stale := {st with resAt := erased.insert (0,225,226) (.local_ "x")}
  let .error _ := trFull stale | throw (IO.userError "stale wide return key accepted")
  scalarAt (a.atMethod wide b)
  scalarAt (ScalarDemo.Sites.original.atMethod ScalarDemo.Sites.tight ⟨118,179⟩)

/-- Separate the type walk from the placement walk. Then check the
actual final recordings in each of the three relocated siblings. -/
private def scalarSurroundings : IO Unit := do
  let p := ScalarDemo.Sites.spread
  let a := ScalarDemo.Sites.outside
  let m := ScalarDemo.Sites.across
  let b : Span := ⟨73,250⟩
  for bad in [{p with extent := ⟨35,315⟩}, {p with extent := ⟨36,316⟩},
      {p with init := ⟨43,65⟩}, {p with constraint.extent := ⟨249,276⟩},
      {p with constraint.extent := ⟨250,277⟩}, {p with zero := ⟨56,57⟩},
      {p with two := ⟨294,295⟩}, {p with invariant.block := ⟨288,302⟩}] do
    let g := a.atSites bad m b 2
    unless (Fragment.read g "demo").isSome && !Fragment.wellFormed g &&
        (Fragment.bounded g "demo").isNone do
      throw (IO.userError "expected surrounding declaration rejection")
  let .ok st := Pipeline.Surface.Front.run (a.atSites p m b 2) "demo"
    | throw (IO.userError "relocated methods front failed")
  localReads st [(247,"x")]
  let cx := Fragment.Capture.stepCx st
  let some (.def_ id) := cx.tyAtRec 0 p.record | throw (IO.userError "missing reset record")
  let some .int := cx.tyAtRec 0 p.zero | throw (IO.userError "missing reset literal")
  let some .bool := cx.tyAtRec 0 p.truth | throw (IO.userError "missing constraint literal")
  let some (.def_ owner) := cx.tyAtRec 0 p.base | throw (IO.userError "missing predicate receiver")
  let some .int := cx.tyAtRec 0 p.projection | throw (IO.userError "missing predicate field")
  let some .int := cx.tyAtRec 0 p.two | throw (IO.userError "missing predicate literal")
  let some .bool := cx.tyAtRec 0 p.comparison | throw (IO.userError "missing predicate comparison")
  unless id == owner do throw (IO.userError "inconsistent receiver and reset types")
  let old := BlockAt.Surround.standard
  for (site,stale) in [(p.record,old.record),(p.base,old.base)] do
    unless (cx.tyAtRec 0 stale).isNone do throw (IO.userError "unexpected old recording")
    let erased := st.tyAt.erase (0,site.lo,site.hi)
    let broken := {st with tyAt := erased.insert (0,stale.lo,stale.hi) (.def_ id)}
    let .error _ := trFull broken | throw (IO.userError s!"stale type accepted at {stale.lo}")
  scalarAt (a.atSites p m b)
  scalarAt (ScalarDemo.Sites.original.atSites ScalarDemo.Sites.packed ScalarDemo.Sites.tight ⟨118,179⟩)

/-- Read the relocated token back from the checked unit. All four
headers must carry it while their callable keys stay unchanged. -/
private def scalarOwners : IO Unit := do
  let a := ScalarDemo.Sites.outside
  let m := ScalarDemo.Sites.across
  let b : Span := ⟨73,250⟩
  let p := ScalarDemo.Sites.spread
  let single := {ScalarDemo.Sites.packed with extent := ⟨74,236⟩}
  let narrow := fun o => ScalarDemo.Sites.original.atOwner o single ScalarDemo.Sites.tight ⟨118,179⟩
  for g in [a.atOwner 35 p m b 2, a.atOwner 43 p m b 2, narrow 73 2, narrow 75 2,
      narrow 42 2, a.atOwner 36 {p with extent := ⟨37,315⟩} m b 2,
      a.atOwner 36 {p with extent := ⟨36,314⟩} m b 2] do
    unless (Fragment.read g "demo").isSome && !Fragment.wellFormed g &&
        (Fragment.bounded g "demo").isNone do
      throw (IO.userError "expected implementation placement rejection")
  -- Replacing S with E keeps the span and breaks the semantic owner.
  let decl := m.ownedDecl 36 p b (a.body 2) a.result
  let wrong := Fragment.Witness.withMethods {decl with ty := Fragment.Witness.ident "E" 36}
  unless Fragment.wellFormed wrong && (Fragment.read wrong "demo").isNone &&
      (Fragment.bounded wrong "demo").isNone && (accept wrong "demo").toOption.isNone do
    throw (IO.userError "wrong implementation owner accepted")
  for o in [36,37,38,39,40,41,42,74] do
    let input := if o == 74 then narrow o else a.atOwner o p m b
    let .ok st := Pipeline.Surface.Front.run (input 2) "demo"
      | throw (IO.userError s!"owner front failed at {o}")
    let some root := st.units[0]? | throw (IO.userError "missing root unit")
    let hs := root.file.items.flatMap Fragment.headers
    unless hs.map Fragment.headerKey == ["S::start","S::step","S::allowed","S::safe"] do
      throw (IO.userError "unexpected callable keys")
    for h in hs do
      let some owner := h.1 | throw (IO.userError "missing implementation owner")
      unless owner.text == "S" && owner.span.lo == o && owner.span.hi == o+1 &&
          (st.callables.get? (Fragment.headerKey h)).isSome do
        throw (IO.userError s!"wrong checked header at {o}")
    localReads st [(if o == 74 then 175 else 247,"x")]
    if o == 36 || o == 74 then scalarAt input

/-- Move both neighbors and the four references. Inspect the actual
checker writes and run the same replay at each new layout. -/
private def scalarFiles : IO Unit := do
  let d := ScalarDemo.Sites.extended
  let a := ScalarDemo.Sites.outside
  let p := {ScalarDemo.Sites.spread with extent := ⟨14,340⟩}
  let m := ScalarDemo.Sites.across
  let b : Span := ⟨73,250⟩
  let expanded := fun sites => a.atFile sites 14 p m b
  for bad in [{d with structSpan := ⟨6,15⟩}, {d with specSpan := ⟨339,390⟩},
      {d with enumSpan := ⟨0,7⟩}, {d with field := ⟨7,15⟩}, {d with modelSpan := ⟨389,510⟩},
      {d with next.ref.method := 362}, {d with constraintSeq := ⟨413,421⟩},
      {d with invariantSeq := ⟨436,441⟩}, {d with setting := ⟨441,452⟩}] do
    let g := expanded bad 2
    unless (Fragment.read g "demo").isSome && !Fragment.wellFormed g &&
        (Fragment.bounded g "demo").isNone do
      throw (IO.userError "expected outer placement rejection")
  -- Same span and width, wrong role. The spec must select an action.
  let entries := d.spec.entries.set 1
    (.set (Fragment.Witness.ident "next" d.next.key) (d.next.ref.term "safe") d.next.span)
  let spec := {d.spec with entries}
  let f := d.file (m.ownedDecl 14 p b (a.body 2) a.result)
  let wrong : Graph := ⟨"capture.spock",".",["demo"],[("demo",none)],
    [{f with ast := ⟨f.ast.items.set 3 (.spec spec)⟩}]⟩
  unless Fragment.wellFormed wrong && (Fragment.read wrong "demo").isNone &&
      (Fragment.bounded wrong "demo").isNone && (accept wrong "demo" matches .error _) do
    throw (IO.userError "wrong next role accepted")
  let other := ScalarDemo.Sites.compressed
  let reduced := ScalarDemo.Sites.original.atFile other 74
    {ScalarDemo.Sites.packed with extent := ⟨74,236⟩} ScalarDemo.Sites.tight ⟨118,179⟩
  for (sites,input) in [(d,expanded d),(other,reduced)] do
    let .ok st := Pipeline.Surface.Front.run (input 2) "demo"
      | throw (IO.userError "relocated file front failed")
    for (setting,key) in [(sites.init,"S::start"),(sites.next,"S::step"),
        (sites.constraints,"S::allowed"),(sites.invariants,"S::safe")] do
      let sp := setting.ref.span
      let some (.fn fn) := st.resAt.get? (0,sp.lo,sp.hi)
        | throw (IO.userError s!"missing request at {sp.lo}")
      unless fn == key do throw (IO.userError s!"wrong request at {sp.lo}")
    let old := BlockAt.Outer.standard
    for stale in [old.init,old.next,old.constraints,old.invariants] do
      let sp := stale.ref.span
      unless (st.resAt.get? (0,sp.lo,sp.hi)).isNone do
        throw (IO.userError s!"stale request at {sp.lo}")
    scalarAt input

/-- Relocate each signature and block with the expressions held fixed.
The second move also changes the owner, implementation and request spans. -/
private def scalarDeclarations : IO Unit := do
  let joined := ScalarDemo.Sites.joined
  let first := joined 109 250 288
  let second := ScalarDemo.Sites.compact
  let a := ScalarDemo.Sites.original
  let t := BlockAt.Surround.standard.extent
  let input := fun r : BlockAt.Declarations =>
    a.atFile .standard 42 (r.apply .standard t) r.step r.body
  for bad in [joined 110 250 288, joined 109 251 288, joined 109 250 289,
      joined 82 250 288, joined 109 178 288, joined 109 250 269,
      {first with result := 70}, {first with step.receiver := 112},
      {first with allow.result := 260}, {first with safe.result := 297},
      {first with block := ⟨72,82⟩}, {first with body := ⟨118,178⟩},
      {first with allow.block := ⟨265,269⟩}, {first with safe.block := ⟨300,310⟩}] do
    let g := input bad 2
    unless (Fragment.read g "demo").isSome && !Fragment.wellFormed g &&
        (Fragment.bounded g "demo").isNone do
      throw (IO.userError "expected internal placement rejection")
  let d := ScalarDemo.Sites.extended
  let moved := ScalarDemo.Sites.moved.atFile d 14
    (second.apply .standard ⟨14,311⟩) second.step second.body
  for (build,sites,x,starts) in [(input first,BlockAt.Outer.standard,175,[66,109,250,288]),
      (moved,d,225,[15,83,233,270])] do
    let g := build 2
    let some src := Fragment.bounded g "demo" | throw (IO.userError "invalid moved methods")
    let names := [src.init,src.next,src.constraint,src.invariant].map (·.decl.name.span.lo)
    unless names == starts do throw (IO.userError "stale source declarations")
    let .ok st := Pipeline.Surface.Front.run g "demo" | throw (IO.userError "method front failed")
    let some unit := st.units[0]? | throw (IO.userError "missing unit after method move")
    let hs := unit.file.items.flatMap Fragment.headers
    unless hs.map (·.2.name.span.lo) == starts do throw (IO.userError "stale front declarations")
    for (site,key) in [(sites.init,"S::start"),(sites.next,"S::step"),
        (sites.constraints,"S::allowed"),(sites.invariants,"S::safe")] do
      let sp := site.ref.span
      let some (.fn fn) := st.resAt.get? (0,sp.lo,sp.hi)
        | throw (IO.userError "missing request after method move")
      unless fn == key do throw (IO.userError "wrong request after method move")
    localReads st [(x,"x")]
    let cx := Fragment.Capture.stepCx st
    let some .int := cx.tyAtRec 0 ⟨x,x+1⟩ | throw (IO.userError "lost step result")
    let some (.def_ id) := cx.tyAtRec 0 ⟨72,82⟩ | throw (IO.userError "lost reset record")
    let some .bool := cx.tyAtRec 0 ⟨265,269⟩ | throw (IO.userError "lost constraint")
    let some (.def_ owner) := cx.tyAtRec 0 ⟨300,304⟩ | throw (IO.userError "lost receiver")
    unless id == owner do throw (IO.userError "wrong invariant receiver")
    let some .bool := cx.tyAtRec 0 ⟨300,310⟩ | throw (IO.userError "lost invariant")
    scalarAt build

/-- The aggregate hides the position of overflow. Check the source,
accepted and lowered choices arm by arm, then check replay eligibility. -/
private def replayOrigins : IO Unit := do
  let hit : List Int × Bool := ([2],false)
  let fail : List Int × Bool := ([],true)
  -- The mathematical sum minus one fits. The intermediate sum fails.
  let sum := Surface.Expr.mk (.binary .add (.mk (.int 9223372036854775807) ⟨141,160⟩)
    (.mk (.int 1) ⟨163,164⟩)) ⟨141,164⟩
  let nested := Fragment.Witness.ret 134 175 (.mk (.binary .sub sum
    (.mk (.int 1) ⟨167,168⟩)) ⟨141,168⟩)
  let disabled : List Int × Bool := ([],false)
  let one : List Int × Bool := ([1],false)
  let twice := fun (b : Bool) (c : SExpr) => Surface.Expr.mk (.block (.mk
    [.require (.mk (.bool b) ⟨124,129⟩) ⟨117,130⟩,.require c ⟨133,169⟩]
    (result 171 2) ⟨116,183⟩)) ⟨116,183⟩
  -- A disabled prefix cannot admit an unsupported equality in the suffix.
  let eq := Surface.Expr.mk (.binary .eq (.mk (.int 1) ⟨141,142⟩)
    (.mk (.int 1) ⟨167,168⟩)) ⟨141,168⟩
  let unsupported := twice false eq
  unless (Fragment.bounded (graph [] (choice [unsupported,result 185 2])) "demo").isSome &&
      (Order.scan 15 [] unsupported).isNone do
    throw (IO.userError "disabled guard masked unsupported equality")
  let leaked := [Order.localArm 3,readX 185]
  unless (Fragment.bounded (graph [] (choice leaked)) "demo").isNone &&
      (leaked.mapM (Order.walk 15 2 [] [])).isNone do
    throw (IO.userError "local escaped to the next arm")
  let closed := [("candidate first",Origin.twoFirst,[hit,fail],[2],true),
      ("overflow first",Origin.overflowFirst,[fail,hit],[2],true),("clean",Origin.onlyTwo,[hit],[2],false),
      ("intermediate",[nested,result 185 2],[fail,hit],[2],true),
      ("middle",Origin.middle,[hit,fail,one,hit],[2,1,2],true),
      ("guard boundary",Order.guardedArms 0 1,[hit,disabled,one,hit],[2,1,2],false),
      ("guard true",Order.guardedArms 0 2,[hit,hit,one,hit],[2,2,1,2],false),
      ("guard overflow",Order.guardedArms SpockIR.i64max 1,[hit,fail,one,hit],[2,1,2],true),
      ("stop before overflow",[twice false overflow,result 185 2],[disabled,hit],[2],false),
      ("reach overflow",[twice true overflow,result 185 2],[fail,hit],[2],true)]
  let locals := [("local disabled",Order.localArms 0,[hit,disabled,one,hit],[2,1,2],false),
      ("local shadow",Order.localArms 3,[hit,([4],false),one,hit],[2,4,1,2],false),
      ("local overflow",Order.localArms SpockIR.i64max,[hit,fail,one,hit],[2,1,2],true)]
  for (slots,label,es,parts,ns,err) in closed.map (1,·) ++ locals.map (3,·) do
    let g := graph [] (choice es)
    let m ← check label g 0 ns err (report := false)
    let some labels := es.mapM (Order.walk 15 (slots-1) [] [])
      | throw (IO.userError s!"{label}: refused arm")
    if slots == 3 then
      unless (es.mapM (Order.scan 15 [])).isNone && (es.mapM (Order.walk 15 1 [] [])).isNone do
        throw (IO.userError s!"{label}: missing lexical frame boundary")
      let .ok st := Pipeline.Surface.Front.run g "demo"
        | throw (IO.userError s!"{label}: missing recordings")
      localReads st [(156,"x"),(161,"x"),(175,"x")]
    else
      unless es.mapM (Order.scan 15 []) == some labels do
        throw (IO.userError s!"{label}: changed closed labels")
    unless decide (labels.map Order.typedPart = parts.map fun (vs,b) => (vs.map TypedTLA.Val.int,b)) do
      throw (IO.userError s!"{label}: wrong arithmetic labels")
    if labels.all Option.isSome && es.all (fun e => match e.k with | .struct .. => true | _ => false) then
      unless es.mapM Order.label == some (Order.live labels) do
        throw (IO.userError s!"{label}: changed direct return labels")
    checkLowered label slots m parts err
    let some src := Fragment.bounded g "demo" | throw (IO.userError s!"{label}: missing source")
    let .any arms := m.next | throw (IO.userError s!"{label}: missing choice")
    let env := entry src.next.decl (row "n" 0)
    unless decide (es.map (action src.layout true 15 env) =
        parts.map fun (ns,b) => (ns.map (row "n"),b)) &&
        decide (arms.map (m.evA (targetEnv 0)) =
          parts.map fun (ns,b) => (ns.map TypedTLA.Val.int,b)) do
      throw (IO.userError s!"{label}: wrong branch order or error")
    let edge := [TypedTLA.Val.int 2,.int 0]
    unless predicate src.layout src.constraint (row "n" 2) == some true &&
        predicate src.layout src.invariant (row "n" 2) == some false &&
        decide (m.invs.map (m.ev (targetEnv 2)) = [.ok (.bool false)]) &&
        decide (Pipeline.succsC m (.int 0) = ns.map TypedTLA.Val.int) && Pipeline.isTraceCB m edge &&
        Pipeline.replayC m [.int 0] == err && Pipeline.replayC m edge do
      throw (IO.userError s!"{label}: wrong constraint, invariant or failure replay")
    unless Pipeline.Witness.clean m [.int 0] && Pipeline.Witness.clean m edge == !err &&
        Pipeline.Witness.replayNamedInvC m edge 0 == !err &&
        !Pipeline.Witness.replayNamedInvC m edge 1 &&
        !Pipeline.Witness.replayNamedInvC m [.int 0] 0 do
      throw (IO.userError s!"{label}: wrong named witness eligibility")

    -- Each choice still returns 2 on repetition, even with a failing sibling.
    checkReplay s!"{label} repeated" m [.int 2,.int 2,.int 2,.int 0] (true,!err,!err)

/-- At reset the invariant is true. A true terminal or turning off
deadlock checking can excuse an empty expansion, never an error.
The setting and constraint changes below are typed-model controls only. -/
private def deadlockControls : IO Unit := do
  let r := TypedTLA.Val.int 0
  for (label,g,ns,err) in [("strict",guarded strict,[],false),
      ("overflow",guarded overflow,[],true),("mixed",graph [] mixed,[1],true),
      ("error first",graph [] (choice [branch overflow,result 185 1]),[1],true),
      ("constructor",graph [] (matching "A"),[],false),
      ("wildcard",graph [] (matching "B"),[1],false)] do
    let m ← check label g 0 ns err (report := false)
    let some src := Fragment.bounded g "demo" | throw (IO.userError s!"{label}: missing source")
    let expanded := expansion (successors src (row "n" 0))
    let dead := expanded == some []
    let failed := Pipeline.replayC m [r]
    let exempt := {m with terminal := some (.boolLit true)}
    let denied := {m with terminal := some (.boolLit false)}
    let off := {m with deadlock := false}
    unless m.terminal.isNone && Pipeline.isTraceCB m [r] &&
        dead == (ns.isEmpty && !err) && expanded.isNone == err &&
        failed == (err || dead) && Pipeline.localCB m r == !failed &&
        !Pipeline.Witness.replayNamedInvC m [r] 0 &&
        Pipeline.localCB exempt r == !err && Pipeline.localCB off r == !err &&
        Pipeline.localCB denied r == !failed do
      throw (IO.userError s!"{label}: incorrect deadlock, error or terminal handling")
    IO.println s!"{label} deadlock={dead}, error={expanded.isNone}, replay={failed}"
    if !err && !ns.isEmpty then
      -- The wildcard yields 1, which satisfies the invariant even when excluded.
      let excluded := {m with stepConstraints := [.boolLit false]}
      unless !(Pipeline.succsC m r).isEmpty && (Pipeline.succsC excluded r).isEmpty &&
          Pipeline.localCB excluded r do
        throw (IO.userError "filtering all successors manufactured a deadlock")

#eval show IO Unit from do
  deadlockControls
  finiteDeadlock
  reachableFailure
  scalarSafety
  directSafety
  receiverSafety
  orderedReceiver
  flatReceiver
  nestedReceiver
  guardedShift
  gatedForest
  twinShifts
  recursiveGuards
  budgetConsumers
  arithmeticGuards
  subtractionGuards
  nestedCalculations
  lexicalGuards
  pureGuards
  pureSafety
  movedOperand
  movedAction
  variedReturns
  movedChoice
  movedBody
  movedDecl
  movedSurround
  thresholdChecks
  crossingChecks
  offsetChecks
  strideChecks
  liftChecks
  exportChecks
  graphChecks
  unaryChecks
  descentChecks
  parameterChecks
  reflectChecks
  unaryTraces
  unaryNamed
  unaryEnds
  unaryFaults
  unaryPrefixes
  unaryFirst
  unaryWitness
  unaryConverse
  unaryCover
  unaryDual
  namedEquivalence
  namedForward
  invariantMove
  namedReflection
  replayOrigins
  receiverOrders
  receiverTraversal
  scalarReplay
  scalarExport
  scalarRange
  scalarLayouts
  scalarMethods
  scalarSurroundings
  scalarOwners
  scalarFiles
  scalarDeclarations
  prefixBounds
  blockRoom
  siblingOrder
  choiceBoundaries
  forkMutations
  copyMutations
  bareMutations
  enumMutations
  namedMutations
  returnMutations
  outerMutations
  tailMutations
  enclosedGuards
  siteMutations
  leafMutations
  directMutations
  nestedGuardMutations
  interleavedMutations
  prefixMutations
  suffixMutations
  guardedReadMutations
  placementMutations
  choiceListMutations
  levelMutations
  lexicalMutations
  seriesMutations
  nestedMutations
  localMutations
  rebindMutations
  letMutations
  chainMutations
  mutation
  let _ ← check "false" (guarded (.mk (.bool false) ⟨141,146⟩)) 0 [] false
  let _ ← check "true" (guarded (.mk (.bool true) ⟨141,145⟩)) 0 [1] false
  let _ ← check "overflow" (guarded overflow) 0 [] true
  let _ ← check "mixed" (graph [] mixed) 0 [1] true
  let _ ← check "disabled" (graph [] (choice [result 119 1, disabled])) 0 [1] false
  let _ ← check "ordered" (graph [] (choice [result 119 1, branch overflow,
    result 185 2, result 200 1, result 215 3])) 2 [1,2,1,3] true
  let _ ← check "constructor" (graph [] (matching "A")) 0 [] false
  let _ ← check "wildcard" (graph [] (matching "B")) 0 [1] false
  let short := Expr.mk (.binary .and (.mk (.bool false) ⟨125,130⟩) overflow) ⟨125,168⟩
  let _ ← check "short circuit" (guarded short) 0 [] false
  let sub := Expr.mk (.binary .sub (Fragment.Witness.field 129) (.mk (.int 1) ⟨138,139⟩)) ⟨129,139⟩
  let lt := Expr.mk (.binary .lt sub (.mk (.int 0) ⟨143,144⟩)) ⟨129,144⟩
  let _ ← check "underflow" (guarded lt) (-9223372036854775808) [] true
  let _ ← check "minimum" (guarded lt) (-9223372036854775807) [1] false
  let _ ← check "after error" (graph [] (choice [branch overflow, result 185 1])) 0 [1] true
  let unused := Stmt.let_ (.mk (.path (Fragment.Witness.path "x" 122)) ⟨122,123⟩) none
    overflow ⟨118,169⟩
  let _ ← check "strict unused let" (graph [unused] (result 185 1)) 0 [] true
  let bind := fun lo e => Stmt.let_ (.mk (.path (Fragment.Witness.path "x" (lo+4)))
    ⟨lo+4,lo+5⟩) none e ⟨lo,lo+18⟩
  let shadow := graph [bind 118 (Fragment.Witness.field 126),
    bind 140 (.mk (.int 2) ⟨148,149⟩)] (Fragment.Witness.ret 168 178 (Fragment.Witness.ref "x" 175))
  let _ ← check "nearest binder" shadow 7 [2] false
  let _ ← check "lexical" (Fragment.Witness.graph "__s") 7 [7] false
