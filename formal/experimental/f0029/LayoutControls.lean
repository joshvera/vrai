import SpecializationControls

namespace F0029.Raw.Provider.Controls
open Surface Pipeline.Surface.Tr

-- Change the argument type with the result. The two instances now
-- require different core layouts at the same flattened suffix.
def varying := chain (refAt "x" 3) (refAt "y" 6) (refAt "z" 7)
def polymorphic : ImplItem :=
  { generic with items := [{ choose with
      ret := ty "T", body := .mk [] varying default,
      params := [formal "p" "Bool", formal "q" "Bool", formal "x" "T",
        formal "y" "T", formal "z" "T"] }] }

def boolKey := "lib::Box<Bool>::choose"
def varyingTr (s : Check.St) (k : String) (t : TypedTLA.Ty) :=
  let Γ : TypedTLA.TyEnv := fun x =>
    if ["x","y","z"].contains x then some t else if ["p","q"].contains x then some .bool else none
  trBlockAt 1000 .empty Γ { caller s with
    key := k, unit := 1,
    locals := ["p","q","x","y","z"].map fun x => (x,x) } t [] varying

def boolArgs : List Value := [.bool false, .bool false, .bool false, .bool false, .bool true]
def intArgs : List Value := [.bool false, .bool false, .int 1, .int 2, .int (-1)]

def varyingEval (s : Check.St) (k : String) (t : TypedTLA.Ty) (vs : List Value) :
    Except String TypedTLA.EvalRes := do
  let code ← varyingTr s k t
  let some f := polymorphic.items.head? | throw "no member"
  let some ρ := arguments f.params vs | throw "arity"
  return TypedTLA.evalM cfg TypedTLA.FnEnv.empty (liftScope encode ρ) code.e

def boolRun (s : Check.St) := varyingEval s boolKey .bool boolArgs
def intRun (s : Check.St) := varyingEval s intKey .int intArgs

def success (s : Check.St) : Bool :=
  (boolRun s).toOption == some (.ok (.bool true)) &&
  (intRun s).toOption == some (.ok (.int (-1)))

def sharedSuffix (s : Check.St) (last : Check.Ty) : Bool :=
  s.pending.isEmpty && s.monoClash.isEmpty && s.resClash.isEmpty &&
  s.monoTy.get? (boolKey,1,1,2) == some .bool && s.monoTy.get? (intKey,1,1,2) == some .int &&
  s.monoTy.get? (boolKey,1,4,5) == none && s.monoTy.get? (intKey,1,4,5) == none &&
  s.tyAt.get? (1,4,5) == some last && s.monoWant.isEmpty && s.wantAt.isEmpty

def wrongBlock (r : Except String TypedTLA.EvalRes) :=
  match r with
  | .error msg => msg == "translator: a block has the wrong type"
  | .ok _ => false

-- Both declarations must also pass plain checking with no recording.
#guard [("Bool","Int"), ("Int","Bool")].all fun (a,b) =>
  match (checkBoth a b).run (forImpl polymorphic false) with
  | .ok ([], s) => s.pending.isEmpty && s.callables.contains boolKey && s.callables.contains intKey
  | _ => false

-- Reversing the queue reverses the loser. Change just the missing
-- instance-specific suffix stamp in a copy of the state to isolate it.
#guard match (checkBoth "Bool" "Int").run (forImpl polymorphic) with
  | .ok ([], s) =>
    sharedSuffix s .int && wrongBlock (boolRun s) &&
    (intRun s).toOption == some (.ok (.int (-1))) &&
    success { s with monoTy := s.monoTy.insert (boolKey,1,4,5) .bool }
  | _ => false

#guard match (checkBoth "Int" "Bool").run (forImpl polymorphic) with
  | .ok ([], s) =>
    sharedSuffix s .bool && wrongBlock (intRun s) &&
    (boolRun s).toOption == some (.ok (.bool true)) &&
    success { s with monoTy := s.monoTy.insert (intKey,1,4,5) .int }
  | _ => false

-- Without either edit the original Int result is -1. Changing just
-- the root layout breaks typing. A spurious fallback conversion faults.
#guard match (checkBoth "Bool" "Int").run (forImpl polymorphic) with
  | .ok ([], s) =>
    let root := { s with monoTy := s.monoTy.insert (intKey,1,1,2) .bool }
    let fallback := { s with monoWant := s.monoWant.insert (intKey,1,7,8) .nat }
    wrongBlock (intRun root) && (intRun fallback).toOption == some .err
  | _ => false

-- The replacement provider needs neither historical table nor mutation.
#guard execute (instances polymorphic) (request "Bool") boolArgs ==
    some (.scalar .bool, .ok (.bool true))
#guard execute (instances polymorphic) (request "Int") intArgs ==
    some (.scalar .int, .ok (.int (-1)))
#guard match declaration (instances polymorphic) (request "Bool"),
    declaration (instances polymorphic) (request "Int") with
  | some ⟨_, b⟩, some ⟨_, i⟩ =>
    b.conversions.isEmpty && i.conversions.isEmpty &&
    Account.stamps b == [(atPos 1, .scalar .bool, .scalar .bool), (atPos 4, .scalar .bool, .scalar .bool)] &&
    Account.stamps i == [(atPos 1, .scalar .int, .scalar .int), (atPos 4, .scalar .int, .scalar .int)]
  | _, _ => false

end F0029.Raw.Provider.Controls
