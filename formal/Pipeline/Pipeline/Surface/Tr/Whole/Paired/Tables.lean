import Pipeline.Surface.Tr.Refine
import Pipeline.Surface.Tr.FragmentWitness

/-! The source and recording side of the two-unit examples. The checker
uses hash maps. Specify their observations extensionally, including
negative lookups (e.g. a builtin update has no resolved method). -/

namespace Pipeline.Surface.Tr.Fragment.Whole.Paired
open _root_.Surface TypedTLA
open Witness (ident path ty)

abbrev Site := Nat × Nat × Nat
abbrev indexTy := Check.Ty.range "1" "2"
abbrev bitTy := Check.Ty.range "0" "1"

def varAtSite (name : String) (x : Nat) : SExpr :=
  .mk (.path (path name x)) ⟨x,x+name.length⟩

def selfAt (x : Nat) : SExpr := .mk .selfValue ⟨x,x+4⟩

structure Rows where
  types : Array Check.TypeDef
  bounds : List (String × SExpr × Nat × Bool)
  functions : List (String × SFn × Nat)
  signatures : List (String × Check.Callable)
  terms : List (Site × Check.Ty)
  patterns : List (Site × Check.Ty)
  names : List (Site × Check.Res)

structure Lookup (p : Rows) (st : Check.St) : Prop where
  state : st.stateTy = some (.def_ 1)
  units : st.typeUnits = #[0,0,1,1]
  tags : st.types = p.types
  clear : st.opaqueTys = []
  fx : st.effects = []
  ops : st.fxOps = []
  bounds : ∀ k, st.boundExprs.get? k = p.bounds.lookup k
  bodies : ∀ k, st.fnDefs.get? k = p.functions.lookup k
  calls : ∀ k, st.callables.get? k = p.signatures.lookup k
  sites : ∀ k, st.resAt.get? k = p.names.lookup k
  want : ∀ (cx : Cx) u sp, cx.st = st → cx.wantAtRec u sp = none
  ty : ∀ (cx : Cx) u sp, cx.st = st → cx.tyAtRec u sp = p.terms.lookup (u,sp.lo,sp.hi)
  pat : ∀ (cx : Cx) u sp, cx.st = st → cx.patTyRec u sp = p.patterns.lookup (u,sp.lo,sp.hi)
  res : ∀ (cx : Cx) u sp, cx.st = st → cx.resAtRec u sp = p.names.lookup (u,sp.lo,sp.hi)

abbrev X := TypedTLA.Expr
abbrev A := TypedTLA.Action

def domain : X := .rangeSet (.intLit 1) (.intLit 2)
def self : X := .var "self"
def pcs : X := .fst self
def checkKeys (field : X) : X :=
  let k := Pipeline.Surface.Tr.generated "type" "398"
  .forallIn k (.mapDom field) (.mem (.var k) domain)

def tag : Nat → Nat → X
  | 0, _ => .boolLit false
  | _+1, 0 => .inl (.boolLit false)
  | n+1, i+1 => .inr (tag n i)

def mapping (st : Check.St) (S T : Ty) (key : String) (f : SFn) :=
  let cx : Cx := { st, unit := 0, key, fn := f.name.text, self := some "self", stack := [f.name.text] }
  let .mk stmts tail _ := f.body
  trBlockAt 1000 .empty (Pipeline.Model.selfTy S) cx T stmts tail

theorem read_ok {α β : Type} {f : α → β} {e : E α} {y : β}
    (h : e.map f = .ok y) : ∃ x, e = .ok x ∧ f x = y := by
  cases e with
  | error => contradiction
  | ok v => exact ⟨v,rfl,Except.ok.inj h⟩

end Pipeline.Surface.Tr.Fragment.Whole.Paired
