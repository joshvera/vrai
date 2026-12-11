import TypedTLA

/-!
# Typed TLA terms, printed compactly

For the lowering check's mismatch reports.
-/

namespace Pipeline.Lowering

open TypedTLA

mutual
partial def showE : Expr → String
  | .var x => x
  | .boolLit b => toString b
  | .intLit n => toString n
  | .bvLit .. => "bv"
  | .atomLit a => s!"@{a}"
  | .not e => s!"!{showE e}"
  | .and a b => s!"({showE a} && {showE b})"
  | .or a b => s!"({showE a} || {showE b})"
  | .imp a b => s!"({showE a} => {showE b})"
  | .ite c t e => s!"(if {showE c} then {showE t} else {showE e})"
  | .eq a b => s!"({showE a} == {showE b})"
  | .add a b => s!"({showE a} + {showE b})"
  | .sub a b => s!"({showE a} - {showE b})"
  | .mul a b => s!"({showE a} * {showE b})"
  | .div a b => s!"({showE a} / {showE b})"
  | .mod a b => s!"({showE a} % {showE b})"
  | .lt a b => s!"({showE a} < {showE b})"
  | .le a b => s!"({showE a} <= {showE b})"
  | .bvArith .. | .bvDivRem .. | .bvBitwise .. | .bvNot .. | .bvCmp .. | .bvCast .. | .bvToInt .. =>
    "bvop"
  | .letIn x a b => s!"(let {x} = {showE a} in {showE b})"
  | .pair a b => s!"<{showE a}, {showE b}>"
  | .fst e => s!"{showE e}.1"
  | .snd e => s!"{showE e}.2"
  | .inl e => s!"inl({showE e})"
  | .inr e => s!"inr({showE e})"
  | .matchSum s x l y r => s!"(match {showE s} | inl {x} => {showE l} | inr {y} => {showE r})"
  | .setEmpty => "{}"
  | .setInsert e es => s!"ins({showE e}, {showE es})"
  | .rangeSet a b => s!"{showE a}..={showE b}"
  | .mem a b => s!"({showE a} in {showE b})"
  | .setUnion a b => s!"({showE a} ∪ {showE b})"
  | .setInter a b => s!"({showE a} ∩ {showE b})"
  | .setDiff a b => s!"({showE a} \\ {showE b})"
  | .mapEmpty => "[]"
  | .mapIdx m k => s!"{showE m}[{showE k}]"
  | .mapUpdate m k v => s!"{showE m}[{showE k} := {showE v}]"
  | .mapDom m => s!"dom({showE m})"
  | .seqEmpty => "<<>>"
  | .seqSingle e => s!"<<{showE e}>>"
  | .head e => s!"head({showE e})"
  | .tail e => s!"tail({showE e})"
  | .seqAppend a b => s!"({showE a} ++ {showE b})"
  | .seqLen e => s!"len({showE e})"
  | .setCard e => s!"card({showE e})"
  | .bigUnion e => s!"UNION({showE e})"
  | .powerset e => s!"SUBSET({showE e})"
  | .setMaps a b => s!"[{showE a} -> {showE b}]"
  | .seqIdx s i => s!"{showE s}⟨{showE i}⟩"
  | .seqSlice s a b => s!"{showE s}⟨{showE a}..{showE b}⟩"
  | .forallIn x d b => s!"(∀ {x} ∈ {showE d}: {showE b})"
  | .existsIn x d b => s!"(∃ {x} ∈ {showE d}: {showE b})"
  | .comp x d p b => s!"\{{showE b} | {x} ∈ {showE d}, {showE p}}"
  | .mapOf x d b => s!"[{x} ∈ {showE d} ↦ {showE b}]"
  | .choose x d p => s!"(CHOOSE {x} ∈ {showE d}: {showE p})"
  | .call f a => s!"{f}({showE a})"
  | .letRec f x b e => s!"(letrec {f}({x}) = {showE b} in {showE e})"
end

partial def showA : Action → String
  | .ret e => s!"ret {showE e}"
  | .letAct x e a => s!"let {x} = {showE e}; {showA a}"
  | .req c a => s!"req {showE c}; {showA a}"
  | .any bs => "any[" ++ ", ".intercalate (bs.map showA) ++ "]"
  | .oneOf x d a => s!"oneOf {x} ∈ {showE d}; {showA a}"

end Pipeline.Lowering
