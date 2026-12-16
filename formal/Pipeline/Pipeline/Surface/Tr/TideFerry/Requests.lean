import Pipeline.Surface.Tr.TideFerry.Actions

/-! The terminal setting resolves directly. The property and its nested
reference use qualified names. Both reach exactly the same state test. -/

namespace Pipeline.Surface.Tr.TideFerry
open _root_.Surface TypedTLA
open RangeState (ident path block)

def eventual : TT S EmptyEnv :=
  ⟨.eventually (.state doneT.e),.eventually (.state doneT.ok)⟩

variable {st : Check.St}

theorem terminalLookup (h : Reads st) :
    refFn st stopRef = .ok (acrossFn,0,"State::across") := by
  simp only [refFn,stopRef,ref,refPath,Bind.bind,Except.bind,pure,Except.pure,pathKey,h.terminal,h.pred]

theorem innerLookup (h : Reads st) :
    refFn st inProp = .ok (acrossFn,0,"State::across") := by
  simp only [refFn,inProp,ref,refPath,Bind.bind,Except.bind,pure,Except.pure,pathKey,h.innerName]
  erw [h.pred]; rfl

theorem propertyLookup (h : Reads st) :
    refFn st propRef = .ok (propFn,0,"State::eventually_across") := by
  simp only [refFn,propRef,ref,refPath,Bind.bind,Except.bind,pure,Except.pure,pathKey,h.propName]
  erw [h.prop]; rfl

private theorem predicateBlock {f : SFn} {key : String} {e : SExpr}
    {inner : Cx} {sp recv : Span} (shape : f.body = .mk [] e sp)
    (self : f.selfParam = some ⟨.move,recv⟩) (args : f.params = [])
    (bindState : Cx.checkedState
      { st, unit := 0, key, fn := f.name.text, stack := [f.name.text] } f = .ok inner) :
    statePredFn st S EmptyEnv (f,0,key) = trBlockAt 1000 .empty Env inner .bool [] e := by
  unfold statePredFn
  generalize (1000 : Nat) = fuel
  simp only [shape,self,args,bindState,Bind.bind,Except.bind]
  rfl

theorem predicate (h : Reads st) {e : SExpr}
    (look : refFn st e = .ok (acrossFn,0,"State::across")) :
    statePredIn st S EmptyEnv e = .ok doneT := by
  let cx : Cx := { st, unit := 0, fn := "across", key := "State::across", stack := ["across"] }
  let inner := { cx with self := some "self" }
  have recv : cx.checkedState acrossFn = .ok inner := by
    simp only [Cx.checkedState,cx,h.effects]; rfl
  have hit : trBlockAt 1000 .empty Env inner .bool [] arrived = .ok doneT :=
    block (compare (k := 993) (cx := inner) false ⟨715,720⟩ ⟨710,730⟩ "Across"
      h.toLayout rfl rfl h.stop acrossT rfl)
  rw [statePredIn,look]
  change statePredFn st S EmptyEnv (acrossFn,0,"State::across") = _
  have shape : acrossFn.body = .mk [] arrived ⟨708,732⟩ := rfl
  have self : acrossFn.selfParam = some ⟨.move,⟨694,698⟩⟩ := rfl
  exact (predicateBlock (key := "State::across") (st := st) shape self rfl recv).trans hit

theorem request (h : Reads st) : trProp st S propRef = .ok ("eventually_across",eventual) := by
  let cx : Cx :=
    { st, unit := 0, fn := "eventually_across", key := "State::eventually_across",
      stack := ["eventually_across"] }
  have inner : trTemp st S 399 EmptyEnv cx inProp = .ok ⟨.state doneT.e,.state doneT.ok⟩ := by
    have look := innerLookup h
    have hit := predicate h look
    unfold inProp ref at look hit ⊢
    rw [trTemp.eq_def]
    simp only [look,Bind.bind,Except.bind,show acrossFn.params = [] from rfl,hit]
    rfl
  have body : trTemp st S 400 EmptyEnv cx formula = .ok eventual := by
    unfold formula unary path
    rw [trTemp.eq_def]
    simp only [ident,inner,Bind.bind,Except.bind]
    rfl
  rw [trProp,propertyLookup h]
  simp only [propFn,Bind.bind,Except.bind,Option.isSome_none,List.isEmpty_nil,Bool.not_true,
    Bool.or_self,Bool.false_eq_true,↓reduceIte]
  erw [body]; rfl

end Pipeline.Surface.Tr.TideFerry
