import Surface.Json
import Surface.Check.Model

open Surface Surface.Check

private def emit {α : Type} [Repr α] (label : String) (v : α) : IO Unit :=
  IO.println (Lean.Json.arr #[.str label, .str (reprStr v)]).compress

private def table {α : Type} [Repr α] (label : String) (xs : List α) : IO Unit :=
  emit label ((xs.map reprStr).mergeSort)

private def observe (g : Graph) (m : String) (record : Bool) : IO Unit := do
  emit "model" (g.entry, m, record)
  match checkModel g m record with
  | .error d => emit "error" (d.file, d.span.lo, d.span.hi, d.msg)
  | .ok st =>
    emit "ok" (st.stateTy, st.expect, st.effects)
    emit "typed" st.typed
    table "tyAt" st.tyAt.toList
    table "resAt" st.resAt.toList
    table "patTy" st.patTy.toList
    table "wantAt" st.wantAt.toList
    table "monoTy" st.monoTy.toList
    table "monoRes" st.monoRes.toList
    table "monoPat" st.monoPat.toList
    table "monoWant" st.monoWant.toList
    table "monoClash" st.monoClash.toList
    table "monoOrigin" st.monoOrigin.toList
    table "aliasTys" st.aliasTys.toList
    table "constTys" st.constTys.toList
    table "ctors" st.ctors.toList
    table "atoms" st.atoms.toList
    emit "types" (st.types.map (·.name), st.typeUnits, st.monoTypes, st.derived)
    emit "refinements" (st.refined.map fun r => (r.unit, r.state, r.init, r.next, r.map))
    emit "order" (st.constOrder, st.callableOrder)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected one exporter JSONL path")
  let mut count := 0
  for line in ← IO.FS.lines path do
    let j ← IO.ofExcept (Lean.Json.parse line)
    if (j.getObjVal? "error").isOk then
      emit "parser-error" j.compress
    else
      let g ← IO.ofExcept (decodeGraph j)
      emit "entry" (g.entry, g.models, g.lowered)
      for m in g.models do
        observe g m false
        observe g m true
        count := count + 1
  if count == 0 then throw (IO.userError "empty inventory")
  emit "models" count
