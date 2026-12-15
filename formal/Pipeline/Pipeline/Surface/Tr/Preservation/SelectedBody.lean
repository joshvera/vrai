import Pipeline.Surface.Tr.Preservation.BodyBuilder
import Pipeline.Surface.Tr.FragmentGuardChoice

/-! Experimental #248. Recover the input indices from the selected source
and checker, without importing an arm grammar or assuming a translation. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Builder
open _root_.Surface

def inputs (src : Source) (result : Except String Check.St) : Option (Nat × String × Cx) := do
  let .ok st := result | none
  let [(field,.int)] := src.layout.fields | none
  let some (.def_ i) := st.names.get? src.layout.state | none
  let f := src.next.decl
  let cx : Cx := { st, unit := 0, key := "::".intercalate src.next.path,
                   fn := f.name.text, stack := [f.name.text] }
  return (i,field,cx.bindState f)

def statementsOf : SBlock → List SStmt
  | .mk ss _ _ => ss

def tailOf : SBlock → SExpr
  | .mk _ e _ => e

def Derives (b : SBlock) (o : Option (Nat × String × Cx)) : Prop :=
  ∃ i field cx, o = some (i,field,cx) ∧
    Body i field cx Γ 16 1000 (statementsOf b) (tailOf b)

private def selected (b : SBlock) :
    (o : Option (Nat × String × Cx)) → Checked (Derives b o)
  | none => none
  | some (i,field,cx) =>
    (build i field cx Γ 16 1000 (statementsOf b) (tailOf b)).map fun h => ⟨⟨i,field,cx,rfl,h.down⟩⟩

variable {g : Graph} {m : String} {src : Source}

def fromValid (v : Valid g m src) :
    Checked (Valid g m src ∧ Derives src.next.decl.body (inputs src (Front.run g m))) :=
  (selected src.next.decl.body (inputs src (Front.run g m))).map fun h => ⟨v,h.down⟩

theorem fromValid_iff (v : Valid g m src) :
    (fromValid v).isSome = true ↔ Derives src.next.decl.body (inputs src (Front.run g m)) := by
  refine ⟨fun ok => ((fromValid v).get ok).down.2,?_⟩
  rintro ⟨i,field,cx,hit,proof⟩
  unfold fromValid
  rw [Option.isSome_map,hit,selected,Option.isSome_map]
  exact complete proof

/-- A spelling match cannot replace the checker's scoped lookup. -/
theorem missing_local {cx : Cx} {i key Δ d k sp ss e} {x y : Ident}
    {p pat ann v stmt q useSp inner outer}
    (miss : cx.resAtRec cx.unit q ≠ some (.local_ x.text)) :
    ¬ Body i key cx Δ d k (.require (.mk (.block (.mk
          [.let_ (.mk (.path ⟨[x],p⟩) pat) (some ann) v stmt]
          (.mk (.path ⟨[y],q⟩) useSp) inner)) outer) sp :: ss) e := by
  intro body
  cases body with
  | require _ cond _ =>
    cases cond with
    | bindFlag _ _ _ _ _ rest | bindInt _ _ _ _ _ rest =>
      cases rest with
      | group _ _ arg =>
        cases arg with
        | flagRead _ live hit =>
          have same : y.text = x.text := by simpa using live
          rw [same] at hit
          exact miss hit

theorem no_conditional (s : Schema) (method : Bool) (d : Nat) (env : Fragment.Env)
    (want : Option SortTy) (c : SExpr) (yes : SBlock) (no : SExpr) (p : Span) :
    Fragment.expr s method d env true want (.mk (.if_ c yes (some no)) p) = none := by
  cases d <;> rw [Fragment.expr] <;> rfl

theorem no_second_field {s : Schema} {i cx field a b rest}
    (shape : s.fields = a :: b :: rest) : ¬ Layout s i cx field := by
  intro layout
  have bad := shape.symm.trans layout.fields
  cases bad

end Pipeline.Surface.Tr.Fragment.Preservation.Builder
