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

/-- A blocker independent of either fuel, every recording and the
initial environment. Guard accepts a literal or a less-than test only. -/
theorem block_guard_impossible {i key cx Δ d k b p q ss e} :
    ¬ Body i key cx Δ d k (.require (.mk (.block b) p) q :: ss) e := by
  intro body
  cases body with
  | require _ cond _ => cases cond

theorem no_block_guard (v : Valid g m src) {b p q ss e outer}
    (shape : src.next.decl.body = .mk (.require (.mk (.block b) p) q :: ss) e outer) :
    (fromValid v).isSome ≠ true := by
  intro hit
  obtain ⟨i,field,cx,_,proof⟩ := (fromValid_iff v).mp hit
  rw [shape] at proof
  simp only [statementsOf,tailOf] at proof
  exact block_guard_impossible proof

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
