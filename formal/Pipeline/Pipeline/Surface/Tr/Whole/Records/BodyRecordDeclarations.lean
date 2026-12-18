import Pipeline.Surface.Tr.Whole.Records.BodyRecordRowChecks

/-! F0019, #440. The ordinary declaration pass and generic
instantiation check each field name before resolving its type. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (St M Field)
open BodyHistory (bindRun)
open BodyHistory.Pass (Tables step)

variable {b z : St} {d : Nat} {decls : List FieldDecl} {fs : List Field}

private def declareOne (d : Nat) (f : FieldDecl) (acc : List Field) :
    M (ForInStep (List Field)) := do
  if acc.any (·.name == f.name.text) then
    Check.err f.name.span s!"field {f.name.text} is declared twice"
  return .yield (acc ++ [⟨f.name.text, ← Check.tyAt d f.ty⟩])

private theorem declarationLoop {acc : List Field}
    (run : (forIn decls acc (declareOne d)).run b = .ok (fs,z))
    (unique : (acc.map (·.name)).Nodup) :
    (fs.map (·.name)).Nodup ∧
      fs.map (·.name) = acc.map (·.name) ++ decls.map (·.name.text) ∧ Tables b z := by
  induction decls generalizing b acc with
  | nil => cases run; exact ⟨unique,by simp,.refl _⟩
  | cons f decls ih =>
    rw [List.forIn_cons] at run
    obtain ⟨_,_,first,rest⟩ := bindRun run
    unfold declareOne at first
    split at first
    · contradiction
    rename_i fresh
    obtain ⟨t,_,typed,added⟩ := bindRun first
    cases added
    have absent : f.name.text ∉ acc.map (·.name) := by
      intro mem
      obtain ⟨g,hit,eq⟩ := List.mem_map.mp mem
      exact fresh (List.any_eq_true.mpr ⟨g,hit,by simp [eq]⟩)
    obtain ⟨ok,eq,later⟩ := ih rest (by simpa [List.nodup_append,unique] using absent)
    exact ⟨ok,by simp [eq],(((step d).tyAt _).tables typed).trans later⟩

/-- The loop used by generic structs and named variant payloads. -/
def declaredAt (d : Nat) (decls : List FieldDecl) : M (List Field) :=
  forIn decls [] (declareOne d) >>= fun fs => pure fs

private theorem declaredRows (run : (declaredAt d decls).run b = .ok (fs,z)) :
    (fs.map (·.name)).Nodup ∧ fs.map (·.name) = decls.map (·.name.text) ∧ Tables b z := by
  unfold declaredAt at run
  obtain ⟨_,_,loop,last⟩ := bindRun run
  cases last
  exact declarationLoop loop (by simp)

theorem declaredNames (run : (declaredAt d decls).run b = .ok (fs,z)) :
    (fs.map (·.name)).Nodup ∧ fs.map (·.name) = decls.map (·.name.text) :=
  ⟨(declaredRows run).1,(declaredRows run).2.1⟩

/-- Generic declarations may allocate additional definitions while
checking field types. All earlier rows, including the reservation
for the generic struct itself, survive the substitution scope. -/
theorem genericFieldNames {unit sub}
    (run : (Check.inDeclaration unit sub (declaredAt d decls)).run b = .ok (fs,z)) :
    (fs.map (·.name)).Nodup ∧ fs.map (·.name) = decls.map (·.name.text) ∧
      ∀ i, i < b.types.size → z.types[i]? = b.types[i]? := by
  obtain ⟨_,_,u,v,checked,_,_,before,after⟩ := declarationRun run
  obtain ⟨unique,order,tables⟩ := declaredRows checked
  refine ⟨unique,order,?_⟩
  rw [← before,← after]
  exact tables.rows

theorem fieldNames (run : (Check.fields decls).run b = .ok (fs,z)) :
    (fs.map (·.name)).Nodup ∧ fs.map (·.name) = decls.map (·.name.text) := by
  unfold Check.fields at run
  exact declaredNames (d := checkDepth) (b := b) (z := z) run

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
