import Pipeline.Surface.Tr.Whole.Records.BodyStmtTagNames

/-! F0019, #440. Carry the declaration loop's name check through
reservation and installation of a type row. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs.Tags
open _root_.Surface
open _root_.Surface.Check (St M Ctor DefKind)
open BodyHistory (bindRun)
open BodyExpr.Lexical (Keeps)

def Kind : DefKind → Prop
  | .variant cs => Distinct cs
  | _ => True

def Valid (s : St) : Prop :=
  ∀ ⦃i : Nat⦄ ⦃row : Check.TypeDef⦄, s.types[i]? = some row → Kind row.kind

variable {s t : St} {kind : DefKind} {i : Nat}

theorem Valid.names (h : Valid s) (ty : Check.Ty) : ConstructorNames s ty :=
  fun _ hit => h hit

theorem Valid.push {row : Check.TypeDef} (h : Valid s) (ok : Kind row.kind)
    (write : t.types = s.types.push row) : Valid t := by
  intro i r read
  rw [write] at read
  by_cases old : i < s.types.size
  · rw [Array.getElem?_push_lt old] at read
    exact h ((Array.getElem?_eq_getElem old).trans read)
  have lt := (Array.getElem?_eq_some_iff.mp read).choose
  rw [Array.size_push] at lt
  rw [show i = s.types.size by omega,Array.getElem?_push_size] at read
  cases read
  exact ok

theorem Valid.replace (h : Valid s) (ok : Kind kind)
    (write : t.types = s.types.modify i fun r => { r with kind }) : Valid t := by
  intro j r read
  rw [write,Array.getElem?_modify] at read
  split at read
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp read
    exact ok
  · exact h read

/-- The ordinary and generic loops both install their returned list.
The loop may itself elaborate fields that allocate nested variants. -/
theorem install {f : M (List Ctor)} (id : Nat) (during : Keeps Valid f) (result : Builds f) :
    Keeps Valid (do
      let cs ← f
      Check.setKind id (.variant cs)) := by
  intro s before _ t run
  obtain ⟨cs,z,body,write⟩ := bindRun run
  cases write
  exact (during before body).replace (i := id) (kind := .variant cs) (result body) rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs.Tags
