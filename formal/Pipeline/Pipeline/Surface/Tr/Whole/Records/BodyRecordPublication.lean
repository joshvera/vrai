import Pipeline.Surface.Tr.Whole.Records.BodyRecordOrdinary

/-! F0019, #440. Publication of field lists into the checker's type
table, including specializations reached again from a cache hit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (St M Field)
open BodyHistory (bindRun)

/-- A reservation has no fields. Every populated struct has a
successful field check followed by a write at this very index. -/
inductive FieldPublication (id : Nat) (fs : List Field) : Prop where
  | reserved (empty : fs = [])
  | ordinary {b m z decls}
      (checked : (Check.fields decls).run b = .ok (fs,m))
      (posted : (Check.setKind id (.struct fs)).run m = .ok ((),z))
  | specialized {b m z unit sub d decls}
      (checked : (Check.inDeclaration unit sub (declaredAt d decls)).run b = .ok (fs,m))
      (posted : (Check.setKind id (.struct fs)).run m = .ok ((),z))

variable {id : Nat} {fs : List Field}

theorem FieldPublication.names (publication : FieldPublication id fs) :
    (fs.map (·.name)).Nodup := by
  cases publication with
  | reserved eq => simp [eq]
  | ordinary checked _ => exact (fieldNames checked).1
  | specialized checked _ => exact (genericFieldNames checked).1

def PublishedRows (rows : Array Check.TypeDef) : Prop :=
  ∀ ⦃i : Nat⦄ ⦃name fields⦄, rows[i]? = some ⟨name,.struct fields⟩ →
    FieldPublication i fields

theorem PublishedRows.distinct {rows} (all : PublishedRows rows) : DistinctRows rows :=
  fun _ _ _ slot => (all slot).names

variable {b m z : St} {α β : Type} {f : M α}

/-- An allocation can append a variant or an empty struct. The
reservation is already visible to recursive type checks. -/
theorem PublishedRows.push {rows name kind} (all : PublishedRows rows)
    (initial : ∀ fs, kind = Check.DefKind.struct fs → fs = []) :
    PublishedRows (rows.push ⟨name,kind⟩) := by
  intro i key fields slot
  rw [Array.getElem?_push] at slot
  split at slot
  · cases slot; exact .reserved (initial _ rfl)
  · exact all slot

theorem PublishedRows.write {kind} (all : PublishedRows m.types)
    (run : (Check.setKind id kind).run m = .ok ((),z))
    (source : ∀ fields, kind = .struct fields → FieldPublication id fields) :
    PublishedRows z.types := by
  cases run
  intro i name fields slot
  simp only [Array.getElem?_modify] at slot
  split at slot
  · rename_i eq
    cases eq
    obtain ⟨_,_,hit⟩ := Option.map_eq_some_iff.mp slot
    exact source _ (congrArg Check.TypeDef.kind hit)
  · exact all slot

theorem PublishedRows.generic {unit sub d decls}
    (checked : (Check.inDeclaration unit sub (declaredAt d decls)).run b = .ok (fs,m))
    (all : PublishedRows m.types)
    (posted : (Check.setKind id (.struct fs)).run m = .ok ((),z)) :
    PublishedRows z.types := by
  refine all.write posted ?_
  intro fields eq
  cases eq
  exact .specialized checked posted

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
