import Pipeline.Surface.Tr.Whole.Records.BodyStmtTagDeclarations
import Pipeline.Surface.Tr.Whole.Records.BodyExprCases

/-! F0019, #440. A specialization reserves a fresh row before
elaborating its payload, then replaces that row in the extended table. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs.Tags
open _root_.Surface
open _root_.Surface.Check (M DefKind)
open BodyHistory (bindRun)
open BodyExpr.Lexical (Keeps seq ret)

theorem Safe.defOf id : Keeps Valid (Check.defOf id) := by
  unfold Check.defOf
  tag_effect

theorem Safe.showTy (t : Check.Ty) : Keeps Valid (Check.showTy t) := by
  induction t using Check.showTy.induct <;> rw [Check.showTy] <;> tag_effect

theorem Safe.inDeclaration {α : Type} {u sub} {f : M α} (inside : Keeps Valid f) :
    Keeps Valid (Check.inDeclaration u sub f) := by
  unfold Check.inDeclaration Check.withSubst Check.withSelfTy Check.withBody
  tag_effect

private theorem allocate {α : Type} {key : String} {tys : List Check.Ty}
    {name unit initial} {f : M α} (kind : α → DefKind) (empty : Kind initial)
    (inside : Keeps Valid f)
    (built : ∀ ⦃s t v⦄, f.run s = .ok (v,t) → Kind (kind v)) :
    Keeps Valid (do
      let reserve : M Nat := do
        let id := (← get).types.size
        modify fun s => {s with
          types := s.types.push ⟨name,initial⟩
          typeUnits := s.typeUnits.push unit
          monoTypes := ((key,tys),.def_ id) :: s.monoTypes
          monoOrigin := s.monoOrigin.insert id (key,tys) }
        pure id
      let id ← reserve
      let fields ← f
      modify fun s => {s with types := s.types.modify id fun d => {d with kind := kind fields}}
      return Check.Ty.def_ id) := by
  intro s pre v t run
  obtain ⟨id,m,first,rest⟩ := bindRun run
  obtain ⟨fields,z,body,last⟩ := bindRun rest
  have reserved : Valid m := by
    cases first
    exact pre.push (row := ⟨name,initial⟩) empty rfl
  cases last
  exact (inside reserved body).replace (i := id) (kind := kind fields) (built body) rfl

set_option maxHeartbeats 1200000 in
theorem instTysAt {d} (ty : ∀ te, Keeps Valid (Check.tyAt d te)) key tys sp :
    Keeps Valid (Check.instTysAt (d+1) key tys sp) := by
  rw [Check.instTysAt.eq_def]
  dsimp only
  apply BodyExpr.Lexical.read
  intro s _
  split
  · exact ret
  apply seq
  · tag_effect
  intro shown
  apply BodyExpr.Lexical.read
  intro u _
  split
  · apply allocate (initial := .struct []) DefKind.struct trivial
    · tag_effect
    · intros; trivial
  apply BodyExpr.Lexical.read
  intro w _
  split
  · rename_i item unit _
    split
    · tag_effect
    · rename_i ds _
      apply allocate (initial := .variant []) DefKind.variant (by simp [Kind,Distinct])
      · tag_effect
      · exact Builds.inDeclaration (specialized item.name d ds (fun fs => BodyExpr.buildFields d fs []))
    · tag_effect
  · tag_effect

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs.Tags
