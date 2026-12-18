import Pipeline.Surface.Tr.Whole.Records.BodyRecordInduction
import Pipeline.Surface.Tr.Whole.Records.BodyRecordNameSite

/-! F0019, #440. Resolve shorthand fields under the scope and name
tables of the recorded value visit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open Families.Records (Entries)

variable {st b mid after : St} {rs : BodyLimits.RequestRoots st} {Γ : TyEnv}
  {Φ : FnTyEnv} {c : Cx} {w : Option Check.Ty} {raw result : V} {τ : Ty}
  {depth d n fuel : Nat} {s : Span} {p : _root_.Surface.Path} {args : List TypeExpr}
  {gs : Entries} {fs : List Check.Field} {base : Option SExpr}

/-- A free shorthand always takes the constructor branch of a direct
row. The only remaining obstructions are visible receiver spellings
and fields with a Nat destination, including nested conversions. -/
theorem Visit.uncoveredShort
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (failed : ¬ DirectRow b c fs gs) :
    ∃ f ∈ fs, ∃ x t info, gs.find? (·.1.text == f.name) = some (x,none) ∧
      BodyBindings.visible b f.name = some (t,info) ∧
      (f.name = "self" ∨ mentionsNat f.ty = true) := by
  obtain ⟨f,mem,x,found,free | ⟨localHit,bad⟩⟩ := here.rowObstruction selected failed
  · obtain ⟨_,_,hc⟩ := here.checked
    exact (noLocalConflict hc selected here.clear free.2).elim
  obtain ⟨⟨t,info⟩,hit⟩ := Option.ne_none_iff_exists'.mp localHit
  refine ⟨f,mem,x,t,info,found,hit,?_⟩
  by_cases receiver : f.name = "self"
  · exact .inl receiver
  right
  cases plain : mentionsNat f.ty with
  | true => rfl
  | false =>
    exfalso
    have ne : f.ty ≠ .nat := by intro eq; rw [eq,mentionsNat] at plain; contradiction
    refine bad ⟨⟨_,_,hit⟩,receiver,by simp [natNested,plain],?_⟩
    generalize f.ty = ty at ne ⊢
    cases ty <;> first | rfl | exact (ne rfl).elim

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
