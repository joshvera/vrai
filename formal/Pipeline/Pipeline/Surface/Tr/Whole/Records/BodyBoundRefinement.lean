import Pipeline.Surface.Tr.Whole.Records.BodyBoundImports

/-! F0019, #440. Refinements read the imported behavior and its fairness list
in the spec unit, but qualify the map in the model unit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)

open BodyExpr.Lexical (Keeps)
open BodyExpr.Registry (Indexed Listed)

namespace Lower

variable {st s t : St} {w : Watch} {j u n : Nat}
  {e : Expr} {α : Type} {work : M α}
local notation "Tracks" => Keeps (Context st w j)

local notation "Both" => Keeps (fun s => Context st w j s ∧ Imports st s)


def SpecSources (st : St) (w : Watch) : Prop :=
  ∀ i (item : SpecItem), Item.spec item ∈ st.units[i]!.file.items →
    ∀ id x sp, ModelEntry.set id x sp ∈ item.entries → Region w i x

theorem both (a : Tracks work) (b : Keeps (Imports st) work) : Both work :=
  fun _ h _ _ run => ⟨a h.1 run,b h.2 run⟩

theorem Context.refined (h : Context st w j s) (r) :
    Context st w j {s with refined := s.refined.push r} := by
  refine ⟨?_,h.index,h.bodies⟩
  cases w with
  | bound key k => exact Frame.move h.frame rfl rfl rfl rfl rfl rfl rfl rfl
  | reference u sp => exact h.frame

theorem Rule.showQ a : Tracks (Check.showQ a) :=
  Rule.leaf (fun _ _ => Leaf.showQ _) (BodyExpr.Registry.Safe.showQ _)
    (Pass.Safe.showQ _) (fun _ => NamedDispatch.HeaderName.Lookup.Safe.showQ _)

theorem refinement (src : SpecSources st w) (r ty) : Both (Check.refinement r ty) := by
  intro s h v t run
  refine ⟨?_,Imports.refinement _ _ h.2 run⟩
  unfold Check.refinement at run
  obtain ⟨⟨item,i⟩,_,find,rest⟩ := bindRun run
  obtain ⟨rfl,name,found⟩ := findSpec find
  obtain ⟨settings,_,read,tail⟩ := bindRun rest
  obtain ⟨rfl,values⟩ := specSettings read
  have valid := values.interior (src i item (h.2.2 name item i found))
  refine (show Tracks _ from ?_) h.1 tail
  apply BodyExpr.Lexical.seq (Rule.inUnit (Rule.behavior valid _ _))
  rintro ⟨ik,nk,high⟩
  apply BodyExpr.Lexical.read
  intro current _
  apply BodyExpr.Lexical.either
  case' x =>
    apply BodyExpr.Lexical.seq (Rule.qualify r.map)
    intro mk
    apply BodyExpr.Lexical.seq
    · intro a ok _ b written
      cases written
      exact ok.refined _
    intro _
  all_goals
    apply BodyExpr.Lexical.seq (Rule.inUnit (refinementFairness valid high))
    intro nf
    formula_frame

theorem refinements (src : SpecSources st w) (rs ty info) :
    Both (BodyRecords.refinementLoop rs ty info) := by
  unfold BodyRecords.refinementLoop
  apply BodyExpr.Registry.members
  intro r _ acc
  apply BodyExpr.Lexical.seq (refinement src r ty)
  rintro ⟨props,steps⟩
  exact BodyExpr.Lexical.ret

end Lower

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
