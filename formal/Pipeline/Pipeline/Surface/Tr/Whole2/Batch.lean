import Pipeline.Surface.Tr.Whole.Extension

/-! Experimental F0019 / #248. A batch invokes the real entry point on each
original graph. It never drops sibling files, specs or model declarations. -/

namespace Pipeline.Surface.Tr.Fragment.Whole2
open _root_.Surface TypedTLA

structure Job (α : Type) where
  graph : Graph
  name : String
  source : α

namespace Job
variable {α : Type} {R : α → Check.St → TFull → Prop}

def run (j : Job α) := accept j.graph j.name

def Exact (R : α → Check.St → TFull → Prop) (j : Job α) (t : TFull) : Prop :=
  ∃ st, Front.run j.graph j.name = .ok st ∧ trFull st = .ok t ∧
    j.run = .ok t ∧ t.model.M.Typed t.model.S ∧ R j.source st t

def Sound (C : Job α → Prop) (R : α → Check.St → TFull → Prop) : Prop :=
  ∀ j, C j → ∃ t, Exact R j t

inductive Paired (P : Job α → TFull → Prop) : List (Job α) → List TFull → Prop where
  | nil : Paired P [] []
  | cons {j t js ts} : P j t → Paired P js ts → Paired P (j :: js) (t :: ts)

theorem batch {C : Job α → Prop} (sound : Sound C R) (jobs : List (Job α))
    (covered : ∀ j ∈ jobs, C j) :
    ∃ ts, jobs.mapM run = .ok ts ∧ Paired (Exact R) jobs ts := by
  induction jobs with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons j js ih =>
    obtain ⟨t,h⟩ := sound j (covered j (.head _))
    obtain ⟨ts,ok,all⟩ := ih fun i mem => covered i (.tail _ mem)
    refine ⟨t :: ts,?_,.cons h all⟩
    obtain ⟨_,_,_,hit,_⟩ := h
    rw [List.mapM_cons,hit,ok]
    rfl

def Original (j : Job Source) : Prop :=
  ∃ p : Whole.Input, j.source = p.src ∧ Whole.Valid j.graph j.name p ∧
    Whole.Covered Whole.Actions Whole.Tests p

theorem original : Sound Original Retains := by
  rintro j ⟨p,src,v,h⟩
  obtain ⟨st,t,front,full,hit,typed,r⟩ := Whole.combined v h
  exact ⟨t,st,front,full,hit,typed,src.symm ▸ r⟩

theorem originals (jobs : List (Job Source)) (covered : ∀ j ∈ jobs, Original j) :
    ∃ ts, jobs.mapM run = .ok ts ∧ Paired (Exact Retains) jobs ts :=
  batch original jobs covered

end Job
end Pipeline.Surface.Tr.Fragment.Whole2
