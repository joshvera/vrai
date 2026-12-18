import Pipeline.Surface.Tr.Whole.Records.BodyResolutionOrigin

/-! F0019, #440. A resolution in a committed specialization spends
the file's occurrence at a body, leaving every header disjoint. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence
open BodyLayout.ConstantRows (separateAt)

namespace HeaderSites
variable {k : FocusAt true} {owner f : FnItem} {fs : List FnItem} {a b : Collect}

/-- The selected body occupies the only available name occurrence.
Subwalks that omit it have a budget of zero. -/
structure Budget (k : FocusAt true) (owner : FnItem) (a : Collect) (fs : List FnItem) : Prop where
  used : FocusFor.live k → ¬ ByRole.Room k.key.span (bodySites owner) 0 .resolution
  room : FocusFor.live k → ByRole.Room k.key.span a 1 .resolution
  other : FocusFor.live k → owner ∉ fs → ByRole.Room k.key.span a 0 .resolution

theorem Budget.prefix (h : Budget k owner (a >>= fun _ => b) fs)
    (left : ByRole.Grows k.key.span a .resolution)
    (right : ByRole.Grows k.key.span b .resolution)
    (owns : owner ∈ fs → ByRole.Room k.key.span b 0 .resolution →
      ByRole.Room k.key.span (bodySites owner) 0 .resolution) :
    child k a ∧ Budget k owner b fs := by
  refine ⟨?_,h.used,fun live => ((h.room live).split left right).2,
    fun live miss => ((h.other live miss).split left right).2⟩
  intro live
  by_cases mem : owner ∈ fs
  · have paid : ByRole.Cost k.key.span b 1 .resolution := by
      intro x y run
      exact Nat.lt_of_not_ge fun le => h.used live (owns mem ⟨x,y,run,le⟩)
    exact ((h.room live).split left paid).1.none left
  exact ((h.other live mem).split left right).1.none left

theorem Budget.fn (h : Budget k owner (functionSites f) [f]) : Good k f := by
  have sig := (Budget.prefix (a := BodyLimits.Occurrence.signature f.params f.ret)
    (b := bodySites f) h ByRole.costSignature ByRole.growsVisit (by
      intro mem
      cases List.mem_singleton.mp mem
      exact id)).1.signature (f := f)
  exact ⟨sig.1,sig.2,fun _ => True.intro⟩

theorem Budget.many (h : Budget k owner (fs.forM functionSites) fs) : Good k fs := by
  intro g mem
  refine Budget.fn (owner := owner) ⟨h.used,
    fun live => (h.room live).each (fun _ => ByRole.growsFunction) _ mem,?_⟩
  intro live other
  by_cases inside : owner ∈ fs
  · exact separateAt (fun _ => ByRole.growsFunction) (h.room live) inside
      (fun zero => h.used live (ByRole.bodyRoom zero)) mem
      (fun eq => other (List.mem_singleton.mpr eq))
  exact (h.other live inside).each (fun _ => ByRole.growsFunction) _ mem

theorem Budget.item {i : Item} (h : Budget k owner (itemSites i) (functions i)) :
    Good k i := by
  by_cases empty : functions i = []
  · apply child.noFunctions _ empty
    intro live
    exact (h.other live (by simp [empty])).none ByRole.growsItem
  cases i <;> try contradiction
  case fn => exact h.fn
  case struct s =>
    rw [itemSites,functions,loop (g := fun f => typeSites f.ty) (by intro; rfl)] at h
    have pair := h.prefix (ByRole.growsList fun _ => ByRole.growsVisit)
      (ByRole.growsList fun _ => ByRole.growsFunction) (fun mem zero =>
        ByRole.bodyRoom (zero.each (fun _ => ByRole.growsFunction) _ mem))
    exact ⟨pair.1.goodFields,pair.2.many⟩
  case impl i =>
    rw [itemSites,functions] at h
    have args := (h.prefix (by site_growth) (by site_growth) (fun mem zero =>
      ByRole.bodyRoom (((zero.split (by site_growth)
        (ByRole.growsList fun _ => ByRole.growsFunction)).2).each
          (fun _ => ByRole.growsFunction) _ mem))).2
    have pair := args.prefix (by site_growth) (ByRole.growsList fun _ => ByRole.growsFunction)
      (fun mem zero => ByRole.bodyRoom (zero.each (fun _ => ByRole.growsFunction) _ mem))
    exact ⟨fun _ mem => child.ty (pair.1.each (fun _ => ByRole.growsVisit) _ mem),pair.2.many⟩

end HeaderSites

variable {g : Graph} {m : String} {st : Check.St} {w : History g m st}
  {v : Visit} {q : Block} {u : Nat} {sp : Span}

theorem ResolutionWrite.headers (write : ResolutionWrite v q (u,sp.lo,sp.hi))
    (line : Line st v) (hit : blockAt v = some q)
    (inj : BodyLimits.SpanInjective st) : State ((ordinaryName u sp).home 0) w.source := by
  apply start w.input rfl
  intro j lt i mem
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at mem lt
  apply HeaderSites.Budget.item (owner := q.item)
  constructor
  · exact fun _ zero => (write.occurrence (sp := sp)).2 (zero.none ByRole.growsVisit)
  · intro live
    have same : j = u := live.1
    subst j
    exact (ByRole.fileRoom inj lt sp).each (fun _ => ByRole.growsItem) _ mem
  · intro live other
    have same : j = u := live.1
    subst j
    exact write.otherItem (sp := sp) line hit inj mem other

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
