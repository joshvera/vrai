import Pipeline.Surface.Tr.Whole.Records.BodyEndpointNested

/-! F0019, #440. An ordinary signature can be registered only once
at a given resolution occurrence. Distinct callable keys alone would
not exclude two owners with the same parameter or result site. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence
open BodyLimits (SpanInjective)
open Pass (Slot Valid)

variable {s t st : St} {u : Nat} {sp : Span} {f : FnItem} {h j : Header}

def Uses (sp : Span) (f : FnItem) : Prop :=
  ByRole.Cost sp (BodyLimits.Occurrence.signature f.params f.ret) 1 .resolution

open Classical in
private noncomputable def charge (sp : Span) (f : FnItem) : Nat :=
  if Uses sp f then 1 else 0

private noncomputable def total (sp : Span) (fs : List FnItem) : Nat :=
  (fs.map (charge sp)).sum

private theorem price (sp : Span) (f : FnItem) :
    ByRole.Cost sp (functionSites f) (charge sp f) .resolution := by
  unfold charge
  split
  · rename_i paid
    exact ByRole.Cost.seq paid ByRole.growsVisit
  exact ByRole.growsFunction

private theorem prices (sp : Span) (fs : List FnItem) :
    ByRole.Cost sp (fs.forM functionSites) (total sp fs) .resolution := by
  induction fs with
  | nil => exact ByRole.growsPure
  | cons f fs ih => exact (price sp f).seq ih

private theorem itemPrice (sp : Span) (i : Item) :
    ByRole.Cost sp (itemSites i) (total sp (functions i)) .resolution := by
  cases i <;> first | exact ByRole.growsItem | skip
  case fn f =>
    simp only [functions,total,List.map_singleton,List.sum_singleton]
    exact price sp f
  case struct r =>
    rw [itemSites,functions,← Nat.zero_add (total _ _)]
    exact ByRole.Cost.seq (by site_growth) (prices sp r.derived)
  case impl i =>
    rw [itemSites,functions,← Nat.zero_add (total _ _),← Nat.zero_add (0 + _)]
    exact ByRole.Cost.seq (by site_growth) (ByRole.Cost.seq (by site_growth) (prices sp i.items))

private theorem filePrice (sp : Span) (is : List Item) :
    ByRole.Cost sp (is.forM itemSites) (total sp (is.flatMap functions)) .resolution := by
  induction is with
  | nil => exact ByRole.growsPure
  | cons i is ih =>
    rw [List.flatMap_cons,total,List.map_append,List.sum_append]
    exact (itemPrice sp i).seq ih

private theorem smaller {xs ys : List FnItem} (sub : xs.Sublist ys) :
    total sp xs ≤ total sp ys := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih =>
    simp only [total,List.map_cons,List.sum_cons]
    exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons_cons _ _ ih =>
    simp only [total,List.map_cons,List.sum_cons]
    exact Nat.add_le_add_left ih _

theorem usedItem {i : Item} (mem : f ∈ functions i) (used : Uses sp f) :
    ¬ ByRole.Room sp (itemSites i) 0 .resolution := by
  intro empty
  have lower := smaller (sp := sp) (List.singleton_sublist.mpr mem)
  have bound := Nat.le_trans lower (empty.bound (itemPrice sp i))
  simp [total,charge,used] at bound

theorem uniqueHeader (inj : SpanInjective st) (left : Valid st (u,h)) (right : Valid st (u,j))
    (one : Uses sp h.2.2) (two : Uses sp j.2.2) : h = j := by
  have limit := (ByRole.fileRoom (role := .resolution) inj
    (List.mem_range.mp left.1) sp).bound (filePrice sp _)
  have bound := Nat.le_trans (smaller (sp := sp) (fromFile st u)) limit
  have inside : h ∈ Pass.items st u := left.2
  have other : j ∈ Pass.items st u := right.2
  obtain ⟨xs,ys,eq⟩ := List.mem_iff_append.mp inside
  rw [eq] at bound other
  have rest : total sp ((xs ++ ys).map (·.2.2)) = 0 := by
    simp only [total,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at bound ⊢
    rw [show charge sp h.2.2 = 1 by simp [charge,one]] at bound
    omega
  rcases List.mem_append.mp other with before | atOrAfter
  · have paid := smaller (sp := sp) ((List.singleton_sublist.mpr
      (List.mem_append_left ys before)).map (fun a : Header => a.2.2))
    rw [rest] at paid
    simp [total,charge, two] at paid
  rcases List.mem_cons.mp atOrAfter with same | after
  · exact same.symm
  have paid := smaller (sp := sp) ((List.singleton_sublist.mpr
    (List.mem_append_right xs after)).map (fun a : Header => a.2.2))
  rw [rest] at paid
  simp [total,charge, two] at paid

open Pass (Registration Registrations Unique)
variable {a b z : St} {P : Slot → Prop}

theorem trail (chain : Registrations P s t) : Pass.Trail s t := by
  induction chain with
  | metadata same =>
    unfold Pass.HeaderMeta at same
    rw [same]
    exact ⟨⟨rfl,rfl,rfl⟩,List.suffix_refl _⟩
  | append _ _ l r => exact l.trans r
  | one _ reg => cases reg with | install _ _ _ _ _ _ stage => exact stage.trail

private theorem earlier (chain : Registrations P s t) (inj : SpanInjective t) :
    SpanInjective s := by
  unfold SpanInjective at *
  rwa [← (trail chain).env.units]

/-- Even when other units and lazy specializations intervene, a second
registration at the same source site would have to pass the freshness
test for the already installed key. -/
theorem noSecond (first : Registration s a (u,h)) (one : Uses sp h.2.2)
    (middle : Registrations P a b) (second : Registration b t (u,j)) (two : Uses sp j.2.2)
    (inj : SpanInjective t) (distinct : Unique t) : False := by
  cases first with
  | @install z _ k row _ left eq _ _ _ firstStage =>
    cases second with
    | install _ right other fresh _ _ last =>
      have env := firstStage.trail.env.trans (trail middle).env
      have agree : SpanInjective b := by
        unfold SpanInjective at *
        rwa [← last.trail.env.units]
      have same := uniqueHeader agree (env.valid.mpr left) right one two
      have name : Pass.key b u j = k := by rw [← same,env.keyEq]; exact eq
      have pre : (Pass.putCall z k row).callables.get? k = some row := by simp [Pass.putCall]
      have nd := last.trail.unique distinct
      have hit := (Segment.walk middle.walk nd).during.calls.read nd.order pre
      have miss : b.callables.get? k = none := by rw [← name,other]; exact fresh
      rw [miss] at hit
      contradiction

def Away (u : Nat) (sp : Span) (j : Slot) := j.1 = u → ¬ Uses sp j.2.2.2

/-- Split the actual registration loop at the sole possible ordinary
signature owning this name. Either side is free of that occurrence. -/
theorem splitAt (chain : Registrations P s t) (inj : SpanInjective t) (distinct : Unique t) :
    Registrations (Away u sp) s t ∨
      ∃ b z h, Registrations (Away u sp) s b ∧ Registration b z (u,h) ∧
        Uses sp h.2.2 ∧ Registrations (Away u sp) z t := by
  induction chain with
  | metadata same => exact .inl (.metadata same)
  | @one s t slot _ reg =>
    by_cases off : Away u sp slot
    · exact .inl (.one off reg)
    obtain ⟨v,h⟩ := slot
    have eq : v = u := Classical.byContradiction fun ne => off fun same => (ne same).elim
    subst v
    have used : Uses sp h.2.2 := Classical.byContradiction fun no => off fun _ => no
    exact .inr ⟨s,t,h,.metadata rfl,reg,used,.metadata rfl⟩
  | append _ tail ih next =>
    rcases ih (earlier tail inj) ((trail tail).unique distinct) with l | ⟨_,_,_,pre,reg,paid,post⟩
    · rcases next inj distinct with r | ⟨b,z,h,before,one,used,after⟩
      · exact .inl (l.append r)
      exact .inr ⟨b,z,h,l.append before,one,used,after⟩
    rcases next inj distinct with r | ⟨_,_,_,before,two,used,after⟩
    · exact .inr ⟨_,_,_,pre,reg,paid,post.append r⟩
    exact (noSecond reg paid (post.append before) two used (earlier after inj)
      ((trail after).unique distinct)).elim

theorem Away.free {slot : Slot} (away : Away u sp slot) :
    child ((ordinaryName u sp).home slot.1)
      (BodyLimits.Occurrence.signature slot.2.2.2.params slot.2.2.2.ret) := by
  intro live
  apply Classical.byContradiction
  intro occupied
  apply away live.1
  intro x y run
  have grow := ByRole.costSignature (sp := sp) (role := .resolution) x y run
  apply Nat.lt_of_not_ge
  intro le
  exact occupied ⟨x,y,run,Nat.le_antisymm le grow⟩

theorem Away.types {slot : Slot} (away : Away u sp slot)
    {te} (mem : te ∈ HeaderName.types slot.2.2.2) :
    child ((ordinaryName u sp).home slot.1) (typeSites te) := by
  have free := away.free
  rw [sites] at free
  exact free.each (fun _ => ByRole.growsVisit) _ mem

theorem Away.signature {slot : Slot} (away : Away u sp slot) :
    Good ((ordinaryName u sp).home slot.1) slot.2.2.2 := by
  have pair := away.free.signature (f := slot.2.2.2)
  exact ⟨pair.1,pair.2,fun _ => trivial⟩

/-- The selection check discharges both the source occurrence bound
and the separation of ordinary keys from the lazy registration log. -/
theorem checked {g m} {rs : BodyLimits.RequestRoots st}
    (hist : History g m st) (selected : BodyLimits.roots st = .ok rs)
    (u : Nat) (sp : Span) :
    ∃ s t, Check.declareCallables.run s = .ok ((),t) ∧ Pass.Trail t st ∧
      (Registrations (Away u sp) s t ∨
        ∃ b z h, Registrations (Away u sp) s b ∧ Registration b z (u,h) ∧
          Uses sp h.2.2 ∧ Registrations (Away u sp) z t) := by
  obtain ⟨phase⟩ := phases hist
  have setup := phase.setup
  unfold declarations at setup
  obtain ⟨_,_,_,rest⟩ := bindRun setup
  obtain ⟨⟨⟩,_,_,rest⟩ := bindRun rest
  obtain ⟨_,_,_,rest⟩ := bindRun rest
  obtain ⟨_,s,_,rest⟩ := bindRun rest
  obtain ⟨⟨⟩,t,calls,rest⟩ := bindRun rest
  obtain ⟨_,_,derived,rest⟩ := bindRun rest
  obtain ⟨_,_,specs,finish⟩ := bindRun rest
  have post : Pass.Progress true t phase.declared :=
    ((Pass.Safe.declareDerived.progress derived).trans
      (Pass.Safe.declareSpecs.progress specs)).trans (Pass.Safe.defineConsts.progress finish)
  have later := post.toEffect.trail.trans
    ((Pass.direct phase.calls).effect.toEffect.trail.trans (Pass.logs phase).1)
  have inj := BodyLimits.roots_spanInjective selected
  unfold SpanInjective at inj
  rw [later.env.units] at inj
  exact ⟨s,t,calls,later,splitAt (Pass.registrations calls).2 inj
    (later.unique (Pass.unique (BodyLimits.roots_distinctDeclarations selected)))⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName
