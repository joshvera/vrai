import Pipeline.Surface.Tr.Whole.Records.BodyConstantVisits
import Pipeline.Surface.Tr.Whole.Records.BodySlotFile

/-! F0019, #440. Locate the assigned expression in the resolved file
whose occurrence budget applies to it, including inherited settings. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.ConstantRows
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence

variable {g : Graph} {m : String} {st : St} {w : History g m st}
  {p : Phases w} {k : String} {row : Check.ConstDef} {x : Expr} {u : Nat}

inductive Assignment (x : Expr) : Item → Prop where
  | inline {c : ConstItem} (hit : c.value = some x) : Assignment x (.const c)
  | model {a : ModelItem} {n sp} (hit : ModelEntry.const n x sp ∈ a.entries) : Assignment x (.model a)
  | imported {a : UseItem} {n sp} (hit : Given.const n x sp ∈ a.givens) : Assignment x (.use a)

private theorem resolveOrigin {s : St} (source : resolve g m = .ok s)
    (src : Origin (BodyLimits.Cache.source s) u x) :
    u < s.units.size ∧ ∃ i ∈ s.units[u]!.file.items, Assignment x i := by
  unfold resolve at source
  split at source <;> try contradiction
  obtain ⟨_,_,a⟩ := bindResult source
  obtain ⟨_,_,b⟩ := bindResult a
  obtain ⟨⟨f,plain⟩,_,c⟩ := bindResult b
  obtain ⟨rm,model,d⟩ := bindResult c
  obtain ⟨us,units,last⟩ := bindResult d
  cases last
  have link := linked units
  change u < us.size ∧ ∃ i ∈ us[u]!.file.items, Assignment x i
  cases src with
  | inline valid decl value =>
    obtain ⟨i,mem,eq⟩ := List.mem_filterMap.mp decl
    cases i <;> cases eq
    exact ⟨valid,_,mem,.inline value⟩
  | model setting =>
    obtain ⟨item,mem,hit⟩ := modelEntry model _ setting
    rw [link.entry]
    exact ⟨link.head,_,mem,.model hit⟩
  | imported valid used binding =>
    obtain ⟨lt,mem⟩ := link.origin _ valid _ _ used
    exact ⟨lt,_,mem,.imported binding⟩

theorem assignmentItem (p : Phases w) (found : st.consts.get? k = some row)
    (value : row.value = some x) :
    row.valueUnit < st.units.size ∧ ∃ i ∈ st.units[row.valueUnit]!.file.items, Assignment x i := by
  have source := w.input
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at source
  exact resolveOrigin (s := BodyEntry.recordingStart st) source (origin p found value)

variable {sp : Span} {i : Item}

theorem Assignment.room {n : Nat} (a : Assignment x i) (h : Room sp (itemSites i) n) :
    Room sp (exprSites x) n := by
  cases a with
  | inline hit =>
    rw [itemSites,hit] at h
    exact (h.split growsVisit (show Grows sp (exprSites x) from growsVisit)).2
  | model hit =>
    rw [itemSites] at h
    refine h.each ?_ _ hit
    intro e
    cases e <;> simp only [entrySites,exprSites,typeSites] <;> site_growth
  | imported hit =>
    rw [itemSites] at h
    refine h.each ?_ _ hit
    intro e
    cases e <;> exact growsVisit

private theorem used {a : Collect} (pos : ¬ Room sp a 0) : Cost sp a 1 := by
  intro l r h
  exact Nat.lt_of_not_ge fun le => pos ⟨l,r,h,le⟩

private theorem separate {items : List Item} {j : Item}
    (room : Room sp (items.forM itemSites) 1) (mem : i ∈ items)
    (paid : ¬ Room sp (itemSites i) 0) (other : j ∈ items) (diff : i ≠ j) :
    Room sp (itemSites j) 0 := by
  induction items with
  | nil => contradiction
  | cons a rest ih =>
    change Room sp (itemSites a >>= fun _ => rest.forM itemSites) 1 at room
    rcases List.mem_cons.mp mem with rfl | inTail
    · have tail := (room.split (used paid) (growsList fun _ => growsItem)).2
      exact tail.each (fun _ => growsItem) j ((List.mem_cons.mp other).resolve_left (Ne.symm diff))
    rcases List.mem_cons.mp other with rfl | next
    · have spent : ¬ Room sp (rest.forM itemSites) 0 :=
        fun h => paid (h.each (fun _ => growsItem) i inTail)
      exact (room.split growsItem (used spent)).1
    exact ih (room.split growsItem (growsList fun _ => growsItem)).2 inTail next

theorem Visit.location (v : Visit st p.declared k row x) (value : row.value = some x) :
    row.valueUnit < st.units.size ∧ ∃ i ∈ st.units[row.valueUnit]!.file.items, Assignment x i := by
  apply assignmentItem (k := k) p _ value
  rw [v.later.constants,(((Pass.step checkDepth).exprAt _ _).progress (b := true) v.run).constants]
  exact v.lookup

/-- Every nested occurrence is charged to the importing, declaring or
model file. A method cannot occupy the same expression slot, regardless
of its return type or whether the checker queues it for specialization. -/
theorem Visit.sourceRoom (v : Visit st p.declared k row x)
    (inj : BodyLimits.SpanInjective st) (value : row.value = some x) (sp : Span) :
    Room sp (exprSites x) 1 ∧
      (Cost sp (exprSites x) 1 →
       ∀ f ∈ sourceFns st row.valueUnit, Apart sp (bodySites f)) := by
  obtain ⟨valid,i,mem,whereAt⟩ := v.location value
  have room := fileRoom inj valid sp
  refine ⟨whereAt.room (room.each (fun _ => growsItem) i mem),?_⟩
  intro cost f fn
  obtain ⟨j,other,decl⟩ := List.mem_flatMap.mp fn
  have diff : i ≠ j := by
    intro eq
    subst j
    cases whereAt <;> contradiction
  have paid : ¬ Room sp (itemSites i) 0 := fun zero => by
    have bad := (whereAt.room zero).bound cost
    contradiction
  exact (itemRoom (separate room mem paid other diff) f decl).none growsVisit

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.ConstantRows
