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

/-- The source item determines the full key relative to the assignment
unit. A given is keyed through the import alias, including nested uses. -/
inductive Assignment (pre : String) (x : Expr) : Item → String → Prop where
  | inline {c : ConstItem} (hit : c.value = some x) :
      Assignment pre x (.const c) (pre ++ c.name.text)
  | model {a : ModelItem} {n sp} (hit : ModelEntry.const n x sp ∈ a.entries) :
      Assignment pre x (.model a) (pre ++ n.text)
  | imported {a : UseItem} {n sp} (hit : Given.const n x sp ∈ a.givens) :
      Assignment pre x (.use a) (pre ++ a.name.text ++ "::" ++ n.text)

private theorem resolveOrigin {s : St} (source : resolve g m = .ok s)
    (src : Origin (BodyLimits.Cache.source s) u x k) :
    u < s.units.size ∧ ∃ i ∈ s.units[u]!.file.items,
      Assignment s.units[u]!.pre x i k := by
  unfold resolve at source
  split at source <;> try contradiction
  obtain ⟨_,_,a⟩ := bindResult source
  obtain ⟨_,_,b⟩ := bindResult a
  obtain ⟨⟨f,plain⟩,_,c⟩ := bindResult b
  obtain ⟨rm,model,d⟩ := bindResult c
  obtain ⟨us,units,last⟩ := bindResult d
  cases last
  have link := linked units
  change u < us.size ∧ ∃ i ∈ us[u]!.file.items, Assignment us[u]!.pre x i k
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
    obtain ⟨lt,mem,pre⟩ := link.origin _ valid _ _ used
    dsimp only [BodyLimits.Cache.source]
    rw [pre (List.ne_nil_of_mem binding)]
    exact ⟨lt,_,mem,.imported binding⟩

theorem assignmentItem (p : Phases w) (found : st.consts.get? k = some row)
    (value : row.value = some x) :
    row.valueUnit < st.units.size ∧ ∃ i ∈ st.units[row.valueUnit]!.file.items,
      Assignment st.units[row.valueUnit]!.pre x i k := by
  have source := w.input
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at source
  exact resolveOrigin (s := BodyEntry.recordingStart st) source (origin p found value)

variable {sp : Span} {i : Item}

variable {role : Role}

theorem Assignment.roomAt {pre : String} {n : Nat} (a : Assignment pre x i k)
    (h : ByRole.Room sp (itemSites i) n role) :
    ByRole.Room sp (exprSites x) n role := by
  cases a with
  | inline hit =>
    rw [itemSites,hit] at h
    exact (h.split ByRole.growsVisit (show ByRole.Grows sp (exprSites x) role from ByRole.growsVisit)).2
  | model hit =>
    rw [itemSites] at h
    refine h.each ?_ _ hit
    intro e
    cases e <;> simp only [entrySites,exprSites,typeSites] <;> grow_keys
  | imported hit =>
    rw [itemSites] at h
    refine h.each ?_ _ hit
    intro e
    cases e <;> exact ByRole.growsVisit

private theorem used {a : Collect} (pos : ¬ ByRole.Room sp a 0 role) : ByRole.Cost sp a 1 role := by
  intro l r h
  exact Nat.lt_of_not_ge fun le => pos ⟨l,r,h,le⟩

theorem separateAt {α : Type} {items : List α} {i j : α} {f : α → Collect}
    (grow : ∀ a, ByRole.Grows sp (f a) role)
    (room : ByRole.Room sp (items.forM f) 1 role) (mem : i ∈ items)
    (paid : ¬ ByRole.Room sp (f i) 0 role) (other : j ∈ items) (diff : i ≠ j) :
    ByRole.Room sp (f j) 0 role := by
  induction items with
  | nil => contradiction
  | cons a rest ih =>
    change ByRole.Room sp (f a >>= fun _ => rest.forM f) 1 role at room
    rcases List.mem_cons.mp mem with rfl | inTail
    · have tail := (room.split (used paid) (ByRole.growsList grow)).2
      exact tail.each grow j ((List.mem_cons.mp other).resolve_left (Ne.symm diff))
    rcases List.mem_cons.mp other with rfl | next
    · have spent : ¬ ByRole.Room sp (rest.forM f) 0 role :=
        fun h => paid (h.each grow i inTail)
      exact (room.split (grow _) (used spent)).1
    exact ih (room.split (grow a) (ByRole.growsList grow)).2 inTail next

theorem Assignment.room {pre : String} {n : Nat} (a : Assignment pre x i k) (h : Room sp (itemSites i) n) :
    Room sp (exprSites x) n :=
  a.roomAt (role := .expression) h

theorem separate {α : Type} {items : List α} {i j : α} {f : α → Collect}
    (grow : ∀ a, Grows sp (f a))
    (room : Room sp (items.forM f) 1) (mem : i ∈ items)
    (paid : ¬ Room sp (f i) 0) (other : j ∈ items) (diff : i ≠ j) :
    Room sp (f j) 0 :=
  separateAt (role := .expression) grow room mem paid other diff

theorem Visit.location (v : Visit st p.declared k row x) (value : row.value = some x) :
    row.valueUnit < st.units.size ∧ ∃ i ∈ st.units[row.valueUnit]!.file.items,
      Assignment st.units[row.valueUnit]!.pre x i k := by
  apply assignmentItem (k := k) p _ value
  rw [v.later.constants,(((Pass.step checkDepth).exprAt _ _).progress (b := true) v.run).constants]
  exact v.lookup

/-- Every nested occurrence is charged to the importing, declaring or
model file. A method cannot occupy the same slot, regardless
of its return type or whether the checker queues it for specialization. -/
theorem Visit.sourceRoomAt (v : Visit st p.declared k row x)
    (inj : BodyLimits.SpanInjective st) (value : row.value = some x) (sp : Span) (role : Role) :
    ByRole.Room sp (exprSites x) 1 role ∧
      (ByRole.Cost sp (exprSites x) 1 role →
       ∀ f ∈ sourceFns st row.valueUnit, ByRole.Apart sp (bodySites f) role) := by
  obtain ⟨valid,i,mem,whereAt⟩ := v.location value
  have room := ByRole.fileRoom (role := role) inj valid sp
  refine ⟨whereAt.roomAt (room.each (fun _ => ByRole.growsItem) i mem),?_⟩
  intro cost f fn
  obtain ⟨j,other,decl⟩ := List.mem_flatMap.mp fn
  have diff : i ≠ j := by
    intro eq
    subst j
    cases whereAt <;> contradiction
  have paid : ¬ ByRole.Room sp (itemSites i) 0 role := fun zero => by
    have bad := (whereAt.roomAt zero).bound cost
    contradiction
  have away := separateAt (fun _ => ByRole.growsItem) room mem paid other diff
  exact (ByRole.itemRoom away f decl).none ByRole.growsVisit

theorem Visit.sourceRoom (v : Visit st p.declared k row x)
    (inj : BodyLimits.SpanInjective st) (value : row.value = some x) (sp : Span) :
    Room sp (exprSites x) 1 ∧
      (Cost sp (exprSites x) 1 →
       ∀ f ∈ sourceFns st row.valueUnit, Apart sp (bodySites f)) :=
  v.sourceRoomAt inj value sp .expression

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.ConstantRows
