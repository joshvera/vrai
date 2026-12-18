import Pipeline.Surface.Tr.Whole.Records.BodyBoundSiblings

/-! F0019, #440. Locate each lowering root in its original file. A setting can
come from an inherited model, and a formula can be a method of a larger item. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St)

namespace Lower
open BodyLimits.Occurrence
open NamedDispatch
open ConstantRows (separateAt)

variable {st : St} {g : Graph} {m : String} {hist : History g m st}
  {err : BodyLimits.Problem} {u n : Nat} {sp : Span} {x y : Expr} {i j : Item}

inductive Site : Item → Expr → Prop where
  | model {a : ModelItem} {id x pos} :
      ModelEntry.set id x pos ∈ a.entries → Site (.model a) x
  | spec {a : SpecItem} {id x pos} :
      ModelEntry.set id x pos ∈ a.entries → Site (.spec a) x
  | formula {i f} : f ∈ functions i → Site i (Check.blockTail f.body)

private theorem resolvedSetting {s : St} {id pos}
    (src : resolve g m = .ok s) (mem : ModelEntry.set id x pos ∈ s.model.entries) :
    ∃ i ∈ s.units[0]!.file.items, Site i x := by
  unfold resolve at src
  split at src <;> try contradiction
  obtain ⟨_,_,a⟩ := bindResult src
  obtain ⟨_,_,b⟩ := bindResult a
  obtain ⟨⟨f,_⟩,_,c⟩ := bindResult b
  obtain ⟨rm,model,d⟩ := bindResult c
  obtain ⟨us,units,last⟩ := bindResult d
  cases last
  obtain ⟨item,source,entry⟩ := modelEntry model _ mem
  rw [← (linked units).entry] at source
  exact ⟨_,source,.model entry⟩

theorem Root.site (h : History g m st) (root : Root st u x) :
    ∃ i ∈ st.units[u]!.file.items, Site i x := by
  cases root with
  | model mem =>
    have src := h.input
    rw [recordingStartOfStable (w := h) (resolvedInputStability h)] at src
    exact resolvedSetting (s := BodyEntry.recordingStart st) src mem
  | spec item mem => exact ⟨_,item,.spec mem⟩
  | formula listed =>
    obtain ⟨i,mem,fn⟩ := List.mem_flatMap.mp ((fromFile st u).subset listed)
    exact ⟨i,mem,.formula fn⟩

theorem validUnit (mem : i ∈ st.units[u]!.file.items) : u < st.units.size := by
  apply Classical.byContradiction
  intro short
  rw [getElem!_neg st.units u short] at mem
  exact List.not_mem_nil mem

private theorem growEntry (a : ModelEntry) : ByRole.Grows sp (entrySites a) .resolution := by
  cases a <;> simp only [entrySites,exprSites,typeSites] <;> grow_keys

theorem Site.room (atSite : Site i x)
    (room : ByRole.Room sp (itemSites i) n .resolution) :
    ∃ d, ByRole.Room sp (BodyLimits.Occurrence.visit d (.expr x)) n .resolution := by
  cases atSite with
  | model mem | spec mem =>
    rw [itemSites] at room
    exact ⟨checkDepth,room.each growEntry _ mem⟩
  | @formula item f mem =>
    have body := ByRole.itemRoom room f mem
    unfold bodySites at body
    cases b : f.body with
    | mk ss e loc =>
      rw [b] at body
      change ByRole.Room sp (BodyLimits.Occurrence.visit ((checkDepth-1)+1)
        (.block (.mk ss e loc))) n .resolution at body
      rw [blockSites] at body
      exact ⟨checkDepth-1,(body.split (ByRole.growsList fun _ => ByRole.growsStmt)
        ByRole.growsVisit).2⟩

private theorem entriesApart {entries : List ModelEntry} {a b p q}
    (room : ByRole.Room err.span (entries.forM entrySites) 1 .resolution)
    (first : ModelEntry.set a x p ∈ entries) (other : ModelEntry.set b y q ∈ entries)
    (paid : Spent err x) (diff : x ≠ y) (ref : Reference err.span y) : False := by
  have zero := separateAt growEntry room first
    (fun none => Nat.not_succ_le_zero 0 (none.bound (charged paid.used checkDepth))) other
    (by intro same; cases same; contradiction)
  exact Nat.not_succ_le_zero 0 (zero.bound (charged (ref.used err.unit) checkDepth))

private theorem functionPaid {f : FnItem}
    (paid : Spent err (Check.blockTail f.body)) :
    ¬ ByRole.Room err.span (functionSites f) 0 .resolution := by
  intro zero
  have row : ByRole.Room err.span (itemSites (.fn f)) 0 .resolution := by
    simpa [itemSites] using zero
  have site : Site (.fn f) (Check.blockTail f.body) := .formula (by simp [functions])
  obtain ⟨d,free⟩ := site.room row
  exact Nat.not_succ_le_zero 0 (free.bound (charged paid.used d))

theorem Site.apart (src : Site i x) (other : Site i y)
    (room : ByRole.Room err.span (itemSites i) 1 .resolution)
    (paid : Spent err x) (ref : Reference err.span y) : False := by
  by_cases same : x = y
  · subst y
    obtain ⟨_,one⟩ := src.room room
    exact paid.noReference one ref
  cases src with
  | model mem =>
    cases other with
    | model next => exact entriesApart room mem next paid same ref
    | formula fn => simp [functions] at fn
  | spec mem =>
    cases other with
    | spec next => exact entriesApart room mem next paid same ref
    | formula fn => simp [functions] at fn
  | @formula item f mem =>
    cases other with
    | model | spec => simp [functions] at mem
    | @formula _ g next =>
      have zero := separateAt (fun _ => ByRole.growsFunction)
        (HeaderName.inItem room mem) mem (functionPaid paid) next
        (by rintro rfl; contradiction)
      have body := ByRole.bodyRoom zero
      exact (ref.used err.unit) (Good.blockTail (.inl fun _ =>
        ⟨checkDepth-1,body.none ByRole.growsVisit⟩))

/-- Roots need not be distinct. A repeated reference to the same
declaration uses the same syntax, so separate its internal roles first. -/
theorem Root.apart (h : History g m st) (inj : BodyLimits.SpanInjective st)
    (src : Root st err.unit x) (other : Root st err.unit y) (paid : Spent err x) :
    ¬ Reference err.span y := by
  intro ref
  obtain ⟨i,left,one⟩ := src.site h
  obtain ⟨j,right,two⟩ := other.site h
  have room := ByRole.fileRoom (role := .resolution) inj (validUnit left) err.span
  by_cases same : i = j
  · subst j
    exact one.apart two (room.each (fun _ => ByRole.growsItem) i left) paid ref
  have used : ¬ ByRole.Room err.span (itemSites i) 0 .resolution := by
    intro zero
    obtain ⟨d,free⟩ := one.room zero
    exact Nat.not_succ_le_zero 0 (free.bound (charged paid.used d))
  obtain ⟨d,free⟩ := two.room (separateAt (fun _ => ByRole.growsItem) room left used right same)
  exact Nat.not_succ_le_zero 0 (free.bound (charged (ref.used err.unit) d))

/-- No lowering root at this unit can issue a direct reference at the slot. -/
def Exterior (st : St) (err : BodyLimits.Problem) : Prop :=
  ∀ i y, Root st i y → i = err.unit → ¬ Reference err.span y

theorem Spent.exterior (h : History g m st) (inj : BodyLimits.SpanInjective st)
    (src : Root st err.unit x) (paid : Spent err x) : Exterior st err := by
  intro i y other same
  subst i
  exact Root.apart h inj src other paid

theorem Exterior.free (outside : Exterior st err) (src : Root st u x)
    (part : Below x y) (hit : Direct sp y) :
    ((ordinaryName err.unit err.span).home u).named sp := by
  intro live same
  change sp = err.span at same
  exact outside _ _ src live.1 ⟨_,part,same ▸ hit⟩

end Lower

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open BodyHistory BoundOrigin.Flow.Lower

theorem BoundDispatch.exterior {g m st err} {rs : BodyLimits.RequestRoots st}
    (miss : BoundDispatch g m st err) (selected : BodyLimits.roots st = .ok rs) :
    ∃ (w : History g m st) (p : Phases w), ModelWrite p err ∧ Exterior st err := by
  obtain ⟨w,p,model,x,src,paid⟩ := miss.operand selected
  exact ⟨w,p,model,paid.exterior w (BodyLimits.roots_spanInjective selected) src⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
