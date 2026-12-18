import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleLowering

/-! F0019, #440. A charged pattern in a body leaves no occurrence
for the surrounding signature or for other declaration headers. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence
open BodyLayout.ConstantRows (separateAt)

namespace Headers
variable {k : FocusFor .pattern} {a b : Collect}
  {owner f : _root_.Surface.FnItem} {fs : List _root_.Surface.FnItem}

/-- Track the one file occurrence down to its owner. A branch which
cannot contain that function must already be disjoint. -/
private structure RoomFor (k : FocusFor .pattern) (owner : _root_.Surface.FnItem)
    (sites : Collect) (fs : List _root_.Surface.FnItem) : Prop where
  paid : ByRole.Cost k.key.span (bodySites owner) 1 .pattern
  room : k.live → ByRole.Room k.key.span sites 1 .pattern
  other : k.live → owner ∉ fs → ByRole.Room k.key.span sites 0 .pattern

private theorem RoomFor.strip (h : RoomFor k owner (a >>= fun _ => b) fs)
    (left : ByRole.Grows k.key.span a .pattern) (right : ByRole.Grows k.key.span b .pattern)
    (owns : owner ∈ fs → ByRole.Room k.key.span b 0 .pattern →
      ByRole.Room k.key.span (bodySites owner) 0 .pattern) :
    child k a ∧ RoomFor k owner b fs := by
  refine ⟨?_,h.paid,fun live => ((h.room live).split left right).2,
    fun live miss => ((h.other live miss).split left right).2⟩
  intro live
  by_cases mem : owner ∈ fs
  · have cost : ByRole.Cost k.key.span b 1 .pattern := by
      intro x y ok
      exact Nat.lt_of_not_ge fun le => Nat.not_succ_le_zero _ ((owns mem ⟨x,y,ok,le⟩).bound h.paid)
    exact ((h.room live).split left cost).1.none left
  exact ((h.other live mem).split left right).1.none left

private theorem RoomFor.fn (h : RoomFor k owner (functionSites f) [f]) : Good k f := by
  have sig := (RoomFor.strip (a := BodyLimits.Occurrence.signature f.params f.ret)
    (b := bodySites f) h ByRole.costSignature ByRole.growsVisit (by
      intro mem
      cases List.mem_singleton.mp mem
      exact id)).1
  unfold BodyLimits.Occurrence.signature at sig
  rw [loop (g := fun p => match p with | .mk _ t _ => typeSites t)
    (by intro p; cases p; rfl)] at sig
  have pair := sig.split (ByRole.growsList (by intro p; cases p; exact ByRole.growsVisit)) ByRole.growsVisit
  refine ⟨?_,pair.2.ty,fun _ => True.intro⟩
  rintro ⟨_,t,_⟩ mem
  exact child.ty (pair.1.each (by intro p; cases p; exact ByRole.growsVisit) _ mem)

private theorem RoomFor.many (h : RoomFor k owner (fs.forM functionSites) fs) : Good k fs := by
  intro g mem
  refine RoomFor.fn (owner := owner) ⟨h.paid,
    fun live => (h.room live).each (fun _ => ByRole.growsFunction) _ mem,?_⟩
  intro live other
  by_cases inside : owner ∈ fs
  · exact separateAt (fun _ => ByRole.growsFunction) (h.room live) inside
      (fun zero => Nat.not_succ_le_zero _ ((ByRole.bodyRoom zero).bound h.paid)) mem
      (fun eq => other (List.mem_singleton.mpr eq))
  exact (h.other live inside).each (fun _ => ByRole.growsFunction) _ mem

private theorem fields {es : List _root_.Surface.FieldDecl}
    (apart : child k (es.forM fun field => typeSites field.ty)) : Good k es :=
  fun _ mem => child.ty (apart.each (fun _ => ByRole.growsVisit) _ mem)

private theorem values {es : List _root_.Surface.ModelEntry}
    (apart : child k (es.forM entrySites)) : Good k es := by
  have grows : ∀ e, ByRole.Grows k.key.span (entrySites e) .pattern := by
    intro e; cases e <;> simp only [entrySites,exprSites,typeSites] <;> site_growth
  intro e mem
  have row := apart.each grows e mem
  cases e <;> first | trivial | exact child.expr row

private theorem namedType {t : _root_.Surface.TypeItem}
    (apart : child k (itemSites (.type t))) : Good k t := by
  rw [itemSites] at apart
  change Good k t.def_
  cases a : t.def_ <;> rw [a] at apart <;> try dsimp only at apart
  · trivial
  case alias => exact child.ty apart
  · intro ctor mem
    have row := apart.each (by
      intro x
      split <;> first | exact ByRole.growsPure | exact ByRole.growsList (fun _ => ByRole.growsVisit)) ctor mem
    change Good k ctor.payload
    cases z : ctor.payload <;> rw [z] at row <;> try dsimp only at row
    · trivial
    · exact fun _ mem => child.ty (row.each (fun _ => ByRole.growsVisit) _ mem)
    · exact fields row

private theorem RoomFor.item {i : _root_.Surface.Item}
    (h : RoomFor k owner (itemSites i) (functions i)) : Good k i := by
  have free : functions i = [] → child k (itemSites i) := fun empty live =>
    (h.other live (by simp [empty])).none ByRole.growsItem
  cases i <;> first | trivial | skip
  case use =>
    have src := free rfl
    rw [itemSites] at src
    intro g mem
    have row := src.each (by intro x; cases x <;> exact ByRole.growsVisit) _ mem
    cases g
    · exact child.ty row
    · trivial
  case const =>
    have src := free rfl
    rw [itemSites] at src
    exact (src.split ByRole.growsVisit (ByRole.growsOpt fun _ => ByRole.growsVisit)).1.ty
  case type => exact namedType (free rfl)
  case spec => exact values (free rfl)
  case model => exact values (free rfl)
  case fn => exact h.fn
  case struct =>
    rw [itemSites,functions,loop (g := fun f => typeSites f.ty) (by intro; rfl)] at h
    have pair := h.strip (ByRole.growsList fun _ => ByRole.growsVisit)
      (ByRole.growsList fun _ => ByRole.growsFunction) (fun mem zero =>
        ByRole.bodyRoom (zero.each (fun _ => ByRole.growsFunction) _ mem))
    exact ⟨fields pair.1,pair.2.many⟩
  case impl =>
    rw [itemSites,functions] at h
    have args := (h.strip (by site_growth) (by site_growth) (fun mem zero =>
      ByRole.bodyRoom (((zero.split (by site_growth)
        (ByRole.growsList fun _ => ByRole.growsFunction)).2).each
          (fun _ => ByRole.growsFunction) _ mem))).2
    have pair := args.strip (by site_growth) (ByRole.growsList fun _ => ByRole.growsFunction)
      (fun mem zero => ByRole.bodyRoom (zero.each (fun _ => ByRole.growsFunction) _ mem))
    exact ⟨fun _ mem => child.ty (pair.1.each (fun _ => ByRole.growsVisit) _ mem),pair.2.many⟩

end Headers

variable {c : Cx} {sp : Span}

theorem BodyCharge.file (charge : BodyCharge c.st c.unit sp)
    (inj : BodyLimits.SpanInjective c.st) (j : Nat) (lt : j < c.st.units.size) :
    Good ((site c sp).home j) c.st.units[j]!.file := by
  obtain ⟨_,f,src,paid⟩ := charge
  obtain ⟨owner,found,owns⟩ := List.mem_flatMap.mp src
  intro i mem
  apply Headers.RoomFor.item (owner := f)
  refine ⟨paid,?_,?_⟩
  · intro live
    have same : j = c.unit := live.1
    subst j
    exact (ByRole.fileRoom inj lt sp).each (fun _ => ByRole.growsItem) _ mem
  intro live miss
  have same : j = c.unit := live.1
  subst j
  exact separateAt (fun _ => ByRole.growsItem) (ByRole.fileRoom inj lt sp) found
    (fun zero => Nat.not_succ_le_zero _ ((ByRole.itemRoom zero _ owns).bound paid))
    mem (by rintro rfl; exact miss owns)

/-- Linked givens belong to the importing file. Inherited settings
also come from the resolved entry file, even after model overrides. -/
theorem BodyCharge.initial {g m} (w : History g m c.st)
    (charge : BodyCharge c.st c.unit sp) (inj : BodyLimits.SpanInjective c.st) :
    Tables (site c sp) w.source := by
  have fileOK : ∀ j < w.source.units.size,
      Good ((site c sp).home j) w.source.units[j]!.file := by
    rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
    exact charge.file inj
  have input := w.input
  generalize w.source = s at input fileOK ⊢
  unfold resolve at input
  split at input <;> try contradiction
  obtain ⟨_,_,a⟩ := bindResult input
  obtain ⟨_,_,b⟩ := bindResult a
  obtain ⟨⟨f,plain⟩,_,d⟩ := bindResult b
  obtain ⟨rm,model,e⟩ := bindResult d
  obtain ⟨us,units,last⟩ := bindResult e
  cases last
  have link := linked units
  refine ⟨Good.emptyTable,Good.emptyTable,Good.emptyTable,Good.emptyTable,Good.emptyTable,
    Good.nil,?_,Good.emptyTable,Good.emptyTable,?_⟩
  · have entry : Good ((site c sp).home 0) f := link.entry ▸ fileOK 0 link.head
    intro v mem
    obtain ⟨item,src,hit⟩ := modelEntry model v mem
    exact (show Good ((site c sp).home 0) item from entry _ src) v hit
  · intro j
    by_cases bound : j < us.size
    · refine ⟨fileOK j bound,?_⟩
      rintro ⟨u,i⟩ found
      obtain ⟨lt,mem,_⟩ := link.origin j bound u i found
      exact fileOK i lt _ mem
    change Good ((site c sp).home j) us[j]!
    rw [getElem!_neg us j bound]
    exact ⟨Good.nil,Good.none⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
