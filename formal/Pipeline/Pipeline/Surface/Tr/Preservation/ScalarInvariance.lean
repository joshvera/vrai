import Pipeline.Surface.Tr.Preservation.ScalarLayout

/-! # Experimental #249, scalar replay across AST layouts

Use equality of the *translated models* to reuse the range proof.
Source selections and recording tables may differ. The shared struct
IR is the mathematical fixture, with no claim about an export.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo
open _root_.Surface
open BlockAt (MethodSites Surround Outer)
open Pipeline (SafeC isTraceCB)
open Pipeline.Witness (clean replayNamedInvC)
open SpockIR (i64max)

namespace Sites
variable {d : Outer} {o : Nat} {p : Surround} {m : MethodSites} {outer : Span} {a : Sites} {q : Int} {src : Source} {t : TFull}

/-- Recover the complete list and error bit from preservation. This
uses injectivity of integer values, without assuming determinism. -/
private theorem unique {x y : Raw} {z} (u : Same "n" x z) (v : Same "n" y z) : x = y := by
  obtain ⟨xs,rx,tx,ex⟩ := u
  obtain ⟨ys,ry,ty,ey⟩ := v
  have eq := (List.map_inj_right (f := TypedTLA.Val.int) (by simp)).mp (tx.symm.trans ty)
  subst ys
  exact Prod.ext (rx.trans ry.symm) (ex.trans ey.symm)

theorem fixed_file {ss e} (v : Valid (d.graph (m.ownedDecl o p outer ss e)) d.selection.key src) :
    initial src = ([row "n" 0], false) ∧ src.constraint.path = ["S","allowed"] ∧
    src.invariant.path = ["S","safe"] ∧ ∀ n,
      predicate src.layout src.constraint (row "n" n) = some true ∧
      predicate src.layout src.invariant (row "n" n) = some (decide (n < 2)) := by
  obtain ⟨_,fields,i,c,inv,_⟩ := MethodSites.selection_file v
  unfold initial
  rw [i,c,inv]
  refine ⟨?_,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩
  change (match buildRecord src.layout (value src.layout true 15) []
      [(Witness.ident "n" p.label,some (.mk (.int 0) p.zero))] with
    | some (.state r) => ([r],false)
    | _ => ([],true)) = _
  unfold buildRecord
  rw [fields]
  rfl

structure PreservedFile (a : Sites) (d : Outer) (o : Nat) (p : Surround) (m : MethodSites) (outer : Span)
    (q : Int) (src : Source) (t : TFull) : Prop where
  valid : Valid (a.atFile d o p m outer q) d.selection.key src
  translated : MethodSites.CorrespondsIn (name := d.selection.key) m.extent (a.atFile d o p m outer q) src a.writes t
  named : src.constraint.path = ["S","allowed"] ∧ src.invariant.path = ["S","safe"] ∧
    t.invNames = ["safe"]
  exactModel : t.model.M = Capture.target (step q)
  lowered : Lowered q t.model.M
  reset : initial src = ([row "n" 0],false) ∧
    t.model.M.evA (fun _ => none) t.model.M.init = ([.int 0],false)
  all : ∀ n, Reading q src t.model.M n

theorem preserve_file (v : Valid (a.atFile d o p m outer q) d.selection.key src) :
    ∃ t, PreservedFile a d o p m outer q src t := by
  obtain ⟨t,c,names,model,_⟩ := accepted_file v
  obtain ⟨reset,allow,safe,preds⟩ := fixed_file (ss := a.body q) (e := a.result) v
  obtain ⟨other,u,fam⟩ := (supported q d.selection).mpr (fits_file v)
  have b := fam.link.scalar
  have eq := model.trans b.exactModel.symm
  refine ⟨t,v,c,⟨allow,safe,names⟩,model,eq.symm ▸ b.lowered,⟨reset,by rw [eq,b.typedStart]⟩,?_⟩
  intro n
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,run⟩ := c
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,prior⟩ := b.accepted
  rw [eq] at run ⊢
  obtain ⟨_,keep,inside,_,predicate,ir,raw,next,stream,out⟩ := b.all n
  exact ⟨(preds n).1,keep,inside,(preds n).2,predicate,ir,
    (unique (run n) (prior n)).trans raw,next,stream,out⟩

namespace PreservedFile
variable (h : PreservedFile a d o p m outer q src t)
include h

/-- Compare only the carrier used by evaluation, never the two front ends. -/
private theorem reference :
    ∃ s u, Family (Export.fixtureFor d.selection.key q) q s u d.selection ∧ t.model.M = u.model.M ∧
      ∀ n, successors src (row "n" n) = successors s (row "n" n) := by
  obtain ⟨s,u,f⟩ := (supported q d.selection).mpr (fits_file h.valid)
  exact ⟨s,u,f,h.exactModel.trans f.link.scalar.exactModel.symm,
    fun n => (h.all n).2.2.2.2.2.2.1.trans (f.link.scalar.all n).2.2.2.2.2.2.1.symm⟩

theorem edges {n : Int} (origin : n = 0 ∨ n = q) :
    (∀ r, admitted src (successors src (row "n" n)) r ↔ n ≤ i64max-2 ∧ r = row "n" q) ∧
    (∀ s, t.model.M.NextC (.int n) s ↔ n ≤ i64max-2 ∧ s = .int q) := by
  obtain ⟨s,u,f,eq,next⟩ := h.reference
  refine ⟨fun r => ?_,by rw [eq]; exact (f.steps origin).2.1⟩
  by_cases room : n ≤ i64max-2
  · have raw : expansion (successors s (row "n" n)) = some [row "n" q] := by
      rcases origin with rfl | rfl
      · exact f.first.1.2.2.2.2.1
      · exact f.complete.1.mpr room
    simp only [admitted,next,raw,room,true_and,Option.some.injEq,exists_eq_left',List.mem_singleton]
    exact ⟨And.left,by rintro rfl; exact ⟨rfl,(h.all q).1⟩⟩
  · obtain rfl := origin.resolve_left (by rintro rfl; exact room (by decide))
    simp [admitted,next,(f.failed room).2.1,room]

theorem source (r : Record) : sourceReach src r ↔ r = row "n" 0 ∨ r = row "n" q := by
  have init (x : Record) : admitted src (initial src) x ↔ x = row "n" 0 := by
    have start : expansion (initial src) = some [row "n" 0] := by rw [h.reset.1]; rfl
    simp only [admitted,start,Option.some.injEq,exists_eq_left',List.mem_singleton]
    exact ⟨And.left,by rintro rfl; exact ⟨rfl,(h.all 0).1⟩⟩
  constructor
  · intro reach
    induction reach with
    | init ok => exact .inl ((init _).mp ok)
    | step _ step ih =>
      rcases step with edge | rfl
      · right
        rcases ih with rfl | rfl
        · exact (((h.edges (.inl rfl)).1 _).mp edge).2
        · exact (((h.edges (.inr rfl)).1 _).mp edge).2
      · exact ih
  · have start : sourceReach src (row "n" 0) := .init ((init _).mpr rfl)
    rintro (rfl | rfl)
    · exact start
    · exact .step start (.inl (((h.edges (.inl rfl)).1 _).mpr ⟨by decide,rfl⟩))

theorem verdict :
    ((∀ r, sourceReach src r → predicate src.layout src.invariant r = some true) ↔ q < 2) ∧
    (SafeC t.model.M ↔ q < 2) ∧
    clean t.model.M [.int q,.int 0] = true ∧ isTraceCB t.model.M [.int q,.int 0] = true ∧
    replayNamedInvC t.model.M [.int q,.int 0] 0 = decide (¬ q < 2) := by
  obtain ⟨_,_,f,eq,_⟩ := h.reference
  rw [eq]
  refine ⟨⟨fun all => ?_,fun small r reach => ?_⟩,f.safe,f.replay⟩
  · have hit := all _ ((h.source _).mpr (.inr rfl))
    exact of_decide_eq_true (Option.some.inj ((h.all q).2.2.2.1.symm.trans hit))
  · rcases (h.source r).mp reach with rfl | rfl
    · exact (h.all 0).2.2.2.1
    · exact (h.all q).2.2.2.1.trans (by rw [decide_eq_true small])

theorem endpoint :
    (expansion (successors src (row "n" q)) = some [row "n" q] ↔ q ≤ i64max-2) ∧
    (¬ q ≤ i64max-2 → Failed (Export.fixtureFor d.selection.key q) q src t) ∧
    clean t.model.M [.int q,.int q,.int 0] = decide (q ≤ i64max-2) ∧
    isTraceCB t.model.M [.int q,.int q,.int 0] = decide (q ≤ i64max-2) := by
  obtain ⟨s,u,f,eq,next⟩ := h.reference
  unfold Failed
  rw [next,eq]
  exact ⟨f.complete.1,f.failed,f.extended⟩

theorem named_results :
    ((∀ s, typedReach t.model.M s → t.model.M.allOf (Pipeline.Model.env s) t.model.M.invs =
      some true) ↔ q < 2) ∧
    ((∀ s, (Export.context (Export.fixtureFor d.selection.key q)).Reach s →
      (Export.context (Export.fixtureFor d.selection.key q)).predicate 1 s = .ok true) ↔ q < 2) := by
  obtain ⟨_,_,f,eq,_⟩ := h.reference
  rw [eq]
  exact f.named.2

end PreservedFile

/-- Two independently checked inputs agree on every integer row, even
when the first initializer fails. No correspondence of their tables is needed. -/
theorem relocate_file {b : Sites} {otherFile : Outer} {otherOwner : Nat}
    {otherSites : Surround} {otherMethod : MethodSites} {otherBlock : Span} {other : Source}
    (left : Valid (a.atFile d o p m outer q) d.selection.key src)
    (right : Valid (b.atFile otherFile otherOwner otherSites otherMethod otherBlock q) otherFile.selection.key other) :
    ∃ t u, PreservedFile a d o p m outer q src t ∧
      PreservedFile b otherFile otherOwner otherSites otherMethod otherBlock q other u ∧ t.model.M = u.model.M ∧
      ∀ n, successors src (row "n" n) = successors other (row "n" n) := by
  obtain ⟨t,h⟩ := preserve_file left
  obtain ⟨u,k⟩ := preserve_file right
  refine ⟨t,u,h,k,h.exactModel.trans k.exactModel.symm,fun n => ?_⟩
  exact (h.all n).2.2.2.2.2.2.1.trans (k.all n).2.2.2.2.2.2.1.symm

/-- For a move of the outer declarations and implementation boundaries, one valid input
suffices. No second validity, selection or checker premise is needed. -/
theorem move_file_iff (v : Valid (a.atFile d o p m outer q) d.selection.key src) (d' : Outer) (o' : Nat) (region : Span) :
    (∃ t u, PreservedFile a d o p m outer q src t ∧
      PreservedFile a d' o' {p with extent := region} m outer q src u ∧ t.model.M = u.model.M) ↔
    MethodSites.FitsFile d' p o' region := by
  have iff := MethodSites.move_file (d := d) (m := m) (o := o) (p := p) (b := outer)
    (ss := a.body q) (e := a.result) v d' o' region
  constructor
  · rintro ⟨_,_,_,u,_⟩
    exact iff.mp u.valid
  · intro fit
    obtain ⟨t,h⟩ := preserve_file v
    obtain ⟨u,k⟩ := preserve_file (d := d') (o := o') (p := {p with extent := region})
      (a := a) (m := m) (outer := outer) (q := q) (iff.mpr fit)
    exact ⟨t,u,h,k,h.exactModel.trans k.exactModel.symm⟩

theorem fixed_owned {ss e} (v : Valid (m.owned o p outer ss e) "demo" src) :
    initial src = ([row "n" 0], false) ∧ src.constraint.path = ["S","allowed"] ∧
    src.invariant.path = ["S","safe"] ∧ ∀ n,
      predicate src.layout src.constraint (row "n" n) = some true ∧
      predicate src.layout src.invariant (row "n" n) = some (decide (n < 2)) :=
  fixed_file (d := .standard) (m := m) (o := o) (p := p) (outer := outer) (ss := ss) (e := e) v

structure PreservedOwned (a : Sites) (o : Nat) (p : Surround) (m : MethodSites) (outer : Span)
    (q : Int) (src : Source) (t : TFull) : Prop where
  valid : Valid (a.atOwner o p m outer q) "demo" src
  translated : MethodSites.CorrespondsIn m.extent (a.atOwner o p m outer q) src a.writes t
  named : src.constraint.path = ["S","allowed"] ∧ src.invariant.path = ["S","safe"] ∧
    t.invNames = ["safe"]
  exactModel : t.model.M = Capture.target (step q)
  lowered : Lowered q t.model.M
  reset : initial src = ([row "n" 0],false) ∧
    t.model.M.evA (fun _ => none) t.model.M.init = ([.int 0],false)
  all : ∀ n, Reading q src t.model.M n

theorem preserve_owned (v : Valid (a.atOwner o p m outer q) "demo" src) :
    ∃ t, PreservedOwned a o p m outer q src t := by
  obtain ⟨t,h⟩ := preserve_file (d := .standard) (o := o) (p := p) (m := m)
    (a := a) (outer := outer) (q := q) v
  exact ⟨t,h.valid,h.translated,h.named,h.exactModel,h.lowered,h.reset,h.all⟩

namespace PreservedOwned
variable (h : PreservedOwned a o p m outer q src t)
include h

private theorem standardFile : PreservedFile a .standard o p m outer q src t :=
  ⟨h.valid,h.translated,h.named,h.exactModel,h.lowered,h.reset,h.all⟩

theorem edges {n : Int} (origin : n = 0 ∨ n = q) :
    (∀ r, admitted src (successors src (row "n" n)) r ↔ n ≤ i64max-2 ∧ r = row "n" q) ∧
    (∀ s, t.model.M.NextC (.int n) s ↔ n ≤ i64max-2 ∧ s = .int q) :=
  h.standardFile.edges origin

theorem source (r : Record) : sourceReach src r ↔ r = row "n" 0 ∨ r = row "n" q :=
  h.standardFile.source r

theorem verdict :
    ((∀ r, sourceReach src r → predicate src.layout src.invariant r = some true) ↔ q < 2) ∧
    (SafeC t.model.M ↔ q < 2) ∧
    clean t.model.M [.int q,.int 0] = true ∧ isTraceCB t.model.M [.int q,.int 0] = true ∧
    replayNamedInvC t.model.M [.int q,.int 0] 0 = decide (¬ q < 2) :=
  h.standardFile.verdict

theorem endpoint :
    (expansion (successors src (row "n" q)) = some [row "n" q] ↔ q ≤ i64max-2) ∧
    (¬ q ≤ i64max-2 → Failed (Export.fixture q) q src t) ∧
    clean t.model.M [.int q,.int q,.int 0] = decide (q ≤ i64max-2) ∧
    isTraceCB t.model.M [.int q,.int q,.int 0] = decide (q ≤ i64max-2) :=
  h.standardFile.endpoint

theorem named_results :
    ((∀ s, typedReach t.model.M s → t.model.M.allOf (Pipeline.Model.env s) t.model.M.invs =
      some true) ↔ q < 2) ∧
    ((∀ s, (Export.context (Export.fixture q)).Reach s →
      (Export.context (Export.fixture q)).predicate 1 s = .ok true) ↔ q < 2) :=
  h.standardFile.named_results

end PreservedOwned

/-- Two independently checked inputs agree on every integer row, even
when the first initializer fails. No correspondence of their tables is needed. -/
theorem relocate_owned {b : Sites} {otherOwner : Nat}
    {otherSites : Surround} {otherMethod : MethodSites} {otherBlock : Span} {other : Source}
    (left : Valid (a.atOwner o p m outer q) "demo" src)
    (right : Valid (b.atOwner otherOwner otherSites otherMethod otherBlock q) "demo" other) :
    ∃ t u, PreservedOwned a o p m outer q src t ∧
      PreservedOwned b otherOwner otherSites otherMethod otherBlock q other u ∧ t.model.M = u.model.M ∧
      ∀ n, successors src (row "n" n) = successors other (row "n" n) := by
  obtain ⟨t,h⟩ := preserve_owned left
  obtain ⟨u,k⟩ := preserve_owned right
  refine ⟨t,u,h,k,h.exactModel.trans k.exactModel.symm,fun n => ?_⟩
  exact (h.all n).2.2.2.2.2.2.1.trans (k.all n).2.2.2.2.2.2.1.symm

/-- For a move of the enclosing declaration alone, one valid input
suffices. No second validity, selection or checker premise is needed. -/
theorem move_iff (v : Valid (a.atOwner o p m outer q) "demo" src) (o' : Nat) (region : Span) :
    (∃ t u, PreservedOwned a o p m outer q src t ∧
      PreservedOwned a o' {p with extent := region} m outer q src u ∧ t.model.M = u.model.M) ↔
    MethodSites.Fits p o' region := by
  have iff := MethodSites.move_owner (m := m) (o := o) (p := p) (b := outer)
    (ss := a.body q) (e := a.result) v o' region
  constructor
  · rintro ⟨_,_,_,u,_⟩
    exact iff.mp u.valid
  · intro fit
    obtain ⟨t,h⟩ := preserve_owned v
    obtain ⟨u,k⟩ := preserve_owned (o := o') (p := {p with extent := region})
      (a := a) (m := m) (outer := outer) (q := q) (iff.mpr fit)
    exact ⟨t,u,h,k,h.exactModel.trans k.exactModel.symm⟩

theorem fixed_in {ss e} (v : Valid (m.surrounded p outer ss e) "demo" src) :
    initial src = ([row "n" 0], false) ∧ src.constraint.path = ["S","allowed"] ∧
    src.invariant.path = ["S","safe"] ∧ ∀ n,
      predicate src.layout src.constraint (row "n" n) = some true ∧
      predicate src.layout src.invariant (row "n" n) = some (decide (n < 2)) :=
  fixed_owned (o := 42) (m := m) (p := p) (outer := outer) (ss := ss) (e := e) v

structure PreservedIn (a : Sites) (p : Surround) (m : MethodSites) (outer : Span) (q : Int) (src : Source) (t : TFull) : Prop where
  valid : Valid (a.atSites p m outer q) "demo" src
  translated : MethodSites.CorrespondsIn m.extent (a.atSites p m outer q) src a.writes t
  named : src.constraint.path = ["S","allowed"] ∧ src.invariant.path = ["S","safe"] ∧
    t.invNames = ["safe"]
  exactModel : t.model.M = Capture.target (step q)
  lowered : Lowered q t.model.M
  reset : initial src = ([row "n" 0],false) ∧
    t.model.M.evA (fun _ => none) t.model.M.init = ([.int 0],false)
  all : ∀ n, Reading q src t.model.M n

theorem preserve_in (v : Valid (a.atSites p m outer q) "demo" src) : ∃ t, PreservedIn a p m outer q src t := by
  obtain ⟨t,h⟩ := preserve_owned (o := 42) (a := a) (p := p) (m := m) (outer := outer) (q := q) v
  exact ⟨t,h.valid,h.translated,h.named,h.exactModel,h.lowered,h.reset,h.all⟩

namespace PreservedIn
variable (h : PreservedIn a p m outer q src t)
include h

private theorem at_42 : PreservedOwned a 42 p m outer q src t :=
  ⟨h.valid,h.translated,h.named,h.exactModel,h.lowered,h.reset,h.all⟩

theorem edges {n : Int} (origin : n = 0 ∨ n = q) :
    (∀ r, admitted src (successors src (row "n" n)) r ↔ n ≤ i64max-2 ∧ r = row "n" q) ∧
    (∀ s, t.model.M.NextC (.int n) s ↔ n ≤ i64max-2 ∧ s = .int q) :=
  h.at_42.edges origin

theorem source (r : Record) : sourceReach src r ↔ r = row "n" 0 ∨ r = row "n" q :=
  h.at_42.source r

theorem verdict :
    ((∀ r, sourceReach src r → predicate src.layout src.invariant r = some true) ↔ q < 2) ∧
    (SafeC t.model.M ↔ q < 2) ∧
    clean t.model.M [.int q,.int 0] = true ∧ isTraceCB t.model.M [.int q,.int 0] = true ∧
    replayNamedInvC t.model.M [.int q,.int 0] 0 = decide (¬ q < 2) :=
  h.at_42.verdict

theorem endpoint :
    (expansion (successors src (row "n" q)) = some [row "n" q] ↔ q ≤ i64max-2) ∧
    (¬ q ≤ i64max-2 → Failed (Export.fixture q) q src t) ∧
    clean t.model.M [.int q,.int q,.int 0] = decide (q ≤ i64max-2) ∧
    isTraceCB t.model.M [.int q,.int q,.int 0] = decide (q ≤ i64max-2) :=
  h.at_42.endpoint

theorem named_results :
    ((∀ s, typedReach t.model.M s → t.model.M.allOf (Pipeline.Model.env s) t.model.M.invs =
      some true) ↔ q < 2) ∧
    ((∀ s, (Export.context (Export.fixture q)).Reach s →
      (Export.context (Export.fixture q)).predicate 1 s = .ok true) ↔ q < 2) :=
  h.at_42.named_results

end PreservedIn

/-- Two independently checked inputs agree on every integer row, even
when the first initializer fails. No correspondence of their tables is needed. -/
theorem relocate_in {b : Sites} {otherSites : Surround} {otherMethod : MethodSites} {otherBlock : Span} {other : Source}
    (left : Valid (a.atSites p m outer q) "demo" src) (right : Valid (b.atSites otherSites otherMethod otherBlock q) "demo" other) :
    ∃ t u, PreservedIn a p m outer q src t ∧ PreservedIn b otherSites otherMethod otherBlock q other u ∧ t.model.M = u.model.M ∧
      ∀ n, successors src (row "n" n) = successors other (row "n" n) := by
  obtain ⟨t,h⟩ := preserve_in left
  obtain ⟨u,k⟩ := preserve_in right
  refine ⟨t,u,h,k,h.exactModel.trans k.exactModel.symm,fun n => ?_⟩
  exact (h.all n).2.2.2.2.2.2.1.trans (k.all n).2.2.2.2.2.2.1.symm

theorem fixed_method {ss e} (v : Valid (m.input outer ss e) "demo" src) :
    initial src = ([row "n" 0], false) ∧ src.constraint.path = ["S","allowed"] ∧
    src.invariant.path = ["S","safe"] ∧ ∀ n,
      predicate src.layout src.constraint (row "n" n) = some true ∧
      predicate src.layout src.invariant (row "n" n) = some (decide (n < 2)) :=
  fixed_in (p := .standard) (m := m) (outer := outer) (ss := ss) (e := e) v

structure PreservedMethod (a : Sites) (m : MethodSites) (outer : Span) (q : Int) (src : Source) (t : TFull) : Prop where
  valid : Valid (a.atMethod m outer q) "demo" src
  translated : MethodSites.CorrespondsIn m.extent (a.atMethod m outer q) src a.writes t
  named : src.constraint.path = ["S","allowed"] ∧ src.invariant.path = ["S","safe"] ∧
    t.invNames = ["safe"]
  exactModel : t.model.M = Capture.target (step q)
  lowered : Lowered q t.model.M
  reset : initial src = ([row "n" 0],false) ∧
    t.model.M.evA (fun _ => none) t.model.M.init = ([.int 0],false)
  all : ∀ n, Reading q src t.model.M n

theorem preserve_method (v : Valid (a.atMethod m outer q) "demo" src) : ∃ t, PreservedMethod a m outer q src t := by
  obtain ⟨t,h⟩ := preserve_in (p := .standard) (a := a) (m := m) (outer := outer) (q := q) v
  exact ⟨t,h.valid,h.translated,h.named,h.exactModel,h.lowered,h.reset,h.all⟩

namespace PreservedMethod
variable (h : PreservedMethod a m outer q src t)
include h

private theorem in_surround : PreservedIn a .standard m outer q src t :=
  ⟨h.valid,h.translated,h.named,h.exactModel,h.lowered,h.reset,h.all⟩

theorem edges {n : Int} (origin : n = 0 ∨ n = q) :
    (∀ r, admitted src (successors src (row "n" n)) r ↔ n ≤ i64max-2 ∧ r = row "n" q) ∧
    (∀ s, t.model.M.NextC (.int n) s ↔ n ≤ i64max-2 ∧ s = .int q) :=
  h.in_surround.edges origin

theorem source (r : Record) : sourceReach src r ↔ r = row "n" 0 ∨ r = row "n" q :=
  h.in_surround.source r

theorem verdict :
    ((∀ r, sourceReach src r → predicate src.layout src.invariant r = some true) ↔ q < 2) ∧
    (SafeC t.model.M ↔ q < 2) ∧
    clean t.model.M [.int q,.int 0] = true ∧ isTraceCB t.model.M [.int q,.int 0] = true ∧
    replayNamedInvC t.model.M [.int q,.int 0] 0 = decide (¬ q < 2) :=
  h.in_surround.verdict

theorem endpoint :
    (expansion (successors src (row "n" q)) = some [row "n" q] ↔ q ≤ i64max-2) ∧
    (¬ q ≤ i64max-2 → Failed (Export.fixture q) q src t) ∧
    clean t.model.M [.int q,.int q,.int 0] = decide (q ≤ i64max-2) ∧
    isTraceCB t.model.M [.int q,.int q,.int 0] = decide (q ≤ i64max-2) :=
  h.in_surround.endpoint

theorem named_results :
    ((∀ s, typedReach t.model.M s → t.model.M.allOf (Pipeline.Model.env s) t.model.M.invs =
      some true) ↔ q < 2) ∧
    ((∀ s, (Export.context (Export.fixture q)).Reach s →
      (Export.context (Export.fixture q)).predicate 1 s = .ok true) ↔ q < 2) :=
  h.in_surround.named_results

end PreservedMethod

/-- Two independently checked inputs agree on every integer row, even
when the first initializer fails. No correspondence of their tables is needed. -/
theorem relocate_method {b : Sites} {otherMethod : MethodSites} {otherBlock : Span} {other : Source}
    (left : Valid (a.atMethod m outer q) "demo" src) (right : Valid (b.atMethod otherMethod otherBlock q) "demo" other) :
    ∃ t u, PreservedMethod a m outer q src t ∧ PreservedMethod b otherMethod otherBlock q other u ∧ t.model.M = u.model.M ∧
      ∀ n, successors src (row "n" n) = successors other (row "n" n) := by
  obtain ⟨t,h⟩ := preserve_method left
  obtain ⟨u,k⟩ := preserve_method right
  refine ⟨t,u,h,k,h.exactModel.trans k.exactModel.symm,fun n => ?_⟩
  exact (h.all n).2.2.2.2.2.2.1.trans (k.all n).2.2.2.2.2.2.1.symm

theorem fixed_at {ss e} (v : Valid (BlockAt.input outer ss e) "demo" src) :
    initial src = ([row "n" 0], false) ∧ src.constraint.path = ["S","allowed"] ∧
    src.invariant.path = ["S","safe"] ∧ ∀ n,
      predicate src.layout src.constraint (row "n" n) = some true ∧
      predicate src.layout src.invariant (row "n" n) = some (decide (n < 2)) :=
  fixed_method (m := .standard) (outer := outer) (ss := ss) (e := e) v

structure PreservedAt (a : Sites) (outer : Span) (q : Int) (src : Source) (t : TFull) : Prop where
  valid : Valid (a.atBlock outer q) "demo" src
  translated : Corresponds (a.atBlock outer q) src a.writes t
  named : src.constraint.path = ["S","allowed"] ∧ src.invariant.path = ["S","safe"] ∧
    t.invNames = ["safe"]
  exactModel : t.model.M = Capture.target (step q)
  lowered : Lowered q t.model.M
  reset : initial src = ([row "n" 0],false) ∧
    t.model.M.evA (fun _ => none) t.model.M.init = ([.int 0],false)
  all : ∀ n, Reading q src t.model.M n

private theorem PreservedMethod.standard (h : PreservedMethod a .standard outer q src t) :
    PreservedAt a outer q src t :=
  ⟨h.valid,h.translated,h.named,h.exactModel,h.lowered,h.reset,h.all⟩

theorem preserve_at (v : Valid (a.atBlock outer q) "demo" src) : ∃ t, PreservedAt a outer q src t := by
  obtain ⟨t,h⟩ := preserve_method (m := .standard) (outer := outer) (a := a) (q := q) v
  exact ⟨t,h.standard⟩

namespace PreservedAt
variable (h : PreservedAt a outer q src t)
include h

private theorem in_method : PreservedMethod a .standard outer q src t :=
  ⟨h.valid,h.translated,h.named,h.exactModel,h.lowered,h.reset,h.all⟩

theorem edges {n : Int} (origin : n = 0 ∨ n = q) :
    (∀ r, admitted src (successors src (row "n" n)) r ↔ n ≤ i64max-2 ∧ r = row "n" q) ∧
    (∀ s, t.model.M.NextC (.int n) s ↔ n ≤ i64max-2 ∧ s = .int q) :=
  h.in_method.edges origin

theorem source (r : Record) : sourceReach src r ↔ r = row "n" 0 ∨ r = row "n" q :=
  h.in_method.source r

theorem verdict :
    ((∀ r, sourceReach src r → predicate src.layout src.invariant r = some true) ↔ q < 2) ∧
    (SafeC t.model.M ↔ q < 2) ∧
    clean t.model.M [.int q,.int 0] = true ∧ isTraceCB t.model.M [.int q,.int 0] = true ∧
    replayNamedInvC t.model.M [.int q,.int 0] 0 = decide (¬ q < 2) :=
  h.in_method.verdict

theorem endpoint :
    (expansion (successors src (row "n" q)) = some [row "n" q] ↔ q ≤ i64max-2) ∧
    (¬ q ≤ i64max-2 → Failed (Export.fixture q) q src t) ∧
    clean t.model.M [.int q,.int q,.int 0] = decide (q ≤ i64max-2) ∧
    isTraceCB t.model.M [.int q,.int q,.int 0] = decide (q ≤ i64max-2) :=
  h.in_method.endpoint

theorem named_results :
    ((∀ s, typedReach t.model.M s → t.model.M.allOf (Pipeline.Model.env s) t.model.M.invs =
      some true) ↔ q < 2) ∧
    ((∀ s, (Export.context (Export.fixture q)).Reach s →
      (Export.context (Export.fixture q)).predicate 1 s = .ok true) ↔ q < 2) :=
  h.in_method.named_results

end PreservedAt

theorem relocate_at {b : Sites} {otherBlock : Span} {other : Source}
    (left : Valid (a.atBlock outer q) "demo" src) (right : Valid (b.atBlock otherBlock q) "demo" other) :
    ∃ t u, PreservedAt a outer q src t ∧ PreservedAt b otherBlock q other u ∧ t.model.M = u.model.M ∧
      ∀ n, successors src (row "n" n) = successors other (row "n" n) := by
  obtain ⟨t,u,h,k,eq,raw⟩ := relocate_method (m := .standard) (otherMethod := .standard)
    (outer := outer) (otherBlock := otherBlock) (a := a) (b := b) (q := q) left right
  exact ⟨t,u,h.standard,k.standard,eq,raw⟩

/- The original fixed-block statements specialize the same proof. -/
structure Preserved (a : Sites) (q : Int) (src : Source) (t : TFull) (req : InputFile := .demo) : Prop where
  valid : Valid (a.input q req) req.key src
  translated : Corresponds (name := req.key) (a.input q req) src a.writes t
  named : src.constraint.path = ["S","allowed"] ∧ src.invariant.path = ["S","safe"] ∧
    t.invNames = ["safe"]
  exactModel : t.model.M = Capture.target (step q)
  lowered : Lowered q t.model.M
  reset : initial src = ([row "n" 0],false) ∧
    t.model.M.evA (fun _ => none) t.model.M.init = ([.int 0],false)
  all : ∀ n, Reading q src t.model.M n

theorem preserve {req : InputFile} (v : Valid (a.input q req) req.key src) : ∃ t, Preserved a q src t req := by
  obtain ⟨t,h⟩ := preserve_file (d := { Outer.standard with selection := req }) (o := 42)
    (p := .standard) (m := .standard) (outer := ⟨112,233⟩) (a := a) (q := q) v
  exact ⟨t,v,h.translated,h.named,h.exactModel,h.lowered,h.reset,h.all⟩

namespace Preserved
variable {req : InputFile} (h : Preserved a q src t req)
include h

private theorem at_standard :
    PreservedFile a { Outer.standard with selection := req } 42 .standard .standard ⟨112,233⟩ q src t :=
  ⟨h.valid,h.translated,h.named,h.exactModel,h.lowered,h.reset,h.all⟩

theorem edges {n : Int} (origin : n = 0 ∨ n = q) :
    (∀ r, admitted src (successors src (row "n" n)) r ↔ n ≤ i64max-2 ∧ r = row "n" q) ∧
    (∀ s, t.model.M.NextC (.int n) s ↔ n ≤ i64max-2 ∧ s = .int q) :=
  h.at_standard.edges origin

theorem source (r : Record) : sourceReach src r ↔ r = row "n" 0 ∨ r = row "n" q :=
  h.at_standard.source r

theorem verdict :
    ((∀ r, sourceReach src r → predicate src.layout src.invariant r = some true) ↔ q < 2) ∧
    (SafeC t.model.M ↔ q < 2) ∧
    clean t.model.M [.int q,.int 0] = true ∧ isTraceCB t.model.M [.int q,.int 0] = true ∧
    replayNamedInvC t.model.M [.int q,.int 0] 0 = decide (¬ q < 2) :=
  h.at_standard.verdict

theorem endpoint :
    (expansion (successors src (row "n" q)) = some [row "n" q] ↔ q ≤ i64max-2) ∧
    (¬ q ≤ i64max-2 → Failed (Export.fixtureFor req.key q) q src t) ∧
    clean t.model.M [.int q,.int q,.int 0] = decide (q ≤ i64max-2) ∧
    isTraceCB t.model.M [.int q,.int q,.int 0] = decide (q ≤ i64max-2) :=
  h.at_standard.endpoint

theorem named_results :
    ((∀ s, typedReach t.model.M s → t.model.M.allOf (Pipeline.Model.env s) t.model.M.invs =
      some true) ↔ q < 2) ∧
    ((∀ s, (Export.context (Export.fixtureFor req.key q)).Reach s →
      (Export.context (Export.fixtureFor req.key q)).predicate 1 s = .ok true) ↔ q < 2) :=
  h.at_standard.named_results

end Preserved

theorem relocate {req another : InputFile} {b : Sites} {other : Source}
    (left : Valid (a.input q req) req.key src) (right : Valid (b.input q another) another.key other) :
    ∃ t u, Preserved a q src t req ∧ Preserved b q other u another ∧ t.model.M = u.model.M ∧
      ∀ n, successors src (row "n" n) = successors other (row "n" n) := by
  obtain ⟨t,h⟩ := preserve left
  obtain ⟨u,k⟩ := preserve right
  refine ⟨t,u,h,k,h.exactModel.trans k.exactModel.symm,fun n => ?_⟩
  exact (h.all n).2.2.2.2.2.2.1.trans (k.all n).2.2.2.2.2.2.1.symm

def original : Sites :=
  ⟨⟨118,143⟩,122,⟨128,132⟩,133,⟨128,134⟩,⟨137,138⟩,⟨128,138⟩,⟨141,142⟩,
    ⟨128,142⟩,⟨145,155⟩,149,⟨153,154⟩,⟨168,178⟩,168,172,175⟩

/-- Adjacent let statements, room for a wider literal, and the last
permitted return endpoint. These positions describe a synthetic tree. -/
def moved : Sites :=
  ⟨⟨114,151⟩,119,⟨126,130⟩,132,⟨126,134⟩,⟨139,140⟩,⟨126,140⟩,⟨148,149⟩,
    ⟨126,149⟩,⟨151,186⟩,156,⟨163,183⟩,⟨206,232⟩,206,214,225⟩

theorem layouts (q : Int) :
    original.input q = request q ∧ moved.input q ≠ request q ∧
    wellFormed (original.input q) ∧ wellFormed (moved.input q) ∧
    ((∃ src, Valid (moved.input q) "demo" src) ↔ i64 q = true) := by
  have wf : wellFormed (moved.input q) = wellFormed (moved.input 0) := rfl
  have ok : wellFormed (moved.input q) := wf.trans (by decide +kernel)
  refine ⟨rfl,fun eq => ?_,?_,ok,(valid_iff moved q).trans (and_iff_right ok)⟩
  · cases eq
  · change wellFormed (request 0)
    decide +kernel

theorem invalid (q : Int) :
    bounded (({moved with second := ⟨150,186⟩} : Sites).input q) "demo" = none ∧
    bounded (({moved with record := ⟨206,233⟩} : Sites).input q) "demo" = none := by
  have bad (b : Sites) (fail : wellFormed (b.input 0) = false) :
      bounded (b.input q) "demo" = none := by
    have wf : wellFormed (b.input q) = wellFormed (b.input 0) := rfl
    unfold bounded
    cases read (b.input q) "demo" <;> simp [wf,fail,Option.filter]
  exact ⟨bad _ (by decide +kernel),bad _ (by decide +kernel)⟩

/-- Both boundaries are tight in the first tree. In the second,
the block meets the signature and ends at the method boundary. -/
theorem blocks (q : Int) :
    original.atBlock ⟨118,179⟩ q ≠ moved.atBlock ⟨111,233⟩ q ∧
    ((∃ src, Valid (original.atBlock ⟨118,179⟩ q) "demo" src) ↔ i64 q = true) ∧
    ((∃ src, Valid (moved.atBlock ⟨111,233⟩ q) "demo" src) ↔ i64 q = true) := by
  have first : wellFormed (original.atBlock ⟨118,179⟩ q) := by
    change wellFormed (original.atBlock ⟨118,179⟩ 0)
    decide +kernel
  have second : wellFormed (moved.atBlock ⟨111,233⟩ q) := by
    change wellFormed (moved.atBlock ⟨111,233⟩ 0)
    decide +kernel
  exact ⟨(fun eq => by cases eq),(valid_at _ _ _).trans (and_iff_right first),
    (valid_at _ _ _).trans (and_iff_right second)⟩

theorem neighbors (q : Int) :
    bounded (original.atBlock ⟨119,179⟩ q) "demo" = none ∧
    bounded (original.atBlock ⟨118,178⟩ q) "demo" = none ∧
    bounded (moved.atBlock ⟨110,233⟩ q) "demo" = none ∧
    bounded (moved.atBlock ⟨111,234⟩ q) "demo" = none := by
  have bad (a : Sites) (b : Span) (fail : wellFormed (a.atBlock b 0) = false) :
      bounded (a.atBlock b q) "demo" = none := by
    have wf : wellFormed (a.atBlock b q) = wellFormed (a.atBlock b 0) := rfl
    unfold bounded
    cases read (a.atBlock b q) "demo" <;> simp [wf,fail,Option.filter]
  exact ⟨bad _ _ (by decide +kernel),bad _ _ (by decide +kernel),
    bad _ _ (by decide +kernel),bad _ _ (by decide +kernel)⟩

/-- Synthetic AST positions. The wide method meets both neighboring
methods and its return reads x beyond the former method endpoint. -/
def wide : MethodSites := ⟨⟨84,238⟩,84,88,92⟩
def tight : MethodSites := ⟨⟨109,179⟩,109,113,117⟩
def beyond : Sites := {moved with record := ⟨206,237⟩, useAt := 235}

theorem methods (q : Int) :
    ¬ Syntax.Inside MethodSites.standard.extent beyond.readSpan ∧
    ((∃ src, Valid (beyond.atMethod wide ⟨93,238⟩ q) "demo" src) ↔ i64 q = true) ∧
    ((∃ src, Valid (original.atMethod tight ⟨118,179⟩ q) "demo" src) ↔ i64 q = true) := by
  have first : wellFormed (beyond.atMethod wide ⟨93,238⟩ q) := by
    change wellFormed (beyond.atMethod wide ⟨93,238⟩ 0)
    decide +kernel
  have second : wellFormed (original.atMethod tight ⟨118,179⟩ q) := by
    change wellFormed (original.atMethod tight ⟨118,179⟩ 0)
    decide +kernel
  exact ⟨by unfold Syntax.Inside; decide,
    (valid_method _ _ _ _).trans (and_iff_right first),
    (valid_method _ _ _ _).trans (and_iff_right second)⟩

/-- Move each adjacent boundary one byte across its neighbor. -/
theorem method_neighbors (q : Int) :
    bounded (beyond.atMethod {wide with extent := ⟨83,238⟩} ⟨93,238⟩ q) "demo" = none ∧
    bounded (beyond.atMethod {wide with extent := ⟨84,239⟩} ⟨93,238⟩ q) "demo" = none ∧
    bounded (beyond.atMethod {wide with name := 83} ⟨93,238⟩ q) "demo" = none ∧
    bounded (beyond.atMethod {wide with receiver := 87} ⟨93,238⟩ q) "demo" = none ∧
    bounded (beyond.atMethod {wide with result := 91} ⟨93,238⟩ q) "demo" = none ∧
    bounded (beyond.atMethod {wide with result := 93} ⟨93,238⟩ q) "demo" = none ∧
    bounded (beyond.atMethod {wide with extent := ⟨84,237⟩} ⟨93,238⟩ q) "demo" = none := by
  have bad (m : MethodSites) (fail : wellFormed (beyond.atMethod m ⟨93,238⟩ 0) = false) :
      bounded (beyond.atMethod m ⟨93,238⟩ q) "demo" = none := by
    have wf : wellFormed (beyond.atMethod m ⟨93,238⟩ q) = false := fail
    unfold bounded
    cases read (beyond.atMethod m ⟨93,238⟩ q) "demo" <;> simp [wf,Option.filter]
  refine ⟨bad _ ?_,bad _ ?_,bad _ ?_,bad _ ?_,bad _ ?_,bad _ ?_,bad _ ?_⟩ <;> decide +kernel

/-- Synthetic layouts. All four methods touch their neighbors. In the
first the step crosses both former bounds, in the second even the last
predicate ends before the former constraint. -/
def spread : Surround :=
  ⟨⟨36,315⟩,⟨43,64⟩,44,50,⟨51,64⟩,⟨52,63⟩,52,56,⟨60,61⟩,
   ⟨⟨250,276⟩,250,257,261,⟨265,276⟩⟩,⟨267,271⟩,
   ⟨⟨276,315⟩,276,280,284,⟨288,315⟩⟩,⟨289,293⟩,294,⟨289,295⟩,⟨301,302⟩,⟨289,302⟩⟩

def packed : Surround :=
  ⟨⟨40,236⟩,⟨75,109⟩,76,83,⟨84,109⟩,⟨85,108⟩,86,91,⟨100,101⟩,
   ⟨⟨179,202⟩,179,186,190,⟨194,202⟩⟩,⟨195,199⟩,
   ⟨⟨202,236⟩,202,206,210,⟨214,236⟩⟩,⟨215,219⟩,220,⟨215,221⟩,⟨224,225⟩,⟨215,225⟩⟩

def across : MethodSites := ⟨⟨64,250⟩,64,68,72⟩
def outside : Sites := {moved with record := ⟨231,249⟩, owner := 232, label := 238, useAt := 247}

theorem surroundings (q : Int) :
    across.extent.lo < 84 ∧ 238 < outside.readSpan.lo ∧ packed.invariant.extent.hi < 238 ∧
    ((∃ src, Valid (outside.atSites spread across ⟨73,250⟩ q) "demo" src) ↔ i64 q = true) ∧
    ((∃ src, Valid (original.atSites packed tight ⟨118,179⟩ q) "demo" src) ↔ i64 q = true) := by
  have first : wellFormed (outside.atSites spread across ⟨73,250⟩ q) := by
    change wellFormed (outside.atSites spread across ⟨73,250⟩ 0)
    decide +kernel
  have second : wellFormed (original.atSites packed tight ⟨118,179⟩ q) := by
    change wellFormed (original.atSites packed tight ⟨118,179⟩ 0)
    decide +kernel
  exact ⟨by decide,by decide,by decide,
    (valid_in _ _ _ _ _).trans (and_iff_right first),
    (valid_in _ _ _ _ _).trans (and_iff_right second)⟩

/-- Overlap the file neighbors, then adjacent methods, then individual
operands in the reset or comparison. All fail for every literal. -/
theorem surrounding_neighbors (q : Int) :
    bounded (outside.atSites {spread with extent := ⟨35,315⟩} across ⟨73,250⟩ q) "demo" = none ∧
    bounded (outside.atSites {spread with extent := ⟨36,316⟩} across ⟨73,250⟩ q) "demo" = none ∧
    bounded (outside.atSites {spread with init := ⟨43,65⟩} across ⟨73,250⟩ q) "demo" = none ∧
    bounded (outside.atSites {spread with constraint.extent := ⟨249,276⟩} across ⟨73,250⟩ q) "demo" = none ∧
    bounded (outside.atSites {spread with constraint.extent := ⟨250,277⟩} across ⟨73,250⟩ q) "demo" = none ∧
    bounded (outside.atSites {spread with zero := ⟨56,57⟩} across ⟨73,250⟩ q) "demo" = none ∧
    bounded (outside.atSites {spread with two := ⟨294,295⟩} across ⟨73,250⟩ q) "demo" = none ∧
    bounded (outside.atSites {spread with invariant.block := ⟨288,302⟩} across ⟨73,250⟩ q) "demo" = none := by
  have bad (p : Surround) (fail : wellFormed (outside.atSites p across ⟨73,250⟩ 0) = false) :
      bounded (outside.atSites p across ⟨73,250⟩ q) "demo" = none := by
    have wf : wellFormed (outside.atSites p across ⟨73,250⟩ q) = false := fail
    unfold bounded
    cases read (outside.atSites p across ⟨73,250⟩ q) "demo" <;> simp [wf,Option.filter]
  refine ⟨bad _ ?_,bad _ ?_,bad _ ?_,bad _ ?_,bad _ ?_,bad _ ?_,bad _ ?_,bad _ ?_⟩ <;> decide +kernel

/-- One layout permits seven positions. In the second, only byte 74
fits. The original owner location would be outside the implementation. -/
theorem owner_windows (q : Int) (o : Nat) :
    ((∃ src, Valid (outside.atOwner o spread across ⟨73,250⟩ q) "demo" src) ↔
      i64 q = true ∧ 36 ≤ o ∧ o ≤ 42) ∧
    ((∃ src, Valid (original.atOwner o {packed with extent := ⟨74,236⟩} tight ⟨118,179⟩ q) "demo" src) ↔
      i64 q = true ∧ o = 74) := by
  obtain ⟨_,_,_,one,two⟩ := surroundings 0
  obtain ⟨_,_,wf,_⟩ := one.mpr (by decide)
  obtain ⟨_,_,wf',_⟩ := two.mpr (by decide)
  have wideOk : wellFormed (outside.atOwner 42 spread across ⟨73,250⟩ 0) := wf
  have smallOk : wellFormed (original.atOwner 42 packed tight ⟨118,179⟩ 0) := wf'
  refine ⟨(owner_window wideOk o spread.extent q).trans ?_,
    (owner_window smallOk o ⟨74,236⟩ q).trans ?_⟩ <;>
    simp [MethodSites.Fits,spread,packed] <;> omega
/-- Both layouts touch the implementation on both sides. In the
first the implementation extends past both original neighbors. -/
def extended : Outer :=
  ⟨.demo,⟨0,6⟩,0,1,⟨1,2⟩,5,⟨5,6⟩,⟨6,14⟩,6,⟨7,14⟩,7,8,
   ⟨340,390⟩,340,⟨348,⟨352,353,⟨352,358⟩⟩,⟨348,358⟩⟩,⟨358,⟨362,363,⟨362,367⟩⟩,⟨358,367⟩⟩,
   ⟨390,510⟩,390,394,⟨394,402⟩,⟨402,⟨414,415,⟨414,422⟩⟩,⟨402,424⟩⟩,⟨413,423⟩,
   ⟨424,⟨435,436,⟨435,440⟩⟩,⟨424,441⟩⟩,⟨434,441⟩,441,⟨449,453⟩,⟨441,453⟩⟩

def compressed : Outer :=
  ⟨.demo,⟨4,31⟩,8,14,⟨13,19⟩,22,⟨22,30⟩,⟨35,74⟩,47,⟨58,70⟩,60,66,
   ⟨236,280⟩,237,⟨247,⟨252,255,⟨252,260⟩⟩,⟨247,261⟩⟩,⟨261,⟨266,269,⟨266,273⟩⟩,⟨261,275⟩⟩,
   ⟨280,380⟩,282,287,⟨286,295⟩,⟨296,⟨310,312,⟨310,319⟩⟩,⟨296,321⟩⟩,⟨308,320⟩,
   ⟨322,⟨334,336,⟨334,340⟩⟩,⟨322,342⟩⟩,⟨333,341⟩,345,⟨356,360⟩,⟨345,361⟩⟩

theorem file_windows (q : Int) (o : Nat) :
    ((∃ src, Valid (outside.atFile extended o {spread with extent := ⟨14,340⟩} across ⟨73,250⟩ q) "demo" src) ↔
      i64 q = true ∧ 14 ≤ o ∧ o ≤ 42) ∧
    ((∃ src, Valid (original.atFile compressed o {packed with extent := ⟨74,236⟩} tight ⟨118,179⟩ q) "demo" src) ↔
      i64 q = true ∧ o = 74) := by
  obtain ⟨_,_,_,one,two⟩ := surroundings 0
  obtain ⟨_,_,wf,_⟩ := one.mpr (by decide)
  obtain ⟨_,_,wf',_⟩ := two.mpr (by decide)
  have wideOk : wellFormed (outside.atFile .standard 42 spread across ⟨73,250⟩ 0) := wf
  have smallOk : wellFormed (original.atFile .standard 42 packed tight ⟨118,179⟩ 0) := wf'
  have left : extended.placed := by decide +kernel
  have right : compressed.placed := by decide +kernel
  refine ⟨(file_window wideOk extended o ⟨14,340⟩ q).trans ?_,
    (file_window smallOk compressed o ⟨74,236⟩ q).trans ?_⟩ <;>
    simp only [MethodSites.FitsFile,left,right,true_and] <;>
    simp [extended,compressed,spread,packed] <;> omega

/-- A one-byte overlap on either side breaks the file even when the
four outer items still pass their own structural checks. -/
theorem file_neighbors (q : Int) :
    let l := {extended with structSpan := ⟨6,15⟩}
    let r := {extended with specSpan := ⟨339,390⟩}
    l.placed ∧ r.placed ∧
    ∀ d ∈ [l,r], ¬∃ src, Valid (outside.atFile d 14 {spread with extent := ⟨14,340⟩}
      across ⟨73,250⟩ q) d.selection.key src := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  rintro d hd ⟨src,v⟩
  obtain ⟨_,_,before,after⟩ := (d.separate _).mp v.2.1
  change d.structSpan.hi ≤ 14 at before
  change 340 ≤ d.specSpan.lo at after
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  · exact absurd before (by decide)
  · exact absurd after (by decide)

end Sites
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo
