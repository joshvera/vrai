import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleProbe
import Pipeline.Surface.Tr.Whole.Records.BodyCollectionSlots
import Pipeline.Surface.Tr.Whole.Records.BodySlotFile
import Pipeline.Surface.Tr.Whole.Records.BodyLetSlot

/-! F0019, #440. Recover sibling and parent separation from the
pattern-role budget of the source occurrence walk. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open BodyLimits.Occurrence
open BodyHistory.Slots

variable {α : Type} {sp : Span} {walk : α → Collect} {site : α → Span}
  {items : List α} {d : Nat}

private theorem addCost (s : Span) : ByRole.Cost s (add .pattern s) 1 .pattern := by
  intro x y run
  cases run
  simp [ByRole.pin]

theorem patternCost (q : _root_.Surface.Pattern) :
    ByRole.Cost q.sp (visit d (.pat q)) 1 .pattern := by
  cases d with
  | zero => intro x y run; rw [visit] at run; contradiction
  | succ d =>
    obtain ⟨kind,s⟩ := q
    rw [visit.eq_def]
    dsimp only
    apply ByRole.Cost.seq (j := 0) (addCost s)
    cases kind <;> dsimp only <;> grow_keys

/-- The scanner charges this role whenever it finishes the pattern.
Using every depth lets a parent spend the charge at its own child depth. -/
def Charged (sp : Span) (p : _root_.Surface.Pattern) : Prop :=
  ∀ n, ByRole.Cost sp (visit n (.pat p)) 1 .pattern

theorem chargeAt {x : α} (mem : x ∈ items)
    (grow : ∀ y, ByRole.Grows sp (walk y) .pattern)
    (cost : ByRole.Cost sp (walk x) 1 .pattern) :
    ByRole.Cost sp (items.forM walk) 1 .pattern := by
  obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp mem
  exact (BodyLayout.Operand.focusByRole List.perm_middle grow cost).1

private theorem absent (cost : ∀ x, ByRole.Cost (site x) (walk x) 1 .pattern)
    (grow : ∀ s x, ByRole.Grows s (walk x) .pattern)
    (zero : ByRole.Room sp (items.forM walk) 0 .pattern) :
    sp ∉ items.map site := by
  intro mem
  obtain ⟨x,src,rfl⟩ := List.mem_map.mp mem
  exact Nat.not_succ_le_zero 0 ((zero.each (grow _) x src).bound (cost x))

private theorem rootsDistinct (cost : ∀ x, ByRole.Cost (site x) (walk x) 1 .pattern)
    (grow : ∀ s x, ByRole.Grows s (walk x) .pattern)
    (room : ∀ s, ByRole.Room s (items.forM walk) 1 .pattern) :
    (items.map site).Nodup := by
  induction items with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons]
    have split (s : Span) : ByRole.Room s (walk x >>= fun _ => xs.forM walk) 1 .pattern := room s
    exact ⟨absent cost grow ((split _).split (cost x) (ByRole.growsList (grow _))).2,
      ih (fun s => ((split s).split (grow s x) (ByRole.growsList (grow s))).2)⟩

theorem parentDistinct (cost : ∀ x, ByRole.Cost (site x) (walk x) 1 .pattern)
    (grow : ∀ s x, ByRole.Grows s (walk x) .pattern)
    (room : ∀ s, ByRole.Room s (add .pattern sp >>= fun _ => items.forM walk) 1 .pattern) :
    (sp :: items.map site).Nodup := by
  rw [List.nodup_cons]
  exact ⟨absent cost grow ((room sp).split (addCost sp) (ByRole.growsList (grow sp))).2,
    rootsDistinct cost grow (fun s =>
      ((room s).split ByRole.growsAdd (ByRole.growsList (grow s))).2)⟩

variable {ps : List _root_.Surface.Pattern} {us : List Check.Ty}
  {p : _root_.Surface.Path} {fs : List Check.Field} {xs : Named}

private theorem zipSubset : (probes (ps.zip us)).Sublist (ps.map (·.sp)) := by
  induction ps generalizing us with
  | nil => exact .slnil
  | cons q ps ih =>
    cases us with
    | nil => simp [probes]
    | cons t us =>
      obtain ⟨kind,s⟩ := q
      cases kind <;> first
        | exact List.Sublist.cons_cons s (ih (us := us))
        | exact List.Sublist.cons s (ih (us := us))

theorem positionalCharge {s : Span} (mem : s ∈ sp :: probes (ps.zip us)) :
    Charged s (.mk (.positional p ps) sp) := by
  rcases List.mem_cons.mp mem with rfl | probe
  · exact fun _ => patternCost _
  obtain ⟨q,member,rfl⟩ := List.mem_map.mp (zipSubset.subset probe)
  intro depth
  cases depth with
  | zero => intro x y run; rw [visit] at run; contradiction
  | succ n =>
    rw [visit.eq_def]
    change ByRole.Cost q.sp
      (add .pattern sp >>= fun _ => ps.forM (fun r => visit n (.pat r))) 1 .pattern
    exact ByRole.Cost.seq (i:=0) (j:=1) ByRole.growsAdd
      (chargeAt member (fun _ => ByRole.growsVisit) (patternCost q))

theorem positionalDistinct
    (room : ∀ s, ByRole.Room s (visit (d+1) (.pat (.mk (.positional p ps) sp))) 1 .pattern) :
    (sp :: probes (ps.zip us)).Nodup := by
  have atFields (s : Span) :
      ByRole.Room s (add .pattern sp >>= fun _ => ps.forM (fun q => visit d (.pat q))) 1 .pattern := by
    specialize room s
    rw [visit.eq_def] at room
    exact room
  have all := parentDistinct (site := fun q : _root_.Surface.Pattern => q.sp)
    (walk := fun q => visit d (.pat q)) patternCost (fun _ _ => ByRole.growsVisit) atFields
  exact all.sublist (.cons_cons sp zipSubset)

theorem tupleDistinct
    (room : ∀ s, ByRole.Room s (visit (d+1) (.pat (.mk (.tuple ps) sp))) 1 .pattern) :
    (probes (ps.zip us)).Nodup := by
  have atFields (s : Span) :
      ByRole.Room s (add .pattern sp >>= fun _ => ps.forM (fun q => visit d (.pat q))) 1 .pattern := by
    specialize room s
    rw [visit.eq_def] at room
    exact room
  have all := parentDistinct (site := fun q : _root_.Surface.Pattern => q.sp)
    (walk := fun q => visit d (.pat q)) patternCost (fun _ _ => ByRole.growsVisit) atFields
  exact all.tail.sublist zipSubset

private def fieldRoot (row : Ident × Option _root_.Surface.Pattern) :=
  (shorthand row.1 row.2).sp

private def fieldWalk (d : Nat) : Ident × Option _root_.Surface.Pattern → Collect
  | (_,some q) => visit d (.pat q)
  | (x,none) => add .pattern x.span

private theorem namedSubset :
    (probes (namedSites fs xs)).Sublist (xs.map fieldRoot) := by
  induction xs with
  | nil => exact .slnil
  | cons pair xs ih =>
    obtain ⟨x,o⟩ := pair
    cases hit : fs.find? (·.name == x.text) with
    | none =>
      have skip : namedSites fs ((x,o)::xs) = namedSites fs xs := by simp [namedSites,hit]
      rw [skip,List.map_cons]
      exact .cons _ ih
    | some f =>
      have use : namedSites fs ((x,o)::xs) = (shorthand x o,f.ty) :: namedSites fs xs := by
        simp [namedSites,hit]
      rw [use,List.map_cons]
      unfold fieldRoot
      dsimp only
      obtain ⟨kind,s⟩ := shorthand x o
      cases kind <;> first | exact List.Sublist.cons_cons s ih | exact List.Sublist.cons s ih

private theorem fieldCost (row) : ByRole.Cost (fieldRoot row) (fieldWalk d row) 1 .pattern := by
  obtain ⟨x,_|q⟩ := row
  · exact addCost x.span
  · exact patternCost q

private theorem fieldGrow (s : Span) (row) : ByRole.Grows s (fieldWalk d row) .pattern := by
  obtain ⟨x,_|q⟩ := row
  · exact ByRole.growsAdd
  · exact ByRole.growsVisit

private theorem namedWalk {other : Bool} :
    visit (d+1) (.pat (.mk (.named p xs other) sp)) =
      (add .pattern sp >>= fun _ => xs.forM (fieldWalk d)) := by
  rw [visit.eq_def]
  dsimp only
  rw [loop (g := fieldWalk d) (by rintro ⟨x,_|q⟩ <;> rfl)]
  rw [show (xs.forM (fieldWalk d) >>= fun _ => pure ()) = xs.forM (fieldWalk d) from bind_pure _]

private theorem shorthandWalk (x : Ident) :
    visit (d+1) (.pat (shorthand x none)) = add .pattern x.span := by
  change visit (d+1) (.pat (.mk (.path ⟨[x],x.span⟩) x.span)) = _
  rw [visit.eq_def]
  exact show (add .pattern x.span >>= fun _ => pure ()) = _ from bind_pure _

theorem namedChildCharge {q : _root_.Surface.Pattern} {s : Span} {other : Bool}
    (mem : q ∈ xs.map (fun row => shorthand row.1 row.2)) (cost : Charged s q) :
    Charged s (.mk (.named p xs other) sp) := by
  obtain ⟨row,member,rfl⟩ := List.mem_map.mp mem
  intro depth
  cases depth with
  | zero => intro x y run; rw [visit] at run; contradiction
  | succ n =>
    rw [namedWalk]
    apply ByRole.Cost.seq (i := 0) (j := 1) ByRole.growsAdd
    apply chargeAt member (fieldGrow _)
    obtain ⟨x,_|q⟩ := row
    · have h : ByRole.Cost s (visit (0+1) (.pat (shorthand x none))) 1 .pattern := cost 1
      rw [shorthandWalk] at h
      exact h
    · exact cost n

theorem namedChildRoom {other : Bool} {s : Span}
    (room : ByRole.Room sp (visit (d+2) (.pat (.mk (.named p xs other) s))) 1 .pattern) :
    ByRole.Room sp (add .pattern s >>= fun _ =>
      (xs.map (fun row => shorthand row.1 row.2)).forM (fun q => visit (d+1) (.pat q))) 1 .pattern := by
  rw [namedWalk] at room
  have same (ys : Named) : (ys.map (fun row => shorthand row.1 row.2)).forM
      (fun q => visit (d+1) (.pat q)) = ys.forM (fieldWalk (d+1)) := by
    induction ys with
    | nil => rfl
    | cons pair ys ih =>
      obtain ⟨x,o⟩ := pair
      change (visit (d+1) (.pat (shorthand x o)) >>= fun _ =>
        (ys.map (fun row => shorthand row.1 row.2)).forM (fun q => visit (d+1) (.pat q))) =
        (fieldWalk (d+1) (x,o) >>= fun _ => ys.forM (fieldWalk (d+1)))
      rw [ih]
      cases o with
      | none => rw [shorthandWalk]; rfl
      | some q => rfl
  rw [same]
  exact room

/-- At the minimum occurrence depth only shorthand fields fit. The
scanner emits their roles directly, without a recursive visit. -/
theorem namedZero {other : Bool} {s : Span}
    (room : ByRole.Room sp (visit 1 (.pat (.mk (.named p xs other) s))) 1 .pattern) :
    ∀ row ∈ xs, row.2 = none := by
  rw [namedWalk] at room
  have rows := (room.split ByRole.growsAdd (ByRole.growsList (fieldGrow _))).2
  rintro ⟨x,_|q⟩ mem
  · rfl
  obtain ⟨_,_,bad,_⟩ := rows.each (fieldGrow _) (x,some q) mem
  change (visit 0 (.pat q)).run _ = _ at bad
  rw [visit] at bad
  contradiction

theorem raiseNamedRoom {other : Bool} {s : Span}
    (short : ∀ row ∈ xs, row.2 = none)
    (room : ByRole.Room sp (visit 1 (.pat (.mk (.named p xs other) s))) 1 .pattern) :
    ByRole.Room sp (visit 2 (.pat (.mk (.named p xs other) s))) 1 .pattern := by
  rw [namedWalk] at room ⊢
  have same (ys : Named) (h : ∀ row ∈ ys, row.2 = none) :
      ys.forM (fieldWalk 1) = ys.forM (fieldWalk 0) := by
    induction ys with
    | nil => rfl
    | cons pair ys ih =>
      obtain ⟨x,o⟩ := pair
      have empty : o = none := h _ (.head _)
      subst o
      change (add .pattern x.span >>= fun _ => ys.forM (fieldWalk 1)) =
        (add .pattern x.span >>= fun _ => ys.forM (fieldWalk 0))
      rw [ih (fun r mem => h r (.tail _ mem))]
  rw [same xs short]
  exact room

theorem namedCharge {s : Span} {other : Bool} (mem : s ∈ sp :: probes (namedSites fs xs)) :
    Charged s (.mk (.named p xs other) sp) := by
  rcases List.mem_cons.mp mem with rfl | probe
  · exact fun _ => patternCost _
  obtain ⟨row,member,rfl⟩ := List.mem_map.mp (namedSubset.subset probe)
  intro depth
  cases depth with
  | zero => intro x y run; rw [visit] at run; contradiction
  | succ n =>
    rw [namedWalk]
    exact ByRole.Cost.seq (i:=0) (j:=1) ByRole.growsAdd
      (chargeAt member (fieldGrow _) (fieldCost row))

theorem namedDistinct {other : Bool}
    (room : ∀ s, ByRole.Room s (visit (d+1) (.pat (.mk (.named p xs other) sp))) 1 .pattern) :
    (sp :: probes (namedSites fs xs)).Nodup := by
  simp only [namedWalk] at room
  exact (parentDistinct fieldCost fieldGrow room).sublist (.cons_cons sp namedSubset)

/-- The match expression pays for every source arm once, even when
flat dispatch chooses a different execution order. -/
theorem armRoom {x body : SExpr} {arms : List _root_.Surface.Arm} {loc : Span}
    {q : _root_.Surface.Pattern}
    (room : ∀ s, ByRole.Room s (visit (d+2) (.expr (.mk (.match_ x arms) sp))) 1 .pattern)
    (mem : _root_.Surface.Arm.mk q body loc ∈ arms) :
    ∀ s, ByRole.Room s (visit d (.pat q)) 1 .pattern := by
  intro s
  specialize room s
  rw [visit.eq_def] at room
  dsimp only at room
  have rows : ByRole.Grows s (arms.forM fun a => visit (d+1) (.arm a)) .pattern :=
    ByRole.growsList fun _ => ByRole.growsVisit
  have rest := (room.split ByRole.growsAdd (ByRole.Grows.seq ByRole.growsVisit rows)).2
  have atArm := ((rest.split ByRole.growsVisit rows).2.each (fun _ => ByRole.growsVisit) _ mem)
  rw [visit.eq_def] at atArm
  exact (atArm.split ByRole.growsVisit ByRole.growsVisit).1

/-- The checker may choose a contextual arm before its predecessors.
The source budget separates the selected pattern from the scrutinee,
the selected body and both sides in the actual visitation order. -/
theorem armSeparation {arms : List _root_.Surface.Arm} {pre post : List Nat}
    {i : Nat} {b : Check.St} {w : Option Check.Ty} {q : _root_.Surface.Pattern}
    {body x : SExpr} {s loc : Span}
    (order : BodyExpr.armOrder arms b w (pre ++ i :: post))
    (atRow : arms[i]! = .mk q body loc)
    (cost : Charged sp q)
    (room : ByRole.Room sp (visit (d+2) (.expr (.mk (.match_ x arms) s))) 1 .pattern) :
    ByRole.Apart sp (visit (d+1) (.expr x)) .pattern ∧
    ByRole.Apart sp (visit d (.expr body)) .pattern ∧
    ∀ j ∈ pre ++ post, ByRole.Apart sp (visit (d+1) (.arm arms[j]!)) .pattern := by
  have perm := order.perm.symm.map fun j => arms[j]!
  have source : ((List.range arms.length).map fun j => arms[j]!) = arms := by
    apply List.ext_getElem (by simp)
    intro j _ lt
    simp [List.getElem?_eq_getElem lt]
  rw [source,List.map_append,List.map_cons,atRow] at perm
  have selected : ByRole.Cost sp (visit (d+1) (.arm (.mk q body loc))) 1 .pattern := by
    rw [visit.eq_def]
    exact ByRole.Cost.seq (i:=1) (j:=0) (cost d) ByRole.growsVisit
  have cut := BodyLayout.Operand.focusByRole (f := fun a => visit (d+1) (.arm a))
    (perm.trans List.perm_middle) (fun _ => ByRole.growsVisit) selected
  rw [visit.eq_def] at room
  dsimp only at room
  have rest := (room.split ByRole.growsAdd (ByRole.Cost.seq ByRole.growsVisit cut.1)).2
  obtain ⟨scrut,rows⟩ := rest.split ByRole.growsVisit cut.1
  obtain ⟨here,away⟩ := cut.2 rows
  rw [visit.eq_def] at here
  refine ⟨scrut.none ByRole.growsVisit,
    ((here.split (cost d) ByRole.growsVisit).2.none ByRole.growsVisit),?_⟩
  intro j mem
  apply away
  rw [← List.map_append]
  exact List.mem_map_of_mem mem

private theorem suffixGrowth {ss tail} :
    ByRole.Grows sp (suffixSites d ss tail) .pattern :=
  ByRole.Grows.seq (ByRole.growsList fun _ => ByRole.growsStmt) ByRole.growsVisit

private theorem slotRoom {e tail : SExpr} {u ret act n b xs}
    (slot : SlotInSuffix e u ret tail act n b xs)
    (room : ByRole.Room sp (suffixSites d xs tail) 1 .pattern) :
    ByRole.Room sp (visit d (.expr e)) 1 .pattern := by
  induction slot with
  | next _ _ ih =>
    rw [suffixCons] at room
    exact ih (room.split ByRole.growsStmt suffixGrowth).2
  | result eq _ => rw [suffixNil,eq] at room; exact room
  | matching =>
    rw [suffixCons] at room
    have here := (room.split ByRole.growsStmt suffixGrowth).1
    rw [statements] at here
    exact (here.split ByRole.growsVisit ByRole.growsVisit).2
  | @value _ _ _ ann | @step _ _ _ ann =>
    rw [suffixCons] at room
    have here := (room.split ByRole.growsStmt suffixGrowth).1
    rw [statements] at here
    have pair := ByRole.Grows.seq (ByRole.growsOpt (o := ann) (sp := sp)
      (f := fun t => visit d (.ty t)) (fun _ => ByRole.growsVisit))
      (ByRole.growsVisit (node := .expr e) (d := d) (role := .pattern))
    exact ((here.split ByRole.growsVisit pair).2.split
      (ByRole.growsOpt fun _ => ByRole.growsVisit) ByRole.growsVisit).2

/-- Pull the pattern budget from the committed declaration. This also
covers a suffix reached after other lets and an action initializer. -/
theorem selectedSlotRoom {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {act b xs tail n Γ c u} {e : SExpr}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs act d b xs tail n Γ c)
    (slot : SlotInSuffix e u (if act then rs.state else .bool) tail act d b xs) :
    ∀ s, ByRole.Room s (visit (checkDepth-1) (.expr e)) 1 .pattern := by
  intro s
  obtain ⟨_,_,hc⟩ := here.checked
  obtain ⟨witness⟩ := BodyHistory.checkedHistory hc
  obtain ⟨_,_,_,_,_,_,atJob,occ,_⟩ := here.path.slot witness selected slot
  obtain ⟨_,_,_,_,_,_,_,bodyEq,_,_,pos,_⟩ := occ
  obtain ⟨_,atIndex,hit⟩ := Option.bind_eq_some_iff.mp atJob.position
  obtain ⟨ph⟩ := BodyHistory.phases witness
  have row := lines ph (BodyHistory.Pass.unique (BodyLimits.roots_distinctDeclarations selected))
    (List.mem_of_getElem? atIndex)
  have file := ByRole.fileRoom (role := .pattern) (BodyLimits.roots_spanInjective selected) row.unit s
  obtain ⟨item,src,decl⟩ := List.mem_flatMap.mp row.source
  have room := ByRole.itemRoom (file.each (fun _ => ByRole.growsItem) item src) _ decl
  rw [← (row.block _ hit).2.1,bodySites,bodyEq,show checkDepth = (checkDepth-1)+1 from rfl,
    blockSites] at room
  exact slotRoom (d := checkDepth-1) pos room

theorem selectedArmRoom {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {act b xs tail n Γ c u} {x body : SExpr} {arms : List _root_.Surface.Arm}
    {q : _root_.Surface.Pattern} {loc : Span}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs act d b xs tail n Γ c)
    (slot : SlotInSuffix (.mk (.match_ x arms) sp) u (if act then rs.state else .bool)
      tail act d b xs)
    (mem : _root_.Surface.Arm.mk q body loc ∈ arms) :
    ∀ s, ByRole.Room s (visit ((checkDepth-4)+1) (.pat q)) 1 .pattern := by
  apply armRoom (sp := sp) (x := x) _ mem
  exact selectedSlotRoom selected here slot

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
