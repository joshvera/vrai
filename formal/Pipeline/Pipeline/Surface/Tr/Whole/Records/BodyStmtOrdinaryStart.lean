import Pipeline.Surface.Tr.Whole.Records.BodyStmtOrdinaryDeclarations

import Pipeline.Surface.Tr.Whole.Records.BodySlotLink

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
open _root_.Surface
open _root_.Surface.Check (St SrcUnit Diag)
open BodyLimits.Occurrence
open BodyHistory (bindResult resolve)
open BodyHistory.Slots (loop bodySites collectLoop collectRange Linked linked)
open Sites (resolution AtMost Outside)

variable {k : Focus} {f : FnItem}

private theorem functionOK {g : FnItem} (kind : f.kind = .action)
    (h : k.live → AtMost (resolution k.key.span) (signature g.params g.ret) 0 ∧
      (g = f ∨ AtMost (resolution k.key.span) (bodySites g) 0)) : Good k g := by
  have sig : child k (signature g.params g.ret) := fun on => (h on).1
  unfold BodyLimits.Occurrence.signature at sig
  rw [loop (g := fun p => match p with | .mk _ t _ => typeSites t)
    (by intro p; cases p; rfl)] at sig
  have r := sig.split (Sites.many (by intro p; cases p; exact Sites.node)) Sites.node
  refine ⟨?_,r.2.ty,?_⟩
  · rintro ⟨name,t,s⟩ mem
    exact child.ty (r.1.each (by intro p; cases p; exact Sites.node) _ mem)
  · intro regular _
    apply child.block (d := checkDepth)
    intro on
    exact (h on).2.resolve_left (fun eq => regular (eq ▸ kind))

local macro "resolution_growth" : tactic => `(tactic|
  repeat' first | exact Sites.node | exact Sites.pureStep | exact Sites.mark | exact Sites.yielded
                | apply Sites.seq | apply Sites.next | apply Sites.many | apply Sites.optional
                | apply Sites.loop | split | intro x)

theorem child.entries {es : List ModelEntry} (h : child k (es.forM entrySites)) :
    Good k es := by
  have g : ∀ a, Sites.Grows (resolution k.key.span) (entrySites a) := by
    intro a; cases a <;> simp only [entrySites,exprSites,typeSites] <;> resolution_growth
  intro e mem
  have r := h.each g e mem
  cases e <;> first | trivial | exact child.expr r

private theorem goodFields {es : List FieldDecl}
    (h : child k (es.forM fun f => typeSites f.ty)) : Good k es :=
  fun _ mem => child.ty (h.each (fun _ => Sites.node) _ mem)

private theorem goodDecl {t : TypeItem} (h : child k (itemSites (.type t))) :
    Good k t := by
  rw [itemSites] at h
  change Good k t.def_
  cases a : t.def_ <;> rw [a] at h <;> try dsimp only at h
  · trivial
  case alias => exact child.ty h
  · intro c mem
    have r := h.each (by intro c; split <;> first | exact Sites.pureStep | exact Sites.many (fun _ => Sites.node)) c mem
    change Good k c.payload
    cases z : c.payload <;> rw [z] at r <;> try dsimp only at r
    · trivial
    · exact fun _ mem => child.ty (r.each (fun _ => Sites.node) _ mem)
    · exact goodFields r

/-- The selected action may contain the reserved call. Its signature
and every formula body still have to be disjoint. -/
theorem itemOK {x} (kind : f.kind = .action)
    (h : k.live → Outside (resolution k.key.span) f x) : Good k x := by
  cases x <;> first | trivial | skip
  case use u =>
    have r : child k (itemSites (.use u)) := h
    rw [itemSites] at r
    intro g mem
    have w := r.each (by intro v; cases v <;> exact Sites.node) _ mem
    cases g
    · exact child.ty w
    · exact child.expr w
  case const c =>
    have r : child k (itemSites (.const c)) := h
    rw [itemSites] at r
    have p := r.split Sites.node (Sites.optional fun _ => Sites.node)
    exact ⟨p.1.ty,fun _ mem => child.expr (p.2.opt _ mem)⟩
  case type t => exact goodDecl h
  case spec => exact child.entries h
  case model => exact child.entries h
  case fn => exact functionOK kind h
  case struct s =>
    have fields : child k (forIn s.fields () fun a _ => do typeSites a.ty; pure (.yield ())) :=
      fun on => (h on).1
    rw [loop (g := fun f => typeSites f.ty) (by intro; rfl)] at fields
    exact ⟨goodFields fields,fun g mem => functionOK kind fun on => (h on).2 g mem⟩
  case impl i =>
    have args : child k (i.tyArgs.forM typeSites) := fun on => (h on).2.1
    exact ⟨fun _ mem => child.ty (args.each (fun _ => Sites.node) _ mem),
      fun g mem => functionOK kind fun on => (h on).2.2 g mem⟩

theorem Good.removed {xs : Array ModelEntry} {i} (h : Good k xs) :
    Good k (xs.eraseIdx! i) := by
  unfold Array.eraseIdx!
  split
  · intro a mem
    have m := List.mem_of_mem_eraseIdx (l := xs.toList) (i := i) (a := a) (by simpa using mem)
    exact h _ m
  · exact Good.emptyArray

private theorem Good.mergeEntries {z : Array ModelEntry × List (String × Nat)} {item : ModelItem}
    {r : Array ModelEntry × List (String × Nat)}
    (source : Good k item) (start : Good k z.1)
    (run : (forIn item.entries z fun e xs => do
      match xs.2.lookup (Check.modelKey e) with
      | .some pos => pure (.yield (xs.1.set! pos e,xs.2))
      | .none => pure (.yield (xs.1.push e,xs.2 ++ [(Check.modelKey e,xs.1.size)]))) =
        (Except.ok r : Except Diag _)) : Good k r.1 := by
  refine collectLoop run (fun x => Good k x.1) start ?_
  intro e mem c v prior step
  split at step <;> cases step
  · exact Good.setArray prior (source e mem)
  · exact Good.arrayPush prior (source e mem)

set_option maxHeartbeats 850000 in
theorem Good.resolveModel {f m rm} (file : Good (k.home 0) f)
    (ok : Check.resolveModel f m = .ok rm) : Good k rm := by
  unfold Check.resolveModel at ok
  let ms : List ModelItem := f.items.filterMap fun | .model m => .some m | _ => .none
  have safe : Good (k.home 0) ms := by
    intro m h
    obtain ⟨i,mem,eq⟩ := List.mem_filterMap.mp h
    cases i <;> cases eq
    exact file _ mem
  obtain ⟨_,_,run⟩ := bindResult ok
  clear ok
  split at run <;> try contradiction
  rename_i first getFirst
  have chosen := safe _ (List.mem_of_find?_eq_some getFirst)
  obtain ⟨⟨chain,cur,done⟩,chainRun,last⟩ := bindResult run
  have all : Good (k.home 0) chain := by
    refine collectRange chainRun (fun v => Good (k.home 0) v.1) (cons chosen nil) ?_
    rintro _ ⟨xs,x,d⟩ r prior step
    dsimp only at step
    split at step
    · cases step; exact prior
    · split at step <;> try contradiction
      rename_i found
      split at step <;> try contradiction
      cases step
      exact Good.append prior (cons (safe _ (List.mem_of_find?_eq_some found)) nil)
  clear run chainRun
  dsimp only at last
  split at last <;> try contradiction
  obtain ⟨⟨es,ss⟩,loop,last⟩ := bindResult last
  cases last
  change Good (k.home 0) es
  refine collectLoop loop (fun x => Good (k.home 0) x.1) emptyArray ?_
  rintro item mem ⟨xs,slots⟩ r prior step
  have itemOK := all _ (List.mem_reverse.mp mem)
  obtain ⟨own,_,part⟩ := bindResult step
  clear step
  dsimp only at part
  split at part
  · obtain ⟨ys,erase,after⟩ := bindResult part
    have kept : Good (k.home 0) ys.1 := by
      refine collectLoop erase (fun x => Good (k.home 0) x.1) prior ?_
      intro _ _ x y input edit
      repeat' first | split at edit | cases edit
      all_goals first | exact input | exact Good.removed input
    obtain ⟨z,update,rest⟩ := bindResult after
    cases rest
    exact Good.mergeEntries itemOK kept update
  · obtain ⟨z,update,rest⟩ := bindResult part
    cases rest
    exact Good.mergeEntries itemOK prior update

variable {file : File} {us : Array SrcUnit}

theorem filesOf (h : Linked file us)
    (fileOK : ∀ j < us.size, Good (k.home j) us[j]!.file) : Files k us := by
  intro j
  by_cases lt : j < us.size
  · refine ⟨fileOK j lt,?_⟩
    rintro ⟨u,i⟩ eq
    obtain ⟨l,mem,_⟩ := h.origin j lt u i eq
    exact Good.Item_use (fileOK i l _ mem)
  · rw [getElem!_neg us j (by exact lt)]
    exact ⟨Good.nil,Good.none⟩

theorem start {g m s} (src : resolve g m = .ok s)
    (fileOK : ∀ j < s.units.size, Good (k.home j) s.units[j]!.file) :
    State (k.home 0) s := by
  unfold resolve at src
  split at src <;> try contradiction
  obtain ⟨_,_,a⟩ := bindResult src
  obtain ⟨_,_,b⟩ := bindResult a
  obtain ⟨⟨f,plain⟩,_,c⟩ := bindResult b
  obtain ⟨rm,model,d⟩ := bindResult c
  obtain ⟨us,units,last⟩ := bindResult d
  cases last
  have link := linked units
  have entry : Good (k.home 0) f := link.entry ▸ fileOK 0 link.head
  refine ⟨⟨Good.emptyTable, Good.emptyTable, Good.emptyTable, Good.emptyTable, Good.emptyTable, Good.nil,
    Good.resolveModel entry model, Good.emptyTable,Good.emptyTable,filesOf link fileOK⟩,rfl,?_⟩
  change k.key.stored _
  unfold Address.stored
  simp [Std.HashMap.get?_eq_getElem?]

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
