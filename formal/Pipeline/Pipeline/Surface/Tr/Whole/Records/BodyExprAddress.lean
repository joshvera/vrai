import Pipeline.Surface.Tr.Whole.Records.BodySlotCommitted
import Pipeline.Surface.Tr.Whole.Records.BodyExprWrites

/-! F0019, #440. Carry the last write of an expression through its
committed visit. An inner check can be the last writer even when
expectedV would reject its result. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence

variable {st u b : St} {g : Graph} {model : String} {w : History g model st}
  {i : Nat} {q : BodyHistory.Block} {e : SExpr} {rs : BodyLimits.RequestRoots st}
  {c : Cx} {d : Nat} {hint : Option Check.Ty} {v : V}

/-- The state at the last write and the checker flag at that point. -/
def Snapshot (k : Focus) (u : St) : Prop := State (save k u) u ∧ u.record = true

/-- Connect either kind of snapshot to the end of its declaration. -/
def SavedInBlock (q : BodyHistory.Block) (e : Expr) (u : St) : Prop :=
  ∀ mode, let k := focus mode e.sp
          State k q.start → q.start.record = true →
          Room e.sp (bodySites q.item) 1 →
          ∀ z, (checkBlock q.sig q.item).run q.start = .ok ((),z) →
            State (save k u) z ∧ Snapshot k u

/-- A direct declaration can use keyed recording for a synthetic law.
Its sole source occurrence also pays for the ordinary address. The
declaration itself runs with a different owner from that address. -/
theorem syntheticFallback {v : Visit} {sp : Span}
    (p : Phases w) (inj : BodyLimits.SpanInjective st) (uniq : Pass.Unique st)
    (mem : v ∈ w.visits) (hit : blockAt v = some q) (cost : Cost sp (bodySites q.item) 1)
    (direct : Slots.generated v.job = false)
    (keyed : (localMode v.job q.key).owner = some q.key) :
    st.tyAt.get? (home v.job,sp.lo,sp.hi) = none := by
  have row := lines p uniq mem
  let addr : Address := ⟨home v.job,none,sp,none,none⟩
  have track : Tracks (chosen v q sp) st addr :=
    tracksChosen row hit _ (.inl rfl) (by simp [direct]) _
  obtain ⟨one,spent⟩ := chosenFacts row hit cost
  have full : addr.stored st ∧ True := by
    refine through p inj uniq mem one track track rfl (fun _ => spent direct) ?_
    intro start
    refine transfer start (w.completed _ mem) (fun _ _ => .free) (fun _ => ⟨rfl,trivial⟩) ?_
    intro b same before z run
    cases Option.some.inj (same.symm.trans hit)
    have off : Good (⟨addr,localMode v.job q.key⟩ : Focus) q.item.body :=
      .inl fun on => False.elim (Option.some_ne_none _ (keyed.symm.trans on.2))
    have body : Slots.Safe (⟨addr,localMode v.job q.key⟩ : Focus) (checkBlock q.sig q.item) := by
      unfold checkBlock
      split
      · exact Slots.Safe.stepBlock _ _ off
      · exact seq (Slots.Safe.fnBlock _ _ off) (fun _ _ => ret trivial)
    exact ⟨(body before run).1,trivial⟩
  exact full.1

private theorem shorter {sp : Span} {f : FnItem} {xs ys : List FnItem}
    (sub : xs.Sublist ys) (pos : point sp f = 1)
    (mem : f ∈ ys) (miss : f ∉ xs) : weight sp xs < weight sp ys := by
  induction sub with
  | slnil => contradiction
  | cons a sub ih =>
    rw [weight_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · have := lighter (sp := sp) sub
      omega
    · have := ih mem miss
      omega
  | cons_cons a sub ih =>
    rw [weight_cons,weight_cons]
    exact Nat.add_lt_add_left (ih ((List.mem_cons.mp mem).resolve_left
      (fun e => miss (List.mem_cons.mpr (.inl e)))) (fun i => miss (.tail _ i))) _

private theorem unusedLabel (xs : List String) : ∃ key, key ∉ xs := by
  have bound : ∃ n, ∀ x ∈ xs, String.length x < n := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons x xs ih =>
      obtain ⟨n,h⟩ := ih
      exact ⟨n+x.length+1,List.forall_mem_cons.mpr
        ⟨by omega,fun y m => by have := h y m; omega⟩⟩
  obtain ⟨n,h⟩ := bound
  exact ⟨String.ofList (List.replicate n 'x'),fun i => by simpa using h _ i⟩

/-- No ordinary visit can spend the occurrence of a non-formula
method that was omitted from the direct headers. -/
theorem omittedFallback {f : FnItem} {unit : Nat} {sp : Span}
    (p : Phases w) (inj : BodyLimits.SpanInjective st) (uniq : Pass.Unique st)
    (lt : unit < st.units.size) (source : f ∈ sourceFns st unit)
    (cost : Cost sp (bodySites f) 1) (regular : Pass.formulaClass f = none)
    (omitted : f ∉ (Pass.items st unit).map (·.2.2)) :
    st.tyAt.get? (unit,sp.lo,sp.hi) = none := by
  have pos : point sp f = 1 := by
    have busy : ¬ Slots.Apart sp (bodySites f) := by
      rintro ⟨x,y,walk,len⟩
      have := cost x y walk
      omega
    rw [point,ite_eq_left ⟨regular,busy⟩]
  have gap := shorter (fromFile st unit) pos source omitted
  have cap := sourceWeight (sp := sp) inj lt
  obtain ⟨key,free⟩ := unusedLabel st.callableOrder
  let a : Slots.Target := ⟨unit,key,sp,false⟩
  let r : Address := ⟨unit,none,sp,none,none⟩
  have track : Tracks a st r :=
    ⟨rfl,rfl,.inl rfl,by simp [a],rfl,by simp [a,free]⟩
  have zero : a.total w.visits = 0 := by
    rw [p.visits,List.append_assoc,Slots.Target.add,directTotal p,queueTotal p]
    simp only [a,lt,true_and,↓reduceIte,Bool.false_eq_true,Nat.add_zero]
    omega
  have start : Rest r w.source := by
    apply startAt (k := quiet r) w.input rfl
    · rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
      exact inj
    · rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
      intro _
      change 1 ≤ weight sp (sourceFns st unit)
      omega
  have first := BodyLayout.ConstantRows.setupSlots (a := quiet r) p inj
    (by intro _; change 1 ≤ weight sp (sourceFns st unit); omega) start
  exact ((Slots.sequence p).run track
    (fun v mem => ⟨lines p uniq mem,w.completed v mem⟩) zero first).stored

/-- One extra occurrence in a subwalk also costs one in the enclosing list. -/
private theorem extraCost {α : Type} {sp : Span} {walk : α → Collect} {fs : α → List FnItem}
    (base : ∀ a, Cost sp (walk a) (weight sp (fs a))) {xs : List α} {a : α}
    (mem : a ∈ xs) (extra : Cost sp (walk a) (weight sp (fs a) + 1)) :
    Cost sp (xs.forM walk) (weight sp (xs.flatMap fs) + 1) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.flatMap_cons,weight_append]
    rcases List.mem_cons.mp mem with rfl | tail
    · rw [Nat.add_right_comm]
      exact extra.seq (Cost.list base)
    · rw [Nat.add_assoc]
      exact (base x).seq (ih tail)

/-- A queued method may have formula return syntax after matching a
type parameter. Its body then spends an occurrence above the weight
assigned to regular functions in the same file. -/
theorem formulaWeight {f : FnItem} {unit : Nat} {sp : Span}
    (inj : BodyLimits.SpanInjective st) (lt : unit < st.units.size)
    (source : f ∈ sourceFns st unit) (cost : Cost sp (bodySites f) 1)
    (formula : Pass.formulaClass f ≠ none) :
    weight sp (sourceFns st unit) = 0 := by
  have extra : Cost sp (functionSites f) (point sp f + 1) := by
    rw [point,ite_eq_right (fun test => formula test.1)]
    exact Cost.seq costSignature cost
  have many {xs : List FnItem} (mem : f ∈ xs) :
      Cost sp (xs.forM functionSites) (weight sp xs + 1) := by
    have eq : xs.flatMap (fun x => [x]) = xs := by
      clear mem
      induction xs <;> simp [*]
    simpa only [eq] using
      extraCost (fs := fun x => [x]) (by simpa using (fun x => costFn (sp := sp) (f := x)))
        mem (by simpa using extra)
  obtain ⟨x,mem,fn⟩ := List.mem_flatMap.mp source
  have more : Cost sp (itemSites x) (weight sp (functions x) + 1) := by
    cases x <;> simp only [functions,List.not_mem_nil] at fn <;> try contradiction
    case fn =>
      cases List.mem_singleton.mp fn
      simpa [functions,itemSites] using extra
    case struct s =>
      simp only [functions,itemSites,typeSites]
      rw [← Nat.zero_add (weight _ _ + 1)]
      exact Cost.seq (by site_growth) (many fn)
    case impl j =>
      simp only [functions,itemSites]
      rw [← Nat.zero_add (weight _ _ + 1),← Nat.zero_add (0 + _)]
      exact Cost.seq (by site_growth) (Cost.seq (by site_growth) (many fn))
  have bound := (fileRoom inj lt sp).bound (extraCost costItem mem more)
  exact Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ bound)

/-- Every ordinary job that actually enters a block in this unit is
disjoint from the formula-shaped method's occurrence. -/
theorem formulaDirectApart {unit : Nat} {sp : Span} {v : Visit}
    (zero : weight sp (sourceFns st unit) = 0) (row : Line st v)
    (direct : Slots.generated v.job = false) (same : home v.job = unit)
    (hit : blockAt v = some q) : Slots.Apart sp (bodySites q.item) := by
  subst unit
  obtain ⟨_,item,regular⟩ := row.block q hit
  rw [item]
  apply Classical.byContradiction
  intro charged
  have bound := point_le (sp := sp) row.source
  rw [point,ite_eq_left ⟨regular direct,charged⟩,zero] at bound
  contradiction

def DirectApart (st : St) (unit : Nat) (sp : Span) : Prop :=
  ∀ ⦃v : Visit⦄ ⦃q : BodyHistory.Block⦄, Line st v → Slots.generated v.job = false →
    home v.job = unit → blockAt v = some q → Slots.Apart sp (bodySites q.item)

private theorem consumes {α : Type} {xs : List α} {a : α} {sp : Span} {walk : α → Collect}
    (base : ∀ x, Grows sp (walk x)) (mem : a ∈ xs) (cost : Cost sp (walk a) 1) :
    Cost sp (xs.forM walk) 1 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact cost.seq (growsList base)
    · exact Cost.seq (base x) (ih tail)

private theorem consumesItem {f : FnItem} {x : Item} {sp : Span} (mem : f ∈ functions x)
    (cost : Cost sp (bodySites f) 1) : Cost sp (itemSites x) 1 := by
  have fn : Cost sp (functionSites f) 1 := Cost.seq costSignature cost
  cases x <;> simp only [functions,List.not_mem_nil] at mem <;> try contradiction
  case fn => cases List.mem_singleton.mp mem; exact fn
  case struct =>
    simp only [itemSites,typeSites]
    refine Cost.seq ?_ (consumes (walk := functionSites) (fun _ => growsFunction) mem fn)
    site_growth
  case impl =>
    simp only [itemSites]
    refine Cost.seq (i := 0) ?_ (Cost.seq (i := 0) ?_
      (consumes (walk := functionSites) (fun _ => growsFunction) mem fn))
    all_goals site_growth

namespace Registry
variable {sp : Span} {k : Focus}

/-- Registration checks type arguments and signatures of an impl.
Bodies reached by formula lookup are covered separately by the
callable-table invariant. -/
def Signatures (k : Focus) (imp : ImplItem) : Prop :=
  Good k imp.tyArgs ∧ ∀ f ∈ imp.items, Good k f.params ∧ Good k f.ret

open BodyLayout.ConstantRows (Assignment)

/-- The shared table support now projects only the declared type.
Keep the original expression premise for assignments at their source
items, so it can be spent once at the scheduled value check. -/
private def withAssignments (k : Focus) (item : Item) : Prop :=
  Good k item ∧ ∀ {pre key x}, Assignment pre x item key → Good k x

def EntryInputs (k : Focus) : Item → Prop
  | .impl imp => Signatures k imp
  | .const c => withAssignments k (.const c)
  | .model m => withAssignments k (.model m)
  | .use u => withAssignments k (.use u)
  | item => Good k item

theorem EntryInputs.assignment {pre key} {item : Item} {x : SExpr} (safe : EntryInputs k item)
    (hit : Assignment pre x item key) : Good k x := by
  cases item <;> first | exact safe.2 hit | cases hit

private theorem allow {w : Collect} {n : Nat} (free : Room sp w 0) : Room sp w n := by
  obtain ⟨x,y,run,bound⟩ := free
  exact ⟨x,y,run,by omega⟩

private theorem fromFree {item : Item}
    (free : k.live → Room k.key.span (itemSites item) 0) : EntryInputs k item := by
  have safe : Good k item := Paid.item (fun live => allow (free live))
  have values : ∀ {pre key x}, Assignment pre x item key → Good k x := by
    intro pre key x hit
    apply child.expr (d := checkDepth)
    exact fun live => (hit.room (free live)).none growsVisit
  cases item <;> try exact safe
  case impl i =>
    have h : Good k i := safe
    exact ⟨h.1,fun f mem => ⟨(h.2 f mem).1,(h.2 f mem).2.1⟩⟩
  all_goals exact ⟨safe,values⟩

/-- Spending the one occurrence in the selected item leaves every
other item free, independently of its syntactic classification. -/
private theorem others {α : Type} {xs : List α} {x y : α} {walk : α → Collect}
    (base : ∀ a, Grows sp (walk a)) (room : Room sp (xs.forM walk) 1)
    (mem : x ∈ xs) (one : Cost sp (walk x) 1) (other : y ∈ xs) :
    y = x ∨ Room sp (walk y) 0 := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    change Room sp (walk a >>= fun _ => xs.forM walk) 1 at room
    rcases List.mem_cons.mp mem with rfl | tail
    · rcases List.mem_cons.mp other with rfl | more
      · exact .inl rfl
      · exact .inr ((room.split one (growsList base)).2.each base y more)
    rcases List.mem_cons.mp other with rfl | more
    · exact .inr (room.split (base _) (consumes base tail one)).1
    · exact ih (room.split (base _) (growsList base)).2 tail more

private theorem signatureInputs {f : FnItem}
    (free : child k (BodyLimits.Occurrence.signature f.params f.ret)) :
    Good k f.params ∧ Good k f.ret := by
  unfold BodyLimits.Occurrence.signature at free
  rw [loop (g := fun p => match p with | .mk _ t _ => typeSites t)
    (by intro p; cases p; rfl)] at free
  have pair := free.split (growsList (by intro p; cases p; exact growsVisit)) growsVisit
  refine ⟨?_,pair.2.ty⟩
  rintro ⟨name,t,s⟩ mem
  exact child.ty (pair.1.each (by intro p; cases p; exact growsVisit) _ mem)

private theorem selectedImpl {imp : ImplItem} {f : FnItem}
    (room : Room k.key.span (itemSites (.impl imp)) 1)
    (mem : f ∈ imp.items) (one : Cost k.key.span (bodySites f) 1) : Signatures k imp := by
  have fn : Cost k.key.span (functionSites f) 1 := Cost.seq costSignature one
  have all := consumes (walk := functionSites) (fun _ => growsFunction) mem fn
  rw [itemSites] at room
  have types := (room.split (growsList fun _ => growsVisit)
    (Cost.seq (growsList fun _ => growsVisit) all)).2
  have pair := types.split (growsList fun _ => growsVisit) all
  have args : child k (imp.tyArgs.forM typeSites) :=
    fun _ => pair.1.none (growsList fun _ => growsVisit)
  refine ⟨fun _ h => child.ty (args.each (fun _ => growsVisit) _ h),?_⟩
  intro g gm
  rcases others (fun _ => growsFunction) pair.2 mem fn gm with rfl | free
  · apply signatureInputs
    intro _
    have bound := pair.2.each (fun _ => growsFunction) _ gm
    exact (bound.split costSignature one).1.none costSignature
  · have safe : Good k g := Paid.fn (fun _ => allow free)
    exact ⟨safe.1,safe.2.1⟩

theorem entryInputs {unit : Nat} {f : FnItem} {imp : ImplItem}
    (inj : BodyLimits.SpanInjective st) (lt : unit < st.units.size)
    (source : Item.impl imp ∈ st.units[unit]!.file.items)
    (method : f ∈ imp.items) (cost : Cost k.key.span (bodySites f) 1)
    (home : k.key.unit = unit) (j : Nat) (item : Item)
    (mem : item ∈ st.units[j]!.file.items) : EntryInputs (k.home j) item := by
  by_cases same : j = unit
  · subst j
    have room := fileRoom inj lt k.key.span
    rcases others (fun _ => growsItem) room source (consumesItem method cost) mem with rfl | free
    · exact selectedImpl (room.each (fun _ => growsItem) _ source) method cost
    · exact fromFree (fun _ => free)
  · apply fromFree
    intro live
    exact False.elim (same (live.1.trans home))

end Registry

private theorem sameItem {xs : List Item} {x y : Item} {sp : Span}
    (room : Room sp (xs.forM itemSites) 1) (left : x ∈ xs) (right : y ∈ xs)
    (a : Cost sp (itemSites x) 1) (b : Cost sp (itemSites y) 1) : x = y := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    change Room sp (itemSites z >>= fun _ => zs.forM itemSites) 1 at room
    rcases List.mem_cons.mp left with rfl | l <;> rcases List.mem_cons.mp right with rfl | r
    · rfl
    · have := room.bound (a.seq (consumes (fun _ => growsItem) r b))
      omega
    · have := room.bound (b.seq (consumes (fun _ => growsItem) l a))
      omega
    · exact ih (room.split growsItem (growsList (fun _ => growsItem))).2 l r

/-- Direct registration skips generic structs and impls that the checker stamps on demand. -/
def DirectItem (s : St) : Item → Prop
  | .struct r => r.typeParams.isEmpty = true
  | .impl imp => (Check.monoImpl imp).run s = .ok (false,s)
  | _ => True

private theorem headerOrigin {s t : St} {xs : List Item} {init ys : List Header} {f : FnItem}
    {fn : Item → List Header → Check.M (ForInStep (List Header))}
    (step : ∀ a hs r z, (fn a hs).run s = .ok (r,z) →
      ∃ more, z = s ∧ r = .yield (hs ++ more) ∧
        (f ∈ more.map (·.2.2) → f ∈ functions a ∧ DirectItem s a))
    (run : (forIn xs init fn).run s = .ok (ys,t)) (mem : f ∈ ys.map (·.2.2)) :
    f ∈ init.map (·.2.2) ∨ ∃ x ∈ xs, f ∈ functions x ∧ DirectItem s x := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil] at run; cases run; exact .inl mem
  | cons a xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨z,c,h,rest⟩ := bindRun run
    obtain ⟨more,rfl,rfl,ok⟩ := step _ _ _ _ h
    rcases ih rest with old | ⟨x,m,hit⟩
    · rw [List.map_append] at old
      exact (List.mem_append.mp old).imp_right fun h => ⟨a,.head _,ok h⟩
    · exact .inr ⟨x,.tail _ m,hit⟩

theorem headerSource {unit : Nat} {f : FnItem}
    (mem : f ∈ (Pass.items st unit).map (·.2.2)) :
    ∃ x ∈ st.units[unit]!.file.items, f ∈ functions x ∧ DirectItem {st with cur := unit} x := by
  have run := Pass.itemsRun {st with cur := unit}
  unfold Check.fnItems at run
  obtain ⟨_,_,a,h⟩ := bindRun run
  cases a
  obtain ⟨_,_,loop,last⟩ := bindRun h
  cases last
  refine (headerOrigin ?_ loop mem).resolve_left (by simp)
  intro a xs r c one
  cases a <;> dsimp only at one
  case fn f => cases one; exact ⟨[(none,none,f)],rfl,rfl,by simp [functions,DirectItem]⟩
  case impl i =>
    obtain ⟨b,z,read,part⟩ := bindRun one
    have eq : z = {st with cur := unit} := by
      unfold Check.monoImpl Check.builtinHead Check.q Check.unit at read
      repeat' first
        | split at read
        | (cases read; rfl)
        | simp only [StateT.run_bind,StateT.run_pure,StateT.run_get,pure_bind] at read
    subst z
    cases b <;> cases part
    · exact ⟨i.items.map (some i.ty, i.traitPath, ·),rfl,rfl,by simp [functions,DirectItem,Function.comp_def,read]⟩
    · exact ⟨[],rfl,by simp,by simp⟩
  case struct s =>
    split at one <;> cases one
    · rename_i plain
      exact ⟨s.derived.map (some s.name, none, ·),rfl,rfl,by simp [functions,DirectItem,Function.comp_def,plain]⟩
    · exact ⟨[],rfl,by simp,by simp⟩
  all_goals cases one; exact ⟨[],rfl,by simp,by simp⟩

/-- The span pins the source item even if the input repeats a function's
name or its whole signature. A direct header for this method therefore
requires the checker to classify its own impl as non-monomorphised. -/
theorem directImpl {unit : Nat} {sp : Span} {f : FnItem} {imp : ImplItem}
    (inj : BodyLimits.SpanInjective st) (lt : unit < st.units.size)
    (source : Item.impl imp ∈ st.units[unit]!.file.items) (method : f ∈ imp.items)
    (cost : Cost sp (bodySites f) 1) (direct : f ∈ (Pass.items st unit).map (·.2.2)) :
    (Check.monoImpl imp).run {st with cur := unit} = .ok (false,{st with cur := unit}) := by
  obtain ⟨x,mem,fn,allowed⟩ := headerSource direct
  have eq := sameItem (fileRoom inj lt sp) source mem (consumesItem method cost) (consumesItem fn cost)
  subst x
  exact allowed

/-- Every direct header, including a formula with no ordinary block
visit, comes from a different item than a stamped impl. -/
theorem headerApart {unit : Nat} {sp : Span} {f g : FnItem} {imp : ImplItem}
    (inj : BodyLimits.SpanInjective st) (lt : unit < st.units.size)
    (source : Item.impl imp ∈ st.units[unit]!.file.items) (method : f ∈ imp.items)
    (cost : Cost sp (bodySites f) 1)
    (stamped : (Check.monoImpl imp).run {st with cur := unit} = .ok (true,{st with cur := unit}))
    (direct : g ∈ (Pass.items st unit).map (·.2.2)) : Slots.Apart sp (bodySites g) := by
  apply Classical.byContradiction
  intro overlap
  have other : Cost sp (bodySites g) 1 := by
    intro x y run
    have grows := (costBody (f := g) (sp := sp)) x y run
    have diff : y.count (pin sp) ≠ x.count (pin sp) := fun eq => overlap ⟨x,y,run,eq⟩
    omega
  obtain ⟨x,mem,fn,allowed⟩ := headerSource direct
  have eq := sameItem (fileRoom inj lt sp) source mem (consumesItem method cost) (consumesItem fn other)
  subst x
  change (Check.monoImpl imp).run {st with cur := unit} = .ok (false,{st with cur := unit}) at allowed
  rw [stamped] at allowed
  cases allowed

theorem generatedMember {v : Visit} (p : Phases w) (mem : v ∈ w.visits)
    (gen : Slots.generated v.job = true) : v ∈ p.early ++ p.late := by
  rw [p.visits,List.append_assoc] at mem
  rcases List.mem_append.mp mem with direct | queued
  · have pos := List.mem_map_of_mem (f := Visit.job) direct
    rw [(Pass.direct p.calls).jobs] at pos
    obtain ⟨_,_,job⟩ := List.mem_map.mp pos
    rw [← job] at gen
    contradiction
  · exact queued

theorem queuedSource {v : Visit} (p : Phases w) (mem : v ∈ w.visits)
    (gen : Slots.generated v.job = true) (row : Line st v) (hit : blockAt v = some q) :
    Pass.HasMethod st.units (home v.job) q.item := by
  rw [(row.block _ hit).2.1]
  exact ((queueOrder p).methods _ (generatedMember p mem gen)).2

/-- A possible collision with a direct header must survive the actual
checker classification at the declaring unit, for every candidate impl. -/
def DirectSource (st : St) (unit : Nat) (f : FnItem) : Prop :=
  ∀ imp, Item.impl imp ∈ st.units[unit]!.file.items → f ∈ imp.items →
    (Check.monoImpl imp).run {st with cur := unit} = .ok (false,{st with cur := unit})

theorem directSource {unit sp f} (inj : BodyLimits.SpanInjective st)
    (lt : unit < st.units.size) (cost : Cost sp (bodySites f) 1)
    (direct : f ∈ (Pass.items st unit).map (·.2.2)) : DirectSource st unit f :=
  fun _ source method => directImpl inj lt source method cost direct

/-- In particular a method with type parameters or explicit type arguments
cannot come from a direct header, regardless of the type-name tables. -/
theorem DirectSource.concrete {unit f} (direct : DirectSource st unit f)
    {imp} (source : Item.impl imp ∈ st.units[unit]!.file.items) (method : f ∈ imp.items) :
    imp.typeParams = [] ∧ imp.tyArgs = [] ∧ imp.traitArgs = [] := by
  have run := direct imp source method
  unfold Check.monoImpl at run
  obtain ⟨_,_,_,last⟩ := bindRun run
  simp only [Check.q,Check.unit,StateT.run_bind,StateT.run_get,StateT.run_pure,
    pure_bind] at last
  have vals := congrArg Prod.fst (Except.ok.inj last)
  simp at vals
  exact ⟨vals.1.1.1.2,vals.1.1.2,vals.1.2⟩

/-- A possible ordinary read from a queued visit must be explained
by the very same source function, either a formula-shaped declaration
or a function also included in the direct headers. -/
def QueuedOverlap (st : St) (key : String) (unit : Nat) (sp : Span) : Prop :=
  ∃ g model, ∃ (h : History g model st) (v : Visit) (q : BodyHistory.Block),
    v ∈ h.visits ∧ blockAt v = some q ∧ Slots.generated v.job = true ∧
    home v.job = unit ∧ q.key = key ∧ Cost sp (bodySites q.item) 1 ∧
    Pass.HasMethod st.units unit q.item ∧
    ((Pass.formulaClass q.item ≠ none ∧ DirectApart st unit sp) ∨
      (Pass.formulaClass q.item = none ∧ q.item ∈ (Pass.items st unit).map (·.2.2) ∧
        DirectSource st unit q.item))

structure SavedAddress (q : BodyHistory.Block) (e : Expr) (u st : St) : Prop where
  unit : u.cur = q.start.cur
  owner : u.within = some q.key
  active : u.record = true
  fallback : u.inMono = false → (u.inMono || u.synthetic) = true →
    st.tyAt.get? (u.cur,e.sp.lo,e.sp.hi) = none
  overlap : u.inMono = true → st.tyAt.get? (u.cur,e.sp.lo,e.sp.hi) ≠ none →
    QueuedOverlap st q.key u.cur e.sp
  mono : (u.inMono || u.synthetic) = true →
    u.monoClash.contains (q.key,u.cur,e.sp.lo,e.sp.hi) = false ∧
    st.monoTy.get? (q.key,u.cur,e.sp.lo,e.sp.hi) =
      u.monoTy.get? (q.key,u.cur,e.sp.lo,e.sp.hi)
  plain : (u.inMono || u.synthetic) = false →
    st.monoTy.get? (q.key,u.cur,e.sp.lo,e.sp.hi) = none ∧
    st.tyAt.get? (u.cur,e.sp.lo,e.sp.hi) = u.tyAt.get? (u.cur,e.sp.lo,e.sp.hi)
  noShadow : (u.inMono || u.synthetic) = false →
    ∀ site, st.monoRes.get? (q.key,site) = none

/-- Use the selected visit and the single source occurrence to carry the
saved address across later visits. For plain writes, also follow the
absent owner address so lookup cannot shadow the ordinary entry. -/
theorem savedAddress (selected : BodyLimits.roots st = .ok rs)
    (visit : At w i q) (cost : Cost e.sp (bodySites q.item) 1) (localRun : SavedInBlock q e u) :
    SavedAddress q e u st := by
  obtain ⟨v,pos,hit⟩ := Option.bind_eq_some_iff.mp visit.position
  have mem := List.mem_of_getElem? pos
  obtain ⟨p⟩ := phases w
  have inj := BodyLimits.roots_spanInjective selected
  have uniq := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  have row := lines p uniq mem
  have room := sourceRoom inj row.unit row.source e.sp
  rw [← (row.block _ hit).2.1] at room
  let m := localMode v.job q.key
  let k := focus m e.sp
  have addr (y) : Tracks (chosen v q e.sp) st (k.expect y).key := by
    have a : m.owner = none ∨ m.owner = some q.key := by
      unfold m Mode.owner
      rw [modeKey]
      split <;> simp
    have h := tracksChosen (sp := e.sp) row hit _ a (fun h => monoOwner h) y
    simpa only [k,focus,Focus.expect,m,modeUnit] using h
  obtain ⟨one,spent⟩ := chosenFacts row hit cost
  have available : k.key.owner = none → 1 ≤ weight k.key.span (sourceFns st k.key.unit) := by
    intro off
    have plain : Slots.generated v.job = false := by
      apply Bool.eq_false_iff.mpr
      intro g
      have bad := (addr none).instanceOwner g
      change k.key.owner = some q.key at bad
      rw [off] at bad; contradiction
    simpa only [k,focus,m,modeUnit] using spent plain
  have flags := Pass.modesAt visit
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at flags
  have result : (save k u).key.stored st ∧ Snapshot k u ∧ q.start.cur = m.cur := by
    refine through p inj uniq mem one (addr none) (addr _) rfl available ?_
    intro input
    refine transfer input (w.completed v mem) (fun _ _ => .free) (fun bad => by rw [hit] at bad; contradiction) ?_
    intro b eq prior t run
    cases Option.some.inj (hit.symm.trans eq)
    obtain ⟨last,recorded⟩ := localRun m prior (congrArg Prod.fst flags) room t run
    exact ⟨last,recorded,prior.cur⟩
  obtain ⟨saved,⟨snap,on⟩,eq⟩ := result
  have unit : u.cur = m.cur := snap.cur
  have key : u.within = some q.key := snap.within.trans (modeKey v.job q.key)
  have mode : m.owner = if u.inMono || u.synthetic then some q.key else none := by
    have same : Mode.ofState u = m := snap.mode
    rw [← same,Mode.owner]
    simp only [Mode.ofState,key]
  have gen : Slots.generated v.job = u.inMono :=
    (modeGen v.job q.key).symm.trans (congrArg Mode.instance_ snap.mode.symm)
  have homeEq : u.cur = home v.job := unit.trans (modeUnit _ _)
  refine ⟨unit.trans eq.symm,key,on,?_,?_,?_,?_,?_⟩
  · intro direct active
    rw [homeEq]
    exact syntheticFallback p inj uniq mem hit cost (gen.trans direct)
      (show m.owner = some q.key by simp [mode,active])
  · intro queued present
    rw [homeEq] at present ⊢
    refine ⟨_,_,w,v,q,mem,hit,gen.trans queued,rfl,rfl,cost,
      queuedSource p mem (gen.trans queued) row hit,?_⟩
    have source : q.item ∈ sourceFns st (home v.job) := by
      rw [(row.block _ hit).2.1]; exact row.source
    by_cases regular : Pass.formulaClass q.item = none
    · have direct : q.item ∈ (Pass.items st (home v.job)).map (·.2.2) := by
        apply Classical.byContradiction
        intro missing
        exact present (omittedFallback p inj uniq row.unit source cost regular missing)
      exact .inr ⟨regular,direct,directSource inj row.unit cost direct⟩
    · refine .inl ⟨regular,?_⟩
      intro other block
      exact formulaDirectApart (formulaWeight inj row.unit source cost regular)
  · intro active
    have own : m.owner = some q.key := by simp [mode,active]
    have clear := snap.clear q.key own
    simp only [save,focus,Focus.expect,Address.stored,Address.value,k,own] at clear saved
    rw [unit]
    exact ⟨clear,saved.1⟩
  · intro plain
    have off : m.owner = none := by simp [mode,plain]
    have miss := absent p inj uniq mem hit cost off
    simp only [save,focus,Focus.expect,Address.stored,Address.value,k,off] at saved
    rw [unit]
    exact ⟨by simpa [m] using miss,saved⟩
  · intro plain
    exact ordinaryVacant p inj uniq mem hit (show m.owner = none by simp [mode,plain])

theorem SavedAddress.full (h : SavedAddress q e u st)
    (run : (Check.exprAt d e hint).run b = .ok (v,u)) : Committed q e u st := by
  have active := (((Pass.step d).exprAt e hint).run (b := true) run).record.symm.trans h.active
  exact ⟨h.unit,h.owner,⟨d,hint,b,v,active,.inl run⟩,h.mono,h.plain,h.noShadow⟩

/-- When the inner write is last, read it directly. In instance mode
the recorded key must be present to prevent fallback to a plain entry. -/
theorem SavedAddress.inner (h : SavedAddress q e u st)
    (finalState : c.st = st) (unit : c.unit = u.cur) (owner : c.key = q.key)
    (run : (Check.exprInnerAt (d+1) e hint).run b = .ok (v,u)) :
    RetainedSlot c u e.sp := by
  unfold RetainedSlot
  rw [Cx.tyAtRec,finalState,unit,owner]
  refine ⟨fun on => (h.mono on).1,?_⟩
  cases mode : (u.inMono || u.synthetic) with
  | false =>
    obtain ⟨miss,same⟩ := h.plain mode
    simp only [BodyStmt.TypeWrite.slot,mode,Bool.false_eq_true,↓reduceIte,miss,same]
    rfl
  | true =>
    have write := innerSlot run h.active
    rw [ite_eq_left mode] at write
    have present := write q.key h.owner (h.mono mode).1
    simp only [BodyStmt.TypeWrite.slot,mode,↓reduceIte,(h.mono mode).2,present]
    rfl

/-- Capture the intrinsic write without constructing an expectedV run.
The source occurrence is unique, so a live owner slot is empty before
the write and the conflicting-key branch cannot fire. -/
theorem snapshotInner {n : Nat} {m : Mode} (h : State (focus m e.sp) b)
    (active : b.record = true)
    (room : Room e.sp (BodyLimits.Occurrence.visit n (.expr e)) 1)
    (run : (Check.exprInnerAt (d+1) e hint).run b = .ok (v,u)) :
    Snapshot (focus m e.sp) u := by
  refine ⟨?_,(((Pass.step (d+1)).exprInnerAt e hint).run (b := true) run).record.trans active⟩
  exact atIntrinsic h ⟨rfl,rfl⟩ rfl rfl room run

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
