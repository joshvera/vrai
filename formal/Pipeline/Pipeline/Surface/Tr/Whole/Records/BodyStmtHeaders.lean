import Pipeline.Surface.Tr.Whole.Records.BodyStmtOrdinary
import Pipeline.Surface.Tr.Whole.Records.BodyStmtLogVisit

/-! F0019, #440. Ordinary headers and instance registration use
opposite branches of the checker's impl classification. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Sites
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence

variable {s st : St} {g : Graph} {m : String} {w : History g m st}
  {rs : BodyLimits.RequestRoots st} {v : Visit} {k : Key} {f : FnItem}

/-- A direct header's owner passed the actual filter in fnItems. -/
def DirectOwner (s : St) (f : FnItem) (x : Item) : Prop :=
  f ∈ functions x ∧ ∀ i, x = .impl i → (Check.monoImpl i).run s = .ok (false,s)

private theorem headerLoop {xs : List Item} {hs out : List Header} {t}
    {step : Item → List Header → M (ForInStep (List Header))}
    (one : ∀ x a b z, (step x a).run s = .ok (b,z) →
      z = s ∧ ∃ next, b = .yield next ∧
        (f ∈ next.map (·.2.2) → f ∈ a.map (·.2.2) ∨ DirectOwner s f x))
    (run : (forIn xs hs step).run s = .ok (out,t))
    (mem : f ∈ out.map (·.2.2)) :
    f ∈ hs.map (·.2.2) ∨ ∃ x ∈ xs, DirectOwner s f x := by
  induction xs generalizing hs with
  | nil => rw [List.forIn_nil] at run; cases run; exact .inl mem
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨_,_,first,rest⟩ := bindRun run
    obtain ⟨rfl,next,rfl,cut⟩ := one _ _ _ _ first
    rcases ih rest with head | ⟨i,inside,origin⟩
    · exact (cut head).imp_right fun h => ⟨x,.head _,h⟩
    · exact .inr ⟨i,.tail _ inside,origin⟩

private theorem monoRead {i t b} (run : (Check.monoImpl i).run s = .ok (b,t)) : t = s := by
  unfold Check.monoImpl Check.builtinHead Check.q Check.unit at run
  repeat' first | (cases run; rfl) | split at run |
    simp only [StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind] at run

theorem directOwner {u : Nat} (mem : f ∈ (Pass.items st u).map (·.2.2)) :
    ∃ x ∈ st.units[u]!.file.items, DirectOwner {st with cur := u} f x := by
  have run := Pass.itemsRun {st with cur := u}
  unfold Check.fnItems at run
  obtain ⟨_,_,read,h⟩ := bindRun run
  cases read
  obtain ⟨_,_,loop,last⟩ := bindRun h
  cases last
  refine (headerLoop ?_ loop mem).resolve_left (by simp)
  intro x a b z one
  cases x <;> dsimp only at one
  case fn g =>
    cases one
    exact ⟨rfl,_,rfl,by simp [DirectOwner,functions]⟩
  case impl i =>
    obtain ⟨flag,_,check,part⟩ := bindRun one
    cases monoRead check
    cases flag <;> cases part
    · exact ⟨rfl,_,rfl,by simp [DirectOwner,functions,Function.comp_def,check]⟩
    · exact ⟨rfl,_,rfl,Or.inl⟩
  case struct r =>
    split at one <;> cases one
    · exact ⟨rfl,_,rfl,by simp [DirectOwner,functions,Function.comp_def]⟩
    · exact ⟨rfl,_,rfl,Or.inl⟩
  all_goals cases one; exact ⟨rfl,_,rfl,Or.inl⟩

theorem directHeader (mem : v ∈ w.visits) (plain : Slots.generated v.job = false) :
    v.job.item ∈ (Pass.items st (home v.job)).map (·.2.2) := by
  obtain ⟨p⟩ := phases w
  rw [p.visits,List.append_assoc] at mem
  rcases List.mem_append.mp mem with ordinary | queued
  · have jobs := Pass.direct p.calls
    have env := jobs.effect.toEffect.env.trans (Pass.logs p).1.env
    have pos := List.mem_map_of_mem (f := Visit.job) ordinary
    rw [jobs.jobs] at pos
    obtain ⟨j,h,eq⟩ := List.mem_map.mp pos
    obtain ⟨u,_,slot⟩ := List.mem_flatMap.mp h
    obtain ⟨a,found,rfl⟩ := List.mem_map.mp slot
    rw [← eq,env.itemsEq]
    exact List.mem_map_of_mem (f := fun h : Header => h.2.2) found
  · have gen := ((queueOrder p).methods v queued).1
    rw [plain] at gen
    contradiction

/-- A registered method needs the positive result of monoImpl at
its source. Source membership alone also admits concrete impls. -/
def InstanceSource (st : St) (u : Nat) (f : FnItem) : Prop :=
  u < st.units.size ∧ ∃ i, Item.impl i ∈ st.units[u]!.file.items ∧ f ∈ i.items ∧
    (Check.monoImpl i).run {st with cur := u} = .ok (true,{st with cur := u})

theorem instanceSeparate {u : Nat} (inj : BodyLimits.SpanInjective st)
    (paid : AtLeast k (bodySites f) 1) (origin : InstanceSource st u f) :
    f ∉ (Pass.items st u).map (·.2.2) := by
  obtain ⟨lt,i,mem,method,mono⟩ := origin
  intro header
  obtain ⟨x,h,src,filter⟩ := directOwner header
  have same := uniqueOwner inj lt paid h mem src method
  rw [filter i same] at mono
  cases (Prod.mk.inj (Except.ok.inj mono)).1

theorem instanceNeighbor {u : Nat} (selected : BodyLimits.roots st = .ok rs)
    (paid : AtLeast k (bodySites f) 1) (origin : InstanceSource st u f)
    (mem : v ∈ w.visits) (plain : Slots.generated v.job = false)
    (unit : home v.job = u) : AtMost k (bodySites v.job.item) 0 := by
  subst u
  have inj := BodyLimits.roots_spanInjective selected
  have ne : v.job.item ≠ f := by
    intro eq
    have header := directHeader mem plain
    rw [eq] at header
    exact instanceSeparate inj paid origin header
  obtain ⟨lt,i,decl,method,_⟩ := origin
  have src : f ∈ sourceFns st (home v.job) := List.mem_flatMap.mpr ⟨_,decl,method⟩
  obtain ⟨p⟩ := phases w
  exact otherSource (outside inj lt src paid)
    (lines p (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem).source ne

/-- Either registration path fixes the same positive classification
when the ordinary headers are recomputed in the final environment. -/
theorem instanceSource {i : ImplItem} {t : St}
    (env : Pass.Env s st) (src : Pass.HasImpl s.units s.cur i) (method : f ∈ i.items)
    (reg : (Check.builtinHead i).run s = .ok (true,t) ∨
      (Check.monoImpl i).run s = .ok (true,t)) : InstanceSource st s.cur f := by
  have mono : (Check.monoImpl i).run s = .ok (true,s) := by
    rcases reg with builtin | mono
    · unfold Check.monoImpl
      rw [StateT.run_bind,builtin,okBind]
      have eq : t = s := by
        unfold Check.builtinHead Check.q Check.unit at builtin
        repeat' first | rfl | cases builtin | split at builtin |
          simp only [StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind] at builtin
      subst t
      rfl
    · rwa [monoRead mono] at mono
  refine ⟨by rw [env.units]; exact src.1,i,by rw [env.units]; exact src.2,method,?_⟩
  generalize z : {st with cur := s.cur} = a
  have units : a.units = s.units := by rw [← z]; exact env.units
  have unit : a.cur = s.cur := by rw [← z]
  have names : a.names = s.names := by rw [← z]; exact env.names
  have generic : a.genericStructs = s.genericStructs := by rw [← z]; exact env.generic
  have heads : ∃ b, (Check.builtinHead i).run s = .ok (b,s) ∧
      (Check.builtinHead i).run a = .ok (b,a) := by
    unfold Check.builtinHead
    split
    · exact ⟨_,rfl,rfl⟩
    split
    · exact ⟨_,rfl,rfl⟩
    unfold Check.q Check.unit
    simp only [StateT.run_bind,StateT.run_pure,StateT.run_get,pure_bind,unit,names,units]
    split <;> exact ⟨_,rfl,rfl⟩
  obtain ⟨b,l,r⟩ := heads
  unfold Check.monoImpl at mono ⊢
  rw [StateT.run_bind,l,okBind] at mono
  rw [StateT.run_bind,r,okBind]
  unfold Check.q Check.unit at mono ⊢
  simp only [StateT.run_bind,StateT.run_pure,StateT.run_get,pure_bind,unit,generic,units] at mono ⊢
  rw [(Prod.mk.inj (Except.ok.inj mono)).1]
  rfl

theorem queuedSource (p : Phases w)
    (start : Registry.Sources (InstanceSource st) p.declared)
    (mem : v ∈ w.visits) (gen : Slots.generated v.job = true) :
    InstanceSource st (home v.job) v.job.item := by
  rw [p.visits,List.append_assoc] at mem
  rcases List.mem_append.mp mem with direct | queue
  · have pos := List.mem_map_of_mem (f := Visit.job) direct
    rw [(Pass.direct p.calls).jobs] at pos
    obtain ⟨_,_,job⟩ := List.mem_map.mp pos
    rw [← job] at gen
    contradiction
  · have steps : ∀ v ∈ w.visits, Registry.Keep v.before v.after :=
      fun v h => (Log.visitLog (w.completed v h)).origins
    have model := (show Log.Safe (Check.inUnit 0 (Check.lowerModel false)) from
      fun b _ => Log.Safe.inUnit (Log.Safe.lowerModel _ b)).run p.model
    obtain ⟨mb,eq,src⟩ := Registry.Sources.visits p start steps (model.origins rfl) v queue
    rw [eq]
    exact src

/-- In both scheduling modes any other direct visit is disjoint.
An instance visit can reuse the same syntax in its own table. -/
theorem neighbors {i q pre pat ann e s xs tail loc sp recv args}
    (selected : BodyLimits.roots st = .ok rs) (p : Phases w)
    (start : Registry.Sources (InstanceSource st) p.declared)
    (atQ : At w i q) (site : Calls.CallSite e sp recv args)
    (body : q.item.body = .mk (pre ++ .let_ pat ann e s :: xs) tail loc) :
    ∃ v, w.visits[i]? = some v ∧ blockAt v = some q ∧
      w.visits = w.visits.take i ++ v :: w.visits.drop (i+1) ∧
      ∀ u ∈ w.visits.take i ++ w.visits.drop (i+1),
        Slots.generated u.job = false → home u.job = home v.job →
        AtMost (resolution sp) (bodySites u.job.item) 0 := by
  obtain ⟨v,pos,hit,cut,ordinary⟩ := directNeighbors selected atQ site body
  refine ⟨v,pos,hit,cut,?_⟩
  cases gen : Slots.generated v.job with
  | false => exact ordinary gen
  | true =>
    have mem := List.mem_of_getElem? pos
    have src := queuedSource p start mem gen
    have row := lines p (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
    rw [← (row.block _ hit).2.1] at src
    intro u other plain unit
    apply instanceNeighbor selected (reservedBody site body) src _ plain unit (w := w)
    rw [cut]
    exact List.mem_append.mpr ((List.mem_append.mp other).imp_right fun h => .tail _ h)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Sites
