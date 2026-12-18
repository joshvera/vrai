import Pipeline.Surface.Tr.Whole.Records.CheckerEffects

/-! F0019, #440. A successful declaration pass stores values for all
constants, including imported constants and model assignments. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (M St ConstDef)
open BodyHistory
namespace ConstantRows
variable {s t : St} {α β : Type}

private def output (inv : β → St → Prop) (v : ForInStep β) (s : St) : Prop :=
  match v with
  | .yield x | .done x => inv x s

private theorem loop {xs : List α} {init z : β} {f : α → β → M (ForInStep β)}
    (run : (forIn xs init f).run s = .ok (z,t)) (inv : β → St → Prop) (start : inv init s)
    (keep : ∀ x ∈ xs, ∀ b a, inv b a → ∀ y u, (f x b).run a = .ok (y,u) → output inv y u) :
    inv z t := by
  induction xs generalizing init s with
  | nil => rw [List.forIn_nil] at run; cases run; exact start
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨y,u,first,more⟩ := bindRun run
    have next := keep x (.head _) init s start y u first
    cases y with
    | done val => cases more; exact next
    | yield val => exact ih more next (fun v mem => keep v (.tail _ mem))

private theorem mapRows {xs : List α} {ys : List β} {f : α → M β}
    (run : (xs.mapM f).run s = .ok (ys,t)) (valid : β → Prop)
    (row : ∀ x a y b, (f x).run a = .ok (y,b) → a = b ∧ valid y) :
    s = t ∧ ∀ y ∈ ys, valid y := by
  induction xs generalizing s ys with
  | nil => rw [List.mapM_nil] at run; cases run; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨y,b,one,rest⟩ := bindRun run
    obtain ⟨ys,z,more,last⟩ := bindRun rest
    cases last
    obtain ⟨same,good⟩ := row _ _ _ _ one
    exact ⟨same.trans (ih more).1,List.forall_mem_cons.mpr ⟨good,(ih more).2⟩⟩

/-- Record the three sources and the exact installed key of a checked assignment. A given belongs
to the importing unit, independently of which file declares the name. -/
inductive Origin (s : BodyLimits.Cache.Source) : Nat → Expr → String → Prop where
  | inline {u : Nat} {item : ConstItem} {x : Expr}
      (valid : u < s.units.size) (decl : item ∈ Check.constItems s.units[u]!.file)
      (value : item.value = some x) : Origin s u x (s.units[u]!.pre ++ item.name.text)
  | model {n : Ident} {x : Expr} {sp} (setting : ModelEntry.const n x sp ∈ s.model.entries) :
      Origin s 0 x (s.units[0]!.pre ++ n.text)
  | imported {u i : Nat} {imp : UseItem} {n : Ident} {x : Expr} {sp}
      (valid : u < s.units.size) (link : s.units[u]!.used = some (imp,i))
      (binding : Given.const n x sp ∈ imp.givens) : Origin s i x (s.units[u]!.pre ++ n.text)

private theorem givenOrigin {name x u} (valid : u < s.units.size)
    (h : (Check.givenConst name).run {s with cur := u} = .ok (x,t)) :
    t = {s with cur := u} ∧ Origin (BodyLimits.Cache.source s) x.2 x.1 (s.units[u]!.pre ++ name.text) := by
  unfold Check.givenConst at h
  simp only [Check.unit,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at h
  split at h
  · obtain ⟨y,b,run,last⟩ := bindRun h
    rename_i imp parent used
    have saved : b = {s with cur := u} ∧
        ∀ r, y.1 = some r → Origin (BodyLimits.Cache.source s) r.2 r.1 (s.units[u]!.pre ++ name.text) := by
      refine loop run (fun z a => a = {s with cur := u} ∧
          ∀ r, z.1 = some r → Origin (BodyLimits.Cache.source s) r.2 r.1 (s.units[u]!.pre ++ name.text))
        ⟨rfl,by simp⟩ ?_
      intro g mem _ a prev _ _ one
      cases prev.1
      cases g with
      | type => cases one; exact ⟨rfl,by simp⟩
      | const n v sp =>
        dsimp only at one
        split at one
        · cases one
          refine ⟨rfl,?_⟩
          intro r eq
          cases eq
          rw [← eq_of_beq (show (n.text == name.text) = true from by assumption)]
          exact .imported valid used mem
        · cases one; exact ⟨rfl,by simp⟩
    split at last
    · cases last; exact ⟨saved.1,saved.2 _ (by assumption)⟩
    · contradiction
  · contradiction

/-- As for an imported constant, the unit that supplies a type is
the parent. Retain the selected argument for the alias source proof. -/
theorem givenTypeSource {name x} (h : (Check.givenType name).run s = .ok (x,t)) :
    t = s ∧ ∃ imp n sp, s.units[s.cur]!.used = some (imp,x.2) ∧
      Given.type n x.1 sp ∈ imp.givens ∧ n.text = name.text := by
  unfold Check.givenType at h
  simp only [Check.unit,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at h
  split at h
  · obtain ⟨y,b,run,last⟩ := bindRun h
    rename_i imp parent used
    let fits := fun (r : TypeExpr × Nat) =>
      r.2 = parent ∧ ∃ n sp, Given.type n r.1 sp ∈ imp.givens ∧ n.text = name.text
    have saved : b = s ∧ ∀ r, y.1 = some r → fits r := by
      refine loop run (fun z a => a = s ∧ ∀ r, z.1 = some r → fits r) ⟨rfl,by simp⟩ ?_
      intro g mem _ a prev _ _ one
      cases prev.1
      cases g with
      | const => cases one; exact ⟨rfl,by simp⟩
      | type n te sp =>
        dsimp only at one
        split at one
        · cases one
          refine ⟨rfl,?_⟩
          intro r eq
          cases eq
          exact ⟨rfl,n,sp,mem,eq_of_beq (by assumption)⟩
        · cases one; exact ⟨rfl,by simp⟩
    split at last
    · cases last
      obtain ⟨eq,n,sp,mem,txt⟩ := saved.2 _ (by assumption)
      exact ⟨saved.1,imp,n,sp,by rw [eq]; exact used,mem,txt⟩
    · contradiction
  · contradiction

private theorem lookupOrigin {src : BodyLimits.Cache.Source} {names : List (String × Expr)}
    {k : String} {x : Expr}
    (all : ∀ p ∈ names, Origin src 0 p.2 (src.units[0]!.pre ++ p.1))
    (found : names.lookup k = some x) : Origin src 0 x (src.units[0]!.pre ++ k) := by
  induction names with
  | nil => contradiction
  | cons a as ih =>
    rw [List.lookup_cons] at found
    split at found
    · rename_i eq
      cases found
      have hit := all _ (.head _)
      simpa [eq_of_beq eq] using hit
    · exact ih (fun p m => all _ (.tail _ m)) found

def Sourced (s : St) (key : String) (d : ConstDef) :=
  ∃ x, d.value = some x ∧ Origin (BodyLimits.Cache.source s) d.valueUnit x key

def Sources (s a : St) := ∀ k d, a.consts.get? k = some d → Sourced s k d

/-- The type is always read in the declaring file, even when the
assignment comes from a model or an importing unit. -/
def DeclaredIn (src : BodyLimits.Cache.Source) (key : String) (d : ConstDef) :=
  d.unit < src.units.size ∧ d.item ∈ Check.constItems src.units[d.unit]!.file ∧
    key = src.units[d.unit]!.pre ++ d.item.name.text

def InstalledRows (s a : St) := ∀ k d, a.consts.get? k = some d →
  s.consts.get? k = some d ∨
    Sourced s k d ∧ DeclaredIn (BodyLimits.Cache.source s) k d

private def Filled (s : St) (defs : Array (String × ConstDef)) := ∀ p ∈ defs,
  Sourced s p.1 p.2 ∧ DeclaredIn (BodyLimits.Cache.source s) p.1 p.2

def Assigned (s : St) := ∀ k d, s.consts.get? k = some d → d.value.isSome = true

/-- Every value reachable through a constant lookup has a scheduled check. -/
def Scheduled (s : St) := ∀ k d, s.consts.get? k = some d → k ∈ s.constOrder

set_option maxHeartbeats 1800000 in
/-- The assignment and dependency loops never change the table. The
final loop inserts only indices drawn from the collected definitions. -/
theorem scheduleWithRows (h : (Check.declareConsts false).run s = .ok ((),t)) :
    t = {s with consts := t.consts, constOrder := t.constOrder} ∧
      (Assigned s → Assigned t) ∧ (Scheduled s → Scheduled t) ∧ InstalledRows s t := by
  unfold Check.declareConsts at h
  rw [StateT.run_bind,StateT.run_get,pure_bind] at h
  obtain ⟨given,a,inputs,h⟩ := bindRun h
  obtain ⟨defs,b,rows,h⟩ := bindRun h
  obtain ⟨deps,c,links,h⟩ := bindRun h
  obtain ⟨result,d,order,h⟩ := bindRun h
  have init : a = s ∧ ∀ p ∈ given, Origin (BodyLimits.Cache.source s) 0 p.2 (s.units[0]!.pre ++ p.1) := by
    refine loop inputs (fun xs u => u = s ∧ ∀ p ∈ xs, Origin (BodyLimits.Cache.source s) 0 p.2 (s.units[0]!.pre ++ p.1)) ⟨rfl,by simp⟩ ?_
    intro e mem _ a old _ _ one
    cases old.1
    dsimp only at one
    split at one
    · split at one <;> try contradiction
      split at one <;> try contradiction
      split at one <;> try contradiction
      cases one
      refine ⟨rfl,?_⟩
      intro p added
      rcases List.mem_append.mp added with h | h
      · exact old.2 p h
      · cases List.mem_singleton.mp h
        exact .model mem
    · cases one; exact old
  obtain ⟨same,model⟩ := init
  subst a
  -- Each unit contributes only initialized rows. Failed imports abort.
  have collected : Filled s defs ∧ b = s := by
    refine loop rows (fun ds t => Filled s ds ∧ t = s) ⟨by simp [Filled],rfl⟩ ?_
    intro uidx range xs q old y u run
    have valid := List.mem_range.mp range
    have eq := old.2
    subst q
    obtain ⟨ds,f,localRun,last⟩ := bindRun run
    obtain ⟨z,items,rfl⟩ := Pass.inUnitEffect localRun
    cases last
    obtain ⟨_,_,unit,items⟩ := bindRun items
    cases unit
    obtain ⟨pairs,endUnit,push,done⟩ := bindRun items
    cases done
    have added : z = {s with cur := uidx} ∧ Filled s pairs.1 := by
      refine loop push (fun p v => v = {s with cur := uidx} ∧ Filled s p.1) ⟨rfl,by simp [Filled]⟩ ?_
      intro item decl pair a good val v one
      have eq := good.1
      subst a
      dsimp only at one
      split at one
      · contradiction
      split at one
      case' h_2 =>
        split at one
        case' isTrue =>
          obtain ⟨_,inner,imported,rest⟩ := bindRun one
          obtain ⟨same,parent⟩ := givenOrigin valid imported
          subst inner
          clear one
          have one := rest
        case' isFalse =>
          have zero : uidx = 0 := by simpa using (show ¬(uidx != 0) = true from by assumption)
          split at one
          case h_2 =>
            obtain ⟨_,_,_,rest⟩ := bindRun one
            obtain ⟨_,_,_,err⟩ := bindRun rest
            split at err <;> contradiction
      all_goals
        cases one
        refine ⟨good.1,?_⟩
        intro p mem
        rcases Array.mem_push.mp mem with prev | rfl
        · exact good.2 _ prev
        · refine ⟨⟨_,rfl,?_⟩,valid,decl,rfl⟩
          first
          | exact Origin.inline valid decl (by assumption)
          | exact parent
          | dsimp only; rw [zero]; exact lookupOrigin model (by assumption)
    obtain ⟨rfl,filled⟩ := added
    refine ⟨?_,old.2⟩
    intro p mem
    rcases Array.mem_append.mp mem with left | right
    · exact old.1 _ left
    · exact filled _ right

  -- Every dependency is filtered from the range of declaration indices.
  have bound : b = c ∧ ∀ ys ∈ deps, ∀ j ∈ ys, j < defs.size := by
    rw [Array.mapM_eq_mapM_toList,← bind_pure_comp] at links
    obtain ⟨xs,_,run,last⟩ := bindRun links
    cases last
    suffices h : b = c ∧ ∀ ys ∈ xs, ∀ j ∈ ys, j < defs.size by simpa using h
    apply mapRows run
    intro x a y b row
    cases x
    obtain ⟨_,_,mapRun,endRow⟩ := bindRun row
    cases mapRun
    cases endRow
    refine ⟨rfl,?_⟩
    exact fun j mem => by simpa using List.mem_range.mp (List.mem_filter.mp mem).1
  obtain ⟨rfl,bounded⟩ := bound
  -- Maintain the same bound for both the DFS stack and the output order.
  have ready : b = d ∧ ∀ j ∈ result.2, j < defs.size := by
    refine loop order (fun a t => b = t ∧ ∀ j ∈ a.2, j < defs.size) (by simp) ?_
    intro i hi b a old y u run
    obtain ⟨r,f,inner,more⟩ := bindRun run
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at inner
    have got := loop inner (fun z t => a = t ∧ (∀ j ∈ z.2.1, j < defs.size) ∧
        ∀ pair ∈ z.2.2.1, pair.1 < defs.size) ⟨rfl,old.2,by simp [List.mem_range.mp hi]⟩
    have valid : a = f ∧ ∀ j ∈ r.2.1, j < defs.size := by
      apply (fun ok => And.intro (got ok).1 (got ok).2.1)
      intro _ _ q v safe step w one
      obtain ⟨same,ordered,stack⟩ := safe
      dsimp only at one
      split at one
      · cases one; exact ⟨same,ordered,stack⟩
      · rename_i j done tail eq
        rw [eq,List.forall_mem_cons] at stack
        split at one
        · cases one
          refine ⟨same,?_,stack.2⟩
          intro k mem
          rcases Array.mem_push.mp mem with prev | rfl
          · exact ordered _ prev
          · exact stack.1
        split at one
        · cases one; exact ⟨same,ordered,stack.2⟩
        · contradiction
        · cases one
          refine ⟨same,ordered,?_⟩
          simp only [Bool.false_eq_true,↓reduceIte,List.forall_mem_cons,List.forall_mem_append]
          refine ⟨stack.1,?_,stack.2⟩
          intro pair mem
          obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
          by_cases hj : j < deps.size
          · rw [getElem!_pos deps j hj] at hk
            exact bounded _ (Array.getElem_mem hj) k hk
          · rw [getElem!_neg deps j hj] at hk
            contradiction
    dsimp only at more
    split at more
    · cases more; exact ⟨old.1.trans valid.1,valid.2⟩
    · contradiction
  -- Consequently the partial indexing operation never selects a default.
  obtain ⟨rfl,indices⟩ := ready
  obtain ⟨_,_,inserted,done⟩ := bindRun h
  cases done
  rw [← Array.forIn_toList] at inserted
  refine loop inserted (fun _ state =>
    state = {s with consts := state.consts, constOrder := state.constOrder} ∧
      (Assigned s → Assigned state) ∧ (Scheduled s → Scheduled state) ∧
      InstalledRows s state) ?_ ?_
  · rw [collected.2]; exact ⟨rfl,id,id,fun _ _ hit => .inl hit⟩
  intro i mem _ a prev y u save
  have lt := indices i (by simpa using mem)
  dsimp only at save
  rw [getElem!_pos defs i lt] at save
  cases save
  refine ⟨?_,?_,?_,?_⟩
  · exact congrArg (fun r : St =>
      {r with consts := a.consts.insert defs[i].1 defs[i].2,
              constOrder := a.constOrder ++ [defs[i].1]}) prev.1
  · intro valid k row hit
    simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert] at hit
    split at hit
    · cases hit
      obtain ⟨x,val,_⟩ := (collected.1 _ (Array.getElem_mem lt)).1
      rw [val]; rfl
    · exact prev.2.1 valid k row hit
  · intro valid k row hit
    simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert] at hit
    apply List.mem_append.mpr
    split at hit
    · rename_i eq
      exact .inr (List.mem_singleton.mpr (eq_of_beq eq).symm)
    · exact .inl (prev.2.2.1 valid k row hit)
  · intro k row hit
    simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert] at hit
    split at hit
    · rename_i eq
      cases hit
      right
      rw [← eq_of_beq eq]
      exact collected.1 _ (Array.getElem_mem lt)
    · exact prev.2.2.2 k row hit

theorem scheduleWithOrigins (h : (Check.declareConsts false).run s = .ok ((),t)) :
    t = {s with consts := t.consts, constOrder := t.constOrder} ∧
      (Assigned s → Assigned t) ∧ (Scheduled s → Scheduled t) ∧ (Sources s s → Sources s t) := by
  obtain ⟨frame,assigned,listed,rows⟩ := scheduleWithRows h
  refine ⟨frame,assigned,listed,?_⟩
  intro prior k d hit
  exact (rows k d hit).elim (prior k d) And.left

theorem schedule (h : (Check.declareConsts false).run s = .ok ((),t)) :
    t = {s with consts := t.consts, constOrder := t.constOrder} ∧
      (Assigned s → Assigned t) ∧ (Scheduled s → Scheduled t) := by
  obtain ⟨frame,assigned,listed,_⟩ := scheduleWithOrigins h
  exact ⟨frame,assigned,listed⟩

theorem install (h : (Check.declareConsts false).run s = .ok ((),t)) :
    t = {s with consts := t.consts, constOrder := t.constOrder} ∧
      (Assigned s → Assigned t) :=
  ⟨(schedule h).1,(schedule h).2.1⟩

theorem declared (prior : Assigned s) (h : (Check.declareConsts false).run s = .ok ((),t)) :
    Assigned t := (install h).2 prior

end ConstantRows
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
