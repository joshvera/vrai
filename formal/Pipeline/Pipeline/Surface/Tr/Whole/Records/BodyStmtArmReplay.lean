import Pipeline.Surface.Tr.Whole.Records.BodyStmtArmScope

/-! F0019, #440. Select a checked alternative with enough depth
for the exact pattern visit made by the ordered translator. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs.Sibling
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory
open BodyHistory.Index (Good Bound)
open BodyHistory.Pass (Tables)

variable {b z a first : St} {d : Nat} {t : Check.Ty}
  {p : _root_.Surface.Pattern} {ps : List _root_.Surface.Pattern}

theorem Visits.restores (steps : Visits d t first ps b z) :
    b.body.scopes = z.body.scopes ∧ Tables b z := by
  induction steps with
  | nil => exact ⟨rfl,(Pass.Progress.refl (b := true) _).tables rfl⟩
  | cons enter check _ leave _ ih =>
    have safe := ((Pass.Safe.enter.progress (b := true) enter).trans
      ((((Pass.step d).patternAt _ _ _).progress check).trans (Pass.Safe.leave.progress leave)))
    refine ⟨?_,(safe.tables rfl).trans ih.2⟩
    cases enter
    cases leave
    exact (patternFrame check).2.symm.trans ih.1

theorem Visits.select (steps : Visits d t first ps b z) (mem : p ∈ ps)
    (state : Index.State (Index.extent b) b) (ty : Good (Index.extent b) t) :
    ∃ s v u, header s = header b ∧ locals s = [] ∧
      (Check.patternAt d p t none).run s = .ok (v,u) ∧ Agrees u first ∧
      Index.State (Index.extent s) s ∧ Good (Index.extent s) t ∧ Tables u z := by
  induction steps with
  | nil => contradiction
  | cons enter check agree leave rest ih =>
    obtain ⟨le,valid,_⟩ := Index.Safe.enter (Index.Extent.refl _) state enter
    have input := Bound.more le ty
    rcases List.mem_cons.mp mem with rfl | later
    · refine ⟨_,_,_,?_,?_,check,agree,valid,input,
        (Pass.Safe.leave.tables leave).trans rest.restores.2⟩
      all_goals cases enter; rfl
    obtain ⟨l₂,s₂,_⟩ := (Index.step d).patternAt _ _ none input Good.none
      (Index.Extent.refl _) valid check
    obtain ⟨l₃,s₃,_⟩ := Index.Safe.leave (Index.Extent.refl _) s₂ leave
    obtain ⟨s,v,u,home,more⟩ := ih later s₃ (Bound.more l₃ (Bound.more l₂ input))
    cases enter
    cases leave
    exact ⟨s,v,u,home.trans (patternFrame check).1,more⟩

theorem chosen {q qs sp ip}
    (run : (Check.patternAt (d+1) (.mk (.or (q::qs)) sp) t none).run b = .ok (ip,z))
    (empty : locals b = []) (mem : p ∈ q::qs)
    (state : Index.State (Index.extent b) b) (ty : Good (Index.extent b) t) :
    ∃ s v u, header s = header b ∧ locals s = [] ∧
      (Check.patternAt d p t none).run s = .ok (v,u) ∧ Agrees u z ∧
      Index.State (Index.extent s) s ∧ Good (Index.extent s) t ∧ Tables u z := by
  obtain ⟨v,u,head,rest⟩ := visits empty run
  obtain ⟨same,post⟩ := rest.restores
  have keep : Agrees u z := by unfold Agrees locals; rw [same]; exact fun _ => rfl
  rcases List.mem_cons.mp mem with rfl | later
  · exact ⟨b,v,u,rfl,empty,head,keep,state,ty,post⟩
  obtain ⟨le,valid,_⟩ := (Index.step d).patternAt _ _ none ty Good.none
    (Index.Extent.refl _) state head
  obtain ⟨s,x,m,home,blank,check,agree,ok⟩ := rest.select later valid (Bound.more le ty)
  exact ⟨s,x,m,home.trans (patternFrame head).1,blank,check,agree.trans keep,ok⟩

/-- Passing an earlier queue item and expanding the current pattern
both cost fuel. Only expansion moves to a deeper pattern check. -/
inductive Route (leaf : _root_.Surface.Pattern) (k : Nat) :
    Nat → _root_.Surface.Pattern → Prop where
  | here : Route leaf k (k+1) leaf
  | skip {n p} (rest : Route leaf k n p) : Route leaf k (n+1) p
  | expand {n p ps sp} (pick : p ∈ ps) (child : Route leaf k n p) :
      Route leaf k (n+1) (.mk (.or ps) sp)

variable {leaf : _root_.Surface.Pattern} {k n : Nat}

theorem Route.source (path : Route leaf k n p) :
    k < n ∧ BodyLayout.ArmPlan.Alternative p leaf := by
  induction path with
  | here => exact ⟨Nat.lt_succ_self _,.here⟩
  | skip _ ih => exact ⟨Nat.lt_succ_of_lt ih.1,ih.2⟩
  | expand pick _ ih => exact ⟨Nat.lt_succ_of_lt ih.1,.or pick ih.2⟩

/-- The unordered search also follows disjunctions. Carry its spare
checker depth to the leaf without charging for skipped queue heads. -/
theorem Route.visit {ip} {extra : Nat} {st : St}
    (path : Route leaf k n p) (empty : locals b = [])
    (run : (Check.patternAt d p t none).run b = .ok (ip,z)) (room : n + extra ≤ d)
    (valid : Index.State (Index.extent b) b) (input : Good (Index.extent b) t)
    (post : Tables z st) :
    ∃ j s v u, k+1+extra ≤ j ∧ header s = header b ∧ locals s = [] ∧
      (Check.patternAt j leaf t none).run s = .ok (v,u) ∧
      Index.State (Index.extent s) s ∧ Good (Index.extent s) t ∧ Tables u st ∧ Agrees u z := by
  induction path generalizing d b ip z with
  | here => exact ⟨d,b,ip,z,room,rfl,empty,run,valid,input,post,fun _ => rfl⟩
  | skip _ ih => exact ih empty run (by omega) valid input post
  | @expand n child ps sp pick _ ih =>
    cases ps with
    | nil => contradiction
    | cons q qs =>
      cases d with
      | zero => omega
      | succ d =>
        obtain ⟨s,x,m,ctx,blank,hit,agree,state,ty,later⟩ := chosen run empty pick valid input
        obtain ⟨j,f,v,u,lt,start,free,check,ok,good,after,eq⟩ :=
          ih blank hit (by omega) state ty (later.trans post)
        exact ⟨j,f,v,u,lt,start.trans ctx,free,check,ok,good,after,eq.trans agree⟩

theorem Route.checked {ip} {c : Cx}
    (path : Route leaf k n p) (empty : locals b = [])
    (run : (Check.patternAt d p t none).run b = .ok (ip,z)) (room : n ≤ d)
    (valid : Index.State (Index.extent b) b) (input : Good (Index.extent b) t)
    (home : b.cur = c.unit) (post : Tables z c.st) (registry : Guard.Registry c.st)
    (unit : c.unit < c.st.units.size) (clear : c.st.opaqueTys = [])
    (scan : BodyLimits.pattern c false k t leaf = .ok ()) :
    ∃ j s v u, header s = header b ∧ locals s = [] ∧
      (Check.patternAt j leaf t none).run s = .ok (v,u) ∧ Guard.Lookups c j s leaf t ∧ Agrees u z := by
  obtain ⟨j,s,v,u,lt,start,free,hit,state,ty,later,agree⟩ :=
    path.visit (extra := 0) empty run room valid input post
  have cur : s.cur = b.cur := congrArg Prod.fst start
  have facts := Guard.orderedPrefixes registry state ty hit (cur.trans home) later
  exact ⟨j,s,v,u,start,free,hit,facts.lookups unit clear lt scan,agree⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs.Sibling
