import Pipeline.Surface.Tr.Whole.Records.BodyRecordProbes
import Pipeline.Surface.Tr.Whole.Records.BodyRecordActions

/-! F0019, #440. Invert the checked alternative loop. Later alternatives
start in a fresh scope and check against the first pattern's actual writes.
The count is taken before leave, never in the surrounding scope. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (M St IPat)
open BodyHistory (bindRun scopeRun)

abbrev Exports := List (String × Check.Ty)

def top (b : St) := b.body.scopes.head?.getD []

def exported (b m : St) : Exports :=
  ((top m).take ((top m).length - (top b).length)).map fun (x,t,_) => (x,t)

variable {b m z : St} {names : Exports} {d : Nat} {t : Check.Ty}
  {ps : List Pattern} {s : Span} {pat : IPat} {bound : Option Exports}

private def distinctNames (s : Span) (names xs : Exports) : M PUnit :=
  forIn xs PUnit.unit fun (name, _) _ => do
    if names.countP (·.1 == name) > 1 then Check.err s s!"alternative binds {name} twice"
    pure (.yield PUnit.unit)

private theorem distinctRun {xs : Exports}
    (h : (distinctNames s names xs).run b = .ok (PUnit.unit,m)) :
    m = b ∧ ∀ x ∈ xs, names.countP (·.1 == x.1) ≤ 1 := by
  induction xs with
  | nil => cases h; exact ⟨rfl,by simp⟩
  | cons pair xs ih =>
    obtain ⟨name,ty⟩ := pair
    simp only [distinctNames,List.forIn_cons] at h
    split at h
    · contradiction
    · rename_i ok
      simp only [pure_bind] at h
      obtain ⟨same,tail⟩ := ih h
      exact ⟨same,List.forall_mem_cons.mpr ⟨Nat.le_of_not_gt ok,tail⟩⟩

private def requireNames (s : Span) (actual : List (String × Check.Ty × Check.Opaque))
    (xs : Exports) : M PUnit :=
  forIn xs PUnit.unit fun (name, _) _ => do
    if actual.countP (·.1 == name) != 1 then
      Check.err s s!"every alternative must bind {name}, with one type"
    pure (.yield PUnit.unit)

private theorem requireRun {actual : List (String × Check.Ty × Check.Opaque)}
    (h : (requireNames s actual names).run b = .ok (PUnit.unit,m)) :
    m = b ∧ ∀ x ∈ names, actual.countP (·.1 == x.1) = 1 := by
  induction names with
  | nil => cases h; exact ⟨rfl,by simp⟩
  | cons pair xs ih =>
    obtain ⟨name,ty⟩ := pair
    simp only [requireNames,List.forIn_cons] at h
    split at h
    · contradiction
    · rename_i ok
      simp only [pure_bind] at h
      obtain ⟨same,tail⟩ := ih h
      exact ⟨same,List.forall_mem_cons.mpr ⟨by simpa using ok,tail⟩⟩

/-- A trace retains positions, including repeated equal alternatives. -/
inductive AlternativeRuns (d : Nat) (t : Check.Ty) (names : Exports) :
    St → List Pattern → List IPat → St → Prop where
  | done {b : St} : AlternativeRuns d t names b [] [] b
  | cons {b a u next z p result rest results}
      (enter : Check.enter.run b = .ok ((),a))
      (check : (Check.patternAt d p t (some names)).run a = .ok (result,u))
      (once : ∀ x ∈ names, (top u).countP (·.1 == x.1) = 1)
      (leave : Check.leave.run u = .ok ((),next))
      (later : AlternativeRuns d t names next rest results z) :
      AlternativeRuns d t names b (p::rest) (result::results) z

private def loopAlts (d : Nat) (t : Check.Ty) (names : Exports)
    (seen : List IPat) (ps : List Pattern) : M IPat := do
  let mut out := seen
  for alt in ps do
    let next ← Check.scope do
      let next ← Check.patternAt d alt t (some names)
      let actual := top (← get)
      for (name, _) in names do
        if actual.countP (·.1 == name) != 1 then
          Check.err alt.sp s!"every alternative must bind {name}, with one type"
      return next
    out := out ++ [next]
  return .or out

private theorem alternativesRun {seen : List IPat}
    (h : (loopAlts d t names seen ps).run b = .ok (pat,z)) :
    ∃ results, pat = .or (seen ++ results) ∧ AlternativeRuns d t names b ps results z := by
  induction ps generalizing b seen with
  | nil =>
    simp only [loopAlts,List.forIn_nil,pure_bind] at h
    cases h
    exact ⟨[],by rw [List.append_nil],.done⟩
  | cons p ps ih =>
    simp only [loopAlts,List.forIn_cons,bind_assoc] at h
    obtain ⟨r,next,head,tail⟩ := bindRun h
    simp only [pure_bind] at tail
    obtain ⟨a,y,enter,inside,leave⟩ := scopeRun head
    obtain ⟨result,u,check,rest⟩ := bindRun inside
    rw [StateT.run_bind,StateT.run_get,pure_bind] at rest
    obtain ⟨⟨⟩,w,counts,last⟩ := bindRun rest
    obtain ⟨same,once⟩ := requireRun (s := p.sp) (actual := top u) (names := names) counts
    subst w
    cases last
    obtain ⟨rs,eq,more⟩ := ih (b := next) (seen := seen ++ [r]) tail
    exact ⟨r::rs,by rw [eq,List.append_assoc] <;> rfl,.cons enter check once leave more⟩

set_option maxHeartbeats 1500000 in
theorem checkedAlternatives
    (run : (Check.patternAt (d+1) (.mk (.or ps) s) t bound).run b = .ok (pat,z)) :
    ∃ first m results, pat = .or (first :: results) ∧
      (Check.patternAt d ps.head! t bound).run b = .ok (first,m) ∧
      (∀ x ∈ exported b m, (exported b m).countP (·.1 == x.1) ≤ 1) ∧
      AlternativeRuns d t (exported b m) m ps.tail results z := by
  rw [Check.patternAt.eq_def] at run
  dsimp only at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨first,u,one,rest⟩ := bindRun run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at rest
  obtain ⟨⟨⟩,v,unique,later⟩ := bindRun rest
  obtain ⟨same,distinct⟩ := distinctRun (s := s) (names := exported b u) (xs := exported b u) unique
  subst v
  obtain ⟨results,eq,all⟩ := alternativesRun (ps := ps.tail) (seen := [first])
    (names := exported b u) (d := d) (t := t) later
  exact ⟨first,u,results,eq,one,distinct,all⟩

/-- Each later alternative supplies every exported name in its own
scope. The enclosing frame cannot supply a missing binding. -/
theorem AlternativeRuns.present {p : Pattern} {rest : List Pattern} {results : List IPat}
    (runs : AlternativeRuns d t names b (p::rest) (pat::results) z) :
    ∃ a u, Check.enter.run b = .ok ((),a) ∧ top a = [] ∧
      (Check.patternAt d p t (some names)).run a = .ok (pat,u) ∧
      ∀ x ∈ names, ∃ ty o, (x.1,ty,o) ∈ top u := by
  cases runs with
  | cons enter check once leave later =>
    refine ⟨_,_,enter,by cases enter; rfl,check,?_⟩
    intro x mem
    have positive := Nat.lt_of_lt_of_eq Nat.zero_lt_one (once x mem).symm
    obtain ⟨⟨name,ty,o⟩,hit,eq⟩ := List.countP_pos_iff.mp positive
    have same : name = x.1 := eq_of_beq eq
    subst name
    exact ⟨ty,o,hit⟩

open BodyStmt.Guard (bare probeThen)

private theorem leavePush (b : St) (w : BodyBindings.Write) :
    Check.leave.run (BodyBindings.push b w) = Check.leave.run b := by
  have eq : (BodyBindings.push b w).body.scopes.tail = b.body.scopes.tail := by
    unfold BodyBindings.push
    cases b.body.scopes <;> rfl
  exact congrArg (fun scopes =>
    (Except.ok ((),{ b with body := { b.body with scopes } }) : Except Check.Diag (Unit × St))) eq

/-- The binding branch of a later path checks its type against the
exported lookup before writing the name. The miss is at this visit. -/
theorem checkedBoundName {path : _root_.Surface.Path}
    (run : (Check.patternAt (d+1) (.mk (.path path) s) t (some names)).run b = .ok (pat,z))
    (miss : (bare d path t).run b = .ok (none,b)) :
    pat = .bind ∧ names.lookup (Check.pathText path) = some t ∧
      top z = (Check.pathText path,t,.none) :: top b ∧
      (Check.patternAt (d+1) (.mk (.path path) s) t none).run b = .ok (pat,z) ∧
      Check.leave.run z = Check.leave.run b := by
  rw [Check.patternAt.eq_def] at run
  obtain ⟨cs,u,read,flow⟩ := bindRun run
  clear run
  dsimp only at flow
  rw [probeThen] at flow
  obtain ⟨opt,m,probe,rest⟩ := bindRun flow
  have resolve : (bare d path t).run b = .ok (opt,m) := by
    rw [bare,StateT.run_bind,read]
    exact probe
  rw [miss] at resolve
  cases resolve
  dsimp only at rest
  obtain ⟨_,_,get,rest⟩ := bindRun rest
  cases get
  split at rest
  · obtain ⟨_,_,_,bad⟩ := bindRun rest
    contradiction
  rename_i short
  cases found : names.lookup (Check.pathText path) with
  | none => rw [found] at rest; contradiction
  | some ty =>
    simp only [found] at rest
    split at rest
    · rename_i equal
      have same : ty = t := eq_of_beq equal
      subst ty
      cases rest
      refine ⟨rfl,rfl,?_,?_,leavePush b ⟨.source (Check.pathText path),t,.none⟩⟩
      · change top (BodyBindings.push b ⟨.source (Check.pathText path),t,.none⟩) = _
        unfold top BodyBindings.push
        cases b.body.scopes <;> rfl
      · rw [Check.patternAt.eq_def,StateT.run_bind,read,BodyHistory.okBind]
        dsimp only
        rw [probeThen,StateT.run_bind,probe,BodyHistory.okBind]
        dsimp only
        rw [StateT.run_bind,StateT.run_get,pure_bind]
        simp only [short] <;> rfl
    · contradiction

/-- A later bare binder and the first alternative agree on all local
type reads. Neither the order nor the values of outer locals matter. -/
theorem AlternativeRuns.boundName {path : _root_.Surface.Path} {rest : List Pattern}
    {results : List IPat}
    (runs : AlternativeRuns (d+1) t names b (.mk (.path path) s :: rest) (pat::results) z)
    (miss : ∀ a, Check.enter.run b = .ok ((),a) → (bare d path t).run a = .ok (none,a)) :
    ∃ a u, Check.enter.run b = .ok ((),a) ∧
      (Check.patternAt (d+1) (.mk (.path path) s) t (some names)).run a = .ok (pat,u) ∧
      ∀ key, ((top u).lookup key).map Prod.fst = names.lookup key := by
  cases runs with
  | cons enter check once leave later =>
    obtain ⟨_,bound,write,_⟩ := checkedBoundName check (miss _ enter)
    refine ⟨_,_,enter,check,exportLookup once ?_⟩
    cases enter
    rw [write]
    intro y mem
    change y ∈ [(Check.pathText path,t,Check.Opaque.none)] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact bound

open BodyStmt.Guard (Each Lookups)
open TypedTLA (FnTyEnv TyEnv)

/-- The two lookups for a binder path must miss at this projection.
The next lookup starts after the preceding replayed checker result. -/
def ProductSites (c : Cx) : Nat → St → Pattern → Check.Ty → Prop
  | 0, _, _, _ => False
  | d+1, b, .mk k _, t =>
    match k with
    | .wild | .bool _ | .int _ => True
    | .path p => (bare d p t).run b = .ok (none,b) ∧ ctorOf c t p = .ok none
    | .tuple ps => ∃ ts, t = .tuple ts ∧ Each d (ProductSites c d) b (ps.zip ts)
    | _ => False

def TypedLocals (names : Exports) (b : St) : Prop :=
  ∀ y ∈ top b, names.lookup y.1 = some y.2.1

variable {c : Cx} {p : Pattern}

private def ReplayAt (c : Cx) (d : Nat) (names : Exports) : Prop :=
  ∀ {b p t pat z}, (Check.patternAt d p t (some names)).run b = .ok (pat,z) →
    ProductSites c d b p t → TypedLocals names b →
    (Check.patternAt d p t none).run b = .ok (pat,z) ∧
      Lookups c d b p t ∧ TypedLocals names z ∧ Check.leave.run z = Check.leave.run b

private theorem replayFields {pairs : List (Pattern × Check.Ty)} {pats : List IPat}
    (ih : ReplayAt c d names)
    (run : (pairs.mapM fun (q,t) => Check.patternAt d q t (some names)).run b = .ok (pats,z))
    (sites : Each d (ProductSites c d) b pairs) (typed : TypedLocals names b) :
    (pairs.mapM fun (q,t) => Check.patternAt d q t none).run b = .ok (pats,z) ∧
      Each d (Lookups c d) b pairs ∧ TypedLocals names z ∧ Check.leave.run z = Check.leave.run b := by
  induction pairs generalizing b pats with
  | nil => cases run; exact ⟨rfl,True.intro,typed,rfl⟩
  | cons pair pairs more =>
    obtain ⟨q,t⟩ := pair
    rw [List.mapM_cons] at run ⊢
    rw [Each] at sites ⊢
    obtain ⟨r,m,one,rest⟩ := bindRun run
    obtain ⟨rs,u,tail,last⟩ := bindRun rest
    cases last
    obtain ⟨head,lookup,after,firstDrop⟩ := ih one sites.1 typed
    obtain ⟨later,lookups,final,lastDrop⟩ := more tail (sites.2 r m head) after
    refine ⟨?_,⟨lookup,?_⟩,final,lastDrop.trans firstDrop⟩
    · rw [StateT.run_bind,head,BodyHistory.okBind,StateT.run_bind,later,BodyHistory.okBind] <;> rfl
    · intro other next check
      rw [head] at check
      cases check
      exact lookups

set_option maxHeartbeats 1500000 in
private theorem replayProduct (c : Cx) (names : Exports) (d : Nat) : ReplayAt c d names := by
  induction d with
  | zero => intro b p t pat z run sites; exact False.elim sites
  | succ d ih =>
    intro b p t pat z run sites typed
    obtain ⟨kind,s⟩ := p
    cases kind with
    | wild =>
      rw [Check.patternAt.eq_def] at run ⊢
      cases run
      exact ⟨rfl,True.intro,typed,rfl⟩
    | bool value =>
      rw [Check.patternAt.eq_def] at run ⊢
      refine ⟨run,True.intro,?_⟩
      obtain ⟨_,_,check,last⟩ := bindRun run
      cases last
      unfold Check.expectTy at check
      split at check
      · cases check; exact ⟨typed,rfl⟩
      obtain ⟨_,_,_,rest⟩ := bindRun check
      obtain ⟨_,_,_,bad⟩ := bindRun rest
      contradiction
    | int value =>
      rw [Check.patternAt.eq_def] at run ⊢
      refine ⟨run,True.intro,?_⟩
      obtain ⟨_,_,probe,rest⟩ := bindRun run
      unfold Check.bvWant at probe
      split at probe
      · split at probe
        · cases probe; cases rest; exact ⟨typed,rfl⟩
        obtain ⟨_,_,_,bad⟩ := bindRun probe
        contradiction
      cases probe
      simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte] at rest
      split at rest
      · cases rest; exact ⟨typed,rfl⟩
      obtain ⟨_,_,_,bad⟩ := bindRun rest
      contradiction
    | path path =>
      obtain ⟨miss,target⟩ := sites
      obtain ⟨_,found,write,replay,drop⟩ := checkedBoundName run miss
      refine ⟨replay,?_,?_,drop⟩
      · rw [Lookups]
        constructor
        · intro m _ hit
          rw [miss] at hit
          cases hit
          exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,target⟩
        intro i m cs u hit
        rw [miss] at hit
        cases (Prod.mk.inj (Except.ok.inj hit)).1
      · unfold TypedLocals
        rw [write]
        exact List.forall_mem_cons.mpr ⟨found,typed⟩
    | tuple ps =>
      obtain ⟨ts,rfl,children⟩ := sites
      rw [Check.patternAt.eq_def] at run ⊢
      simp only [Check.tupleTys?] at run ⊢
      split at run
      · contradiction
      rename_i len
      obtain ⟨sub,m,checks,last⟩ := bindRun run
      cases last
      obtain ⟨replay,lookups,final⟩ := replayFields ih checks children typed
      refine ⟨?_,?_,final⟩
      · rw [ite_eq_right len,StateT.run_bind,replay,BodyHistory.okBind] <;> rfl
      · rw [Lookups]
        intro cs same
        cases same
        exact lookups
    | bitVec | positional | named | or => exact False.elim sites

private theorem replayEntered {a u : St}
    (enter : Check.enter.run b = .ok ((),a))
    (check : (Check.patternAt d p t (some names)).run a = .ok (pat,u))
    (sites : ProductSites c d a p t) :
    (Check.patternAt d p t none).run a = .ok (pat,u) ∧ Lookups c d a p t ∧
      TypedLocals names u ∧ Check.leave.run u = .ok ((),b) := by
  have fresh : TypedLocals names a := by
    cases enter
    intro y mem
    change y ∈ ([] : List (String × Check.Ty × Check.Opaque)) at mem
    cases mem
  obtain ⟨replay,lookup,typed,drop⟩ := replayProduct c names d check sites fresh
  exact ⟨replay,lookup,typed,drop.trans (by cases enter; rfl)⟩

/-- Use the ordinary pattern induction at exactly the state returned by
the later alternative, retaining its agreement with the arm's exports. -/
theorem AlternativeRuns.product {rest : List Pattern} {results : List IPat}
    (runs : AlternativeRuns d t names b (p::rest) (pat::results) z)
    (sites : ∀ a, Check.enter.run b = .ok ((),a) → ProductSites c d a p t) :
    ∃ a u, Check.enter.run b = .ok ((),a) ∧
      (Check.patternAt d p t (some names)).run a = .ok (pat,u) ∧
      (Check.patternAt d p t none).run a = .ok (pat,u) ∧ Lookups c d a p t ∧
      Check.leave.run u = .ok ((),b) ∧
      ∀ key, ((top u).lookup key).map Prod.fst = names.lookup key := by
  cases runs with
  | cons enter check once leave later =>
    obtain ⟨replay,lookup,typed,back⟩ := replayEntered enter check (sites _ enter)
    exact ⟨_,_,enter,check,replay,lookup,back,exportLookup once typed⟩

/-- Product alternatives change only the innermost scope. After all
temporary scopes are popped the checker resumes at the first export. -/
theorem AlternativeRuns.restore {results : List IPat}
    (runs : AlternativeRuns d t names b ps results z)
    (sites : ∀ p ∈ ps, ∀ a, Check.enter.run b = .ok ((),a) → ProductSites c d a p t) :
    z = b := by
  induction runs with
  | done => rfl
  | @cons b a u next z p result rest results enter check once leave later ih =>
    obtain ⟨_,_,_,back⟩ := replayEntered enter check (sites p (.head _) a enter)
    have eq : next = b := (Prod.mk.inj (Except.ok.inj (leave.symm.trans back))).2
    subst next
    exact ih (fun q mem => sites q (List.mem_cons_of_mem _ mem))

private theorem visibleAfterLeave {initial u : St}
    (empty : top initial = [])
    (back : Check.leave.run u = .ok ((),b))
    (agree : ∀ key, ((top u).lookup key).map Prod.fst = (exported initial b).lookup key) :
    ∀ key, (BodyBindings.visible u key).map Prod.fst =
      (BodyBindings.visible b key).map Prod.fst := by
  cases back
  unfold exported at agree
  simp only [empty,List.length_nil,Nat.sub_zero,List.take_length] at agree
  exact leaveLookup (scopes := u.body.scopes) agree

/-- Restore the state for the original body, including local reads
that fall through both the temporary scope and the arm's exports. -/
theorem AlternativeRuns.bodyReads {initial : St} {rest : List Pattern} {results : List IPat}
    (empty : top initial = [])
    (runs : AlternativeRuns d t (exported initial b) b (p::rest) (pat::results) z)
    (sites : ∀ q ∈ p::rest, ∀ a, Check.enter.run b = .ok ((),a) → ProductSites c d a q t) :
    ∃ a u, Check.enter.run b = .ok ((),a) ∧
      (Check.patternAt d p t (some (exported initial b))).run a = .ok (pat,u) ∧
      Check.leave.run u = .ok ((),z) ∧
      ∀ key, (BodyBindings.visible u key).map Prod.fst =
        (BodyBindings.visible z key).map Prod.fst := by
  obtain ⟨a,u,enter,check,_,_,back,agree⟩ := runs.product (sites p (.head _))
  rw [runs.restore sites]
  exact ⟨a,u,enter,check,back,visibleAfterLeave empty back agree⟩

/-- The ordinary arm proof now applies to this later alternative. The
lookup equality still concerns the fresh scope of that same visit. -/
theorem AlternativeRuns.productArm {rest : List Pattern} {results : List IPat}
    {Φ : FnTyEnv} {Γ : TyEnv} {σ : Ty} {n : Nat}
    (runs : AlternativeRuns d t names b (p::rest) (pat::results) z)
    (sites : ∀ a, Check.enter.run b = .ok ((),a) → ProductSites c d a p t)
    (lay : Front.lay c.st Front.layDepth t = some σ)
    (scan : BodyLimits.pattern c false n t p = .ok ()) :
    Matched (Γ.extend c.matchVar σ) c n p t (fun _ => varAt (Φ := Φ) c.matchVar σ) ∧
    ∃ a u, Check.enter.run b = .ok ((),a) ∧
      (Check.patternAt d p t (some names)).run a = .ok (pat,u) ∧
      ∀ key, ((top u).lookup key).map Prod.fst = names.lookup key := by
  obtain ⟨a,u,enter,check,replay,lookup,_,agree⟩ := runs.product sites
  exact ⟨armPattern replay lookup lay scan,a,u,enter,check,agree⟩

private theorem memberRun {p : Pattern} {results : List IPat}
    (runs : AlternativeRuns d t names b ps results z) (mem : p ∈ ps) :
    ∃ a r u, top a = [] ∧ (Check.patternAt d p t (some names)).run a = .ok (r,u) := by
  induction runs with
  | done => simp at mem
  | cons enter check once leave later ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · exact ⟨_,_,_,by cases enter; rfl,check⟩
    exact ih h

/-- The checker depth decreases at each expansion. A later alternative
may have a different bound argument and scope from the arm as a whole. -/
def CheckedHead (d : Nat) (t : Check.Ty) (p : Pattern) : Prop :=
  ∃ k a r u bd, k ≤ d ∧ top a = [] ∧ (Check.patternAt k p t bd).run a = .ok (r,u)

theorem CheckedHead.expand {p : Pattern} (parent : CheckedHead d t (.mk (.or ps) s))
    (mem : p ∈ ps) : CheckedHead d t p := by
  obtain ⟨k,a,r,u,bd,le,fresh,run⟩ := parent
  cases k with
  | zero => rw [Check.patternAt.eq_def] at run; contradiction
  | succ k =>
    have smaller := Nat.le_trans (Nat.le_succ k) le
    obtain ⟨first,m,results,_,one,_,later⟩ := checkedAlternatives run
    cases ps with
    | nil => simp at mem
    | cons q rest =>
      rcases List.mem_cons.mp mem with rfl | h
      · exact ⟨k,a,first,m,bd,smaller,fresh,one⟩
      obtain ⟨v,w,y,empty,check⟩ := memberRun (p := p) later h
      exact ⟨k,v,w,y,_,smaller,empty,check⟩

variable {state : Check.Ty} {src : Arms} {body : SExpr} {pos : Span}

def headPattern : _root_.Surface.Arm → Pattern
  | .mk p _ _ => p

theorem Origin.checked {arm : _root_.Surface.Arm} (origin : Origin d t state b src arm) :
    CheckedHead d t (headPattern arm) := by
  induction origin with
  | head enter pattern child => exact ⟨d,_,_,_,none,Nat.le_refl _,by cases enter; rfl,pattern⟩
  | tail enter pattern child leave later ih => exact ih
  | expand parent member ih => exact CheckedHead.expand ih member

variable {name : String} {fields : List PatternField} {fuel : Nat} {binds : List (Nat × String)}

/-- A flat probe may select a source arm or descend through its
alternatives. Neither descent nor a miss can change the body span. -/
inductive ArmLeaf (src : Arms) : _root_.Surface.Arm → Prop where
  | source {arm} (mem : arm ∈ src) : ArmLeaf src arm
  | expand {ps : List Pattern} {s : Span} {body : SExpr} {pos : Span} {p : Pattern}
      (parent : ArmLeaf src (.mk (.mk (.or ps) s) body pos)) (member : p ∈ ps) :
      ArmLeaf src (.mk p body pos)

/-- Peel exactly the alternatives traversed by the flat probe. -/
private theorem probeOrigin {p : Pattern} (origin : ArmLeaf src (.mk p body pos))
    (hit : patBinds name fields fuel p = some (.ok binds)) :
    ∃ q k, k ≤ fuel ∧ ArmLeaf src (.mk q body pos) ∧
      (∀ xs sp, q ≠ Pattern.mk (.or xs) sp) ∧ patBinds name fields k q = some (.ok binds) := by
  induction fuel generalizing p with
  | zero =>
    rw [patBinds] at hit
    have impossible := Option.some.inj hit
    contradiction
  | succ k ih =>
    by_cases alt : ∃ xs sp, p = Pattern.mk (.or xs) sp
    · obtain ⟨xs,sp,rfl⟩ := alt
      change xs.findSome? (patBinds name fields k) = some (.ok binds) at hit
      obtain ⟨q,mem,selected⟩ := List.exists_of_findSome?_eq_some hit
      obtain ⟨r,n,le,rest⟩ := ih (p := q) (.expand origin mem) selected
      exact ⟨r,n,Nat.le_trans le (Nat.le_succ k),rest⟩
    exact ⟨p,k+1,Nat.le_refl _,origin,fun xs sp eq => alt ⟨xs,sp,eq⟩,hit⟩

/-- Recover the selected pattern and remaining probe fuel before
specializing to value or step branches. -/
theorem selectedLeaf (hit : ctorArm name fields fuel src = .ok (binds,body)) :
    ∃ p pos k, k ≤ fuel ∧ ArmLeaf src (.mk p body pos) ∧
      (∀ xs sp, p ≠ Pattern.mk (.or xs) sp) ∧ patBinds name fields k p = some (.ok binds) := by
  unfold ctorArm at hit
  split at hit <;> try contradiction
  rename_i result picked found
  obtain ⟨pre,⟨p,e,pos⟩,rest,split,eq,_⟩ := selectedProbe found hit
  change (patBinds name fields fuel p).map (·,e) = some (.ok binds,body) at eq
  obtain ⟨result,test,same⟩ := Option.map_eq_some_iff.mp eq
  have mem : _root_.Surface.Arm.mk p e pos ∈ src := by rw [split]; simp
  cases same
  obtain ⟨q,k,le,origin,single,chosen⟩ := probeOrigin (.source mem) test
  exact ⟨q,pos,k,le,origin,single,chosen⟩

theorem ArmLeaf.origin {seen : List IPat} {arm : _root_.Surface.Arm}
    (leaf : ArmLeaf src arm) (runs : ArmRuns d t state s b seen src z) :
    Origin d t state b src arm := by
  induction leaf with
  | source mem => exact runs.origins _ mem
  | expand _ member ih => exact .expand ih member

/-- The body and projected bindings both come from a checked arm.
Keep its origin for the branch induction, even when its successful
probe was inside several or-patterns. -/
theorem ArmRuns.selected {seen : List IPat} (runs : ArmRuns d t state s b seen src z)
    (hit : ctorArm name fields fuel src = .ok (binds,body)) :
    ∃ p pos k, k ≤ fuel ∧ Origin d t state b src (.mk p body pos) ∧ CheckedHead d t p ∧
      (∀ xs sp, p ≠ Pattern.mk (.or xs) sp) ∧ patBinds name fields k p = some (.ok binds) := by
  obtain ⟨q,pos,k,le,leaf,single,chosen⟩ := selectedLeaf hit
  have origin := leaf.origin runs
  exact ⟨q,pos,k,le,origin,Origin.checked origin,single,chosen⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
