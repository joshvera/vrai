import Pipeline.Surface.Tr.Whole.Records.BodyStmtRolePattern

/-! F0019, #440. The existing passive updates may replace the role
table. Isolate the stronger traversal rule needed by a pattern observer.
The caller must also account for resolver calls, which may visit aliases. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyHistory.RecordingFrame
open BodyHistory.Slots
open BodyLimits.Occurrence

variable {c : Cx} {sp pos : Span} {k : Focus} {n d : Nat} {t : Check.Ty}

/-- A declaration can record an ordinary pattern even while the caller
is specialized. Check its syntax at its own home and the watched span. -/
def site (c : Cx) (sp : Span) : FocusFor .pattern :=
  ⟨⟨c.unit,none,sp,none,none⟩,⟨c.unit,none,false,false⟩⟩

/-- A child can need a different site from the parent. Retain support
for every site supported by the committed declaration tables. -/
def Backed (c : Cx) (s : St) : Prop :=
  ∀ pos, Tables (site c pos) c.st → Tables (site c pos) s

def Ready (c : Cx) (k : Focus) (s : St) := Active k s ∧ Backed c s

def SiteWalk {α : Type} (c : Cx) (sp : Span) (k : Focus) (f : M α) :=
  ∀ ⦃s x z⦄, f.run s = .ok (x,z) → Carries (policy c sp) (Ready c k) s z

/-- Lift the extra invariant through the shared traversal. The selected
pattern may write its own site, but must still preserve source support. -/
def scopedRole (c : Cx) (sp : Span) (watch : Bool := true) : Policy where
  checked f s := ∀ ⦃x z⦄, f.run s = .ok (x,z) →
    Backed c s → Backed c z ∧ (watch = true → Interval c sp s z)
  value _ _ _ _ _ := False

theorem project {s z : St} {watch}
    (steps : CommittedInterval (scopedRole c sp watch) s z) (src : Backed c s) :
    Backed c z ∧ (watch = true → Interval c sp s z) := by
  induction steps with
  | empty => exact ⟨src,fun _ => .empty⟩
  | checked run allow => exact allow run src
  | finish _ _ _ allow => exact False.elim allow
  | seq _ _ ih jh =>
    obtain ⟨mid,left⟩ := ih src
    obtain ⟨last,right⟩ := jh mid
    exact ⟨last,fun h => .seq (left h) (right h)⟩

theorem atSite {α : Type} {f : M α} (walk : Walks (scopedRole c sp) k f) :
    SiteWalk c sp k f := by
  intro b x z run start
  obtain ⟨endState,steps⟩ := walk run start.1
  obtain ⟨src,checked⟩ := project steps start.2
  exact ⟨⟨endState,src⟩,checked rfl⟩

theorem rolePassive {watch} : RolePassive (scopedRole c sp watch) := by
  intro f same b x z run src
  cases run
  refine ⟨?_,fun _ => unchanged (f := modify f) (y := ()) rfl ?_⟩
  · rw [same b]
    intro pos h
    have q := src pos h
    exact ⟨q.names,q.consts,q.structs,q.types,q.impls,q.builtin,q.model,q.specs,q.calls,q.files⟩
  · rw [same b]

/-- A local pattern can affect the read through either the ordinary
table or the selected owner's table. Entering a declaration resets
the mode, so its support still comes from the declaration's own unit. -/
def localSite (c : Cx) (sp : Span) (m : Mode) : FocusFor .pattern :=
  ⟨(site c sp).key,m.cur,m.owner.filter (· != c.key),m.owner.isSome,false⟩

theorem localLive {m : Mode} :
    (localSite c sp m).live ↔ m.cur = c.unit ∧ (m.owner = none ∨ m.owner = some c.key) := by
  change m.cur = c.unit ∧ (if m.owner.isSome || false then m.owner.filter (· != c.key) else none) =
    none ↔ _
  cases m.owner with
  | none => simp
  | some name => by_cases same : name = c.key <;> simp [Option.filter,same]

theorem Safe.byMode {b : St} {m : Mode} (mode : Mode.ofState b = m)
    (diff : (localSite c sp m).live → pos ≠ sp) : Safe c sp b pos := by
  by_cases unit : b.cur = c.unit
  · have key := congrArg Mode.owner mode
    have cur : m.cur = c.unit := (congrArg Mode.cur mode).symm.trans unit
    intro record
    constructor
    · intro hit
      exact (Safe.apart (c := c) (.inr (diff (localLive.mpr ⟨cur,.inr
        (key.symm.trans (congrArg Prod.fst hit))⟩))) record).1 hit
    · intro hit
      exact (Safe.apart (c := c) (.inr (diff (localLive.mpr ⟨cur,.inl
        (key.symm.trans (congrArg Prod.fst hit))⟩))) record).2 hit
  · exact Safe.apart (.inl unit)

theorem roleWrite {watch} (diff : watch = true → (localSite c sp k.mode).live → pos ≠ sp) (role : Check.PatternRole) :
    Walks (scopedRole c sp watch) k
      (modify (fun b => { b with patternRoles := b.observePattern pos t role }) : M Unit) := by
  intro b x z run active
  refine ⟨?_,.checked run ?_⟩
  · cases run
    exact ⟨active.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,active.mode⟩
  · intro y a eq src
    refine ⟨?_,fun h => .checked eq ?_⟩
    · cases eq
      intro p hp
      have q := src p hp
      exact ⟨q.names,q.consts,q.structs,q.types,q.impls,q.builtin,q.model,q.specs,q.calls,q.files⟩
    · intro v m check
      cases check
      exact .inr ⟨pos,t,role,Safe.byMode active.mode (diff h),rfl⟩

theorem apartWrite (diff : pos ≠ sp) (role : Check.PatternRole) :
    Walks (scopedRole c sp) k
      (modify (fun b => { b with patternRoles := b.observePattern pos t role }) : M Unit) :=
  roleWrite (fun _ _ => diff) role

/-- Spans from an imported bound can coincide byte for byte with the
watched site. Only the matching unit requires source separation. -/
theorem unitPattern {p : _root_.Surface.Pattern} {b z : St} {ip bound}
    (resolve : ∀ i, i < d → ∀ path w, Walks (scopedRole c sp) k (Check.resolveCtorAt i path w))
    (away : (localSite c sp k.mode).live → ByRole.Apart sp (visit n (.pat p)) .pattern)
    (run : (Check.patternAt d p t bound).run b = .ok (ip,z)) (start : Ready c k b) :
    Ready c k z ∧ Interval c sp b z := by
  refine atSite (patternRoles (p := p) (n := n) rolePassive resolve ?_ t bound) run start
  intro s ty r charged
  exact roleWrite (by rintro _ same rfl; exact charged (away same)) r

theorem apartPattern {p : _root_.Surface.Pattern} {b z : St} {ip bound}
    (resolve : ∀ i, i < d → ∀ path w, Walks (scopedRole c sp) k (Check.resolveCtorAt i path w))
    (away : ByRole.Apart sp (visit n (.pat p)) .pattern)
    (run : (Check.patternAt d p t bound).run b = .ok (ip,z)) (start : Ready c k b) :
    Ready c k z ∧ Interval c sp b z := by
  exact unitPattern resolve (fun _ => away) run start

theorem enterScope : SiteWalk c sp k Check.enter := by
  intro b x a run active
  refine ⟨?_,unchanged run (by cases run; rfl)⟩
  cases run
  refine ⟨⟨active.1.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,active.1.mode⟩,?_⟩
  intro p hp
  have q := active.2 p hp
  exact ⟨q.names,q.consts,q.structs,q.types,q.impls,q.builtin,q.model,q.specs,q.calls,q.files⟩

theorem leaveScope : SiteWalk c sp k Check.leave := by
  intro b x a run active
  refine ⟨?_,unchanged run (by cases run; rfl)⟩
  cases run
  refine ⟨⟨active.1.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,active.1.mode⟩,?_⟩
  intro p hp
  have q := active.2 p hp
  exact ⟨q.names,q.consts,q.structs,q.types,q.impls,q.builtin,q.model,q.specs,q.calls,q.files⟩

/-- Each sibling has its own temporary scope. Entering and leaving
preserve the active sources and do not record a pattern role. -/
theorem apartVisits {ps : List _root_.Surface.Pattern} {first b z : St}
    (resolve : ∀ i, i < d → ∀ path w, Walks (scopedRole c sp) k (Check.resolveCtorAt i path w))
    (away : ∀ p ∈ ps, ByRole.Apart sp (visit n (.pat p)) .pattern)
    (runs : MatchRhs.Sibling.Visits d t first ps b z) (start : Ready c k b) :
    Ready c k z ∧ Interval c sp b z := by
  induction runs with
  | nil => exact ⟨start,.empty⟩
  | @cons b z p ps a u m ip enter run _ leave _ ih =>
    obtain ⟨opened,left⟩ := enterScope (c := c) (sp := sp) enter start
    obtain ⟨post,body⟩ := apartPattern resolve (away p (.head _)) run opened
    obtain ⟨closed,right⟩ := leaveScope (c := c) (sp := sp) leave post
    obtain ⟨last,tail⟩ := ih (fun q mem => away q (.tail _ mem)) closed
    exact ⟨last,.seq left (.seq body (.seq right tail))⟩

variable {p : _root_.Surface.Pattern} {ps pre post : List _root_.Surface.Pattern}
  {b z a m : St}

abbrev alternatives (n : Nat) (ps : List _root_.Surface.Pattern) : Collect :=
  ps.forM fun q => visit n (.pat q)

theorem charged (mem : p ∈ ps) (cost : ByRole.Cost sp (visit n (.pat p)) 1 .pattern) :
    ByRole.Cost sp (alternatives n ps) 1 .pattern := by
  exact chargeAt mem (fun _ => ByRole.growsVisit) cost

/-- The occurrence spent by the selected child leaves no room on
either side, including earlier alternatives that failed to match. -/
theorem separate (room : ByRole.Room sp (alternatives n (pre ++ p::post)) 1 .pattern)
    (cost : ByRole.Cost sp (visit n (.pat p)) 1 .pattern) :
    (∀ q ∈ pre, ByRole.Apart sp (visit n (.pat q)) .pattern) ∧
    (∀ q ∈ post, ByRole.Apart sp (visit n (.pat q)) .pattern) := by
  have cut := BodyLayout.Operand.focusByRole
    (f := fun q => visit n (.pat q)) (List.perm_middle (l₁ := pre) (l₂ := post))
    (fun _ => ByRole.growsVisit) cost
  have away := (cut.2 room).2
  exact ⟨fun q mem => away q (List.mem_append_left _ mem),
    fun q mem => away q (List.mem_append_right _ mem)⟩

/-- Project only the active state through the selected check. Its
own writes are allowed to affect the observation. -/
theorem selectedActive {ip}
    (resolve : ∀ i, i < d → ∀ path w, Walks (scopedRole c sp) k (Check.resolveCtorAt i path w))
    (run : (Check.patternAt d p t none).run a = .ok (ip,m)) (start : Ready c k a) :
    Ready c k m := by
  have skip : Walks (scopedRole c sp false) k (Check.patternAt d p t none) := by
    refine patternRoles (n := 0) rolePassive ?_ ?_ t none
    · intro i lt path w b x z ok active
      refine ⟨(resolve i lt path w ok active).1,.checked ok ?_⟩
      intro y u check src
      exact ⟨(project (resolve i lt path w check active).2 src).1,by simp⟩
    · intro s ty role _
      exact roleWrite (by simp) role
  obtain ⟨post,steps⟩ := skip run start.1
  exact ⟨post,(project steps start.2).1⟩

theorem branchIntervals
    (resolve : ∀ i, i < d → ∀ path w, Walks (scopedRole c sp) k (Check.resolveCtorAt i path w))
    (step : MatchRhs.Sibling.BranchAt d t b z p ps a m)
    (room : ByRole.Room sp (alternatives n ps) 1 .pattern)
    (cost : ByRole.Cost sp (visit n (.pat p)) 1 .pattern)
    (start : Ready c k b) :
    Ready c k a ∧ Interval c sp b a ∧ Interval c sp m z := by
  cases step with
  | @first qs u ip run tail =>
    have sides := separate (pre := []) (post := qs) room cost
    have last := apartVisits resolve sides.2 tail (selectedActive resolve run start)
    exact ⟨start,.empty,last.2⟩
  | @later q qs f _ _ ip head atChild =>
    obtain ⟨pre,post,v,y,_,rfl,prev,enter,run,_,leave,tail⟩ := atChild
    have sides := separate (pre := q::pre) (post := post) room cost
    obtain ⟨first,h⟩ := apartPattern resolve (sides.1 q (.head _)) head start
    obtain ⟨before,l⟩ := apartVisits resolve (fun r mem => sides.1 r (.tail _ mem)) prev first
    obtain ⟨opened,left⟩ := enterScope (c := c) (sp := sp) enter before
    have checked := selectedActive resolve run opened
    obtain ⟨closed,right⟩ := leaveScope (c := c) (sp := sp) leave checked
    have last := apartVisits resolve sides.2 tail closed
    exact ⟨opened,.seq h (.seq l left),.seq right last.2⟩

variable {leaf : _root_.Surface.Pattern} {j : Nat} {s u : St}

private theorem branchMember (step : MatchRhs.Sibling.BranchAt d t b z p ps a m) :
    p ∈ ps := by
  cases step with
  | first => exact .head _
  | later _ atChild =>
    obtain ⟨pre,post,_,_,_,rfl,_⟩ := atChild
    exact List.mem_cons_of_mem _ (List.mem_append_right pre (.head _))

theorem descentCharge (path : MatchRhs.Sibling.Descent t leaf j s u d p b z)
    (cost : Charged sp leaf) : Charged sp p := by
  induction path with
  | here => exact cost
  | @expand d ps pos b z p a m step _ ih =>
    intro depth
    cases depth with
    | zero => intro x y run; rw [visit] at run; contradiction
    | succ n =>
      rw [visit.eq_def]
      change ByRole.Cost sp (add .pattern pos >>= fun _ => alternatives n ps) 1 .pattern
      exact ByRole.Cost.seq (i:=0) (j:=1) ByRole.growsAdd (charged (branchMember step) (ih n))

/-- Compose the two outside intervals at every group on the way
to the selected leaf. No assumption on the leaf's own writes. -/
theorem descentIntervals
    (resolve : ∀ i, i < d → ∀ path w, Walks (scopedRole c sp) k (Check.resolveCtorAt i path w))
    (path : MatchRhs.Sibling.Descent t leaf j s u d p b z)
    (room : ByRole.Room sp (visit n (.pat p)) 1 .pattern)
    (cost : Charged sp leaf) (start : Ready c k b) :
    Ready c k s ∧ Interval c sp b s ∧ Interval c sp u z := by
  induction path generalizing n with
  | here => exact ⟨start,.empty,.empty⟩
  | @expand d ps pos b z p a m step below ih =>
    cases n with
    | zero =>
      obtain ⟨_,_,run,_⟩ := room
      rw [visit] at run
      contradiction
    | succ n =>
      rw [visit.eq_def] at room
      change ByRole.Room sp (add .pattern pos >>= fun _ => alternatives n ps) 1 .pattern at room
      have group := (room.split ByRole.growsAdd (ByRole.growsList (fun _ => ByRole.growsVisit))).2
      have child := group.each (fun _ => ByRole.growsVisit) p (branchMember step)
      have res := fun i (lt : i < d) => resolve i (Nat.lt_succ_of_lt lt)
      obtain ⟨opened,l,r⟩ := branchIntervals res step group (descentCharge below cost n) start
      obtain ⟨active,left,right⟩ := ih res child opened
      exact ⟨active,.seq l left,.seq right r⟩

theorem descentDepth (path : MatchRhs.Sibling.Descent t leaf j s u d p b z) : j ≤ d := by
  induction path with
  | here => exact Nat.le_refl _
  | expand _ _ ih => exact Nat.le.step ih

/-- A failed bare constructor lookup rolls back to the state at
entry. Only a successful resolver run contributes to the prefix. -/
theorem bareInterval {path : _root_.Surface.Path} {result}
    (resolve : Walks (scopedRole c sp) k (Check.resolveCtorAt d path (some t)))
    (run : (bare d path t).run s = .ok (result,u)) (start : Ready c k s) :
    Interval c sp s u := by
  rw [bare,StateT.run_bind,variantRun,BodyHistory.okBind] at run
  cases decl : variants s t with
  | none => rw [decl] at run; cases run; exact .empty
  | some cs =>
    rw [decl] at run
    change tryCatch ((Check.resolveCtorAt d path (some t)).run s)
      (fun _ => Except.ok (none,s)) = _ at run
    cases hit : (Check.resolveCtorAt d path (some t)).run s with
    | error => rw [hit] at run; cases run; exact .empty
    | ok pair =>
      obtain ⟨x,m⟩ := pair
      rw [hit] at run
      cases run
      exact (atSite resolve hit start).2

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
