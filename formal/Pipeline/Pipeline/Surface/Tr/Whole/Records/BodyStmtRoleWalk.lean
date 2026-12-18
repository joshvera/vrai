import Pipeline.Surface.Tr.Whole.Records.BodyRecordingPass
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleSites

/-! F0019, #440. The existing passive updates may replace the role
table. Isolate the stronger traversal rule needed by a pattern observer.
The caller must also account for resolver calls, which may visit aliases. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyHistory.RecordingFrame
open BodyHistory.Slots
open BodyLimits.Occurrence

def RolePassive (P : Policy) : Prop :=
  ∀ f : St → St, (∀ b, (f b).tyAt = b.tyAt ∧ (f b).wantAt = b.wantAt ∧
    (f b).monoWant = b.monoWant ∧ (f b).patternRoles = b.patternRoles) →
    ∀ b, P.checked (modify f : M Unit) b

/-- Open shared traversal rule. Each write must be justified at a
source occurrence. Resolver effects have a separate induction premise. -/
def WalksPatternRoles : Prop :=
  ∀ {P : Policy} {k : Focus} {n d : Nat} {p : _root_.Surface.Pattern},
    RolePassive P →
    (∀ i, i < d → ∀ path w, Walks P k (Check.resolveCtorAt i path w)) →
    (∀ s t r, ¬ ByRole.Apart s (visit n (.pat p)) .pattern →
      Walks P k (modify (fun b => { b with patternRoles := b.observePattern s t r }) : M Unit)) →
    ∀ t bound, Walks P k (Check.patternAt d p t bound)

variable {c : Cx} {sp pos : Span} {k : Focus} {n d : Nat} {t : Check.Ty}

theorem rolePassive : RolePassive (policy c sp) := by
  intro f same b x z run
  cases run
  exact .inl (same b).2.2.2

theorem apartWrite (diff : pos ≠ sp) (role : Check.PatternRole) :
    Walks (policy c sp) k
      (modify (fun b => { b with patternRoles := b.observePattern pos t role }) : M Unit) := by
  intro b x z run active
  refine ⟨?_,.checked run ?_⟩
  · cases run
    exact ⟨active.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,active.mode⟩
  · intro y a eq
    cases eq
    exact .inr ⟨pos,t,role,Safe.apart (.inr diff),rfl⟩

theorem apartPattern {p : _root_.Surface.Pattern} {b z : St} {ip bound}
    (walk : WalksPatternRoles)
    (resolve : ∀ i, i < d → ∀ path w, Walks (policy c sp) k (Check.resolveCtorAt i path w))
    (away : ByRole.Apart sp (visit n (.pat p)) .pattern)
    (run : (Check.patternAt d p t bound).run b = .ok (ip,z)) (start : Active k b) :
    Active k z ∧ Interval c sp b z := by
  refine walk (p := p) (n := n) rolePassive resolve ?_ t bound run start
  intro s ty r charged
  exact apartWrite (by rintro rfl; exact charged away) r

/-- Each sibling has its own temporary scope. Entering and leaving
preserve the active sources and do not record a pattern role. -/
theorem apartVisits {ps : List _root_.Surface.Pattern} {first b z : St}
    (walk : WalksPatternRoles)
    (resolve : ∀ i, i < d → ∀ path w, Walks (policy c sp) k (Check.resolveCtorAt i path w))
    (away : ∀ p ∈ ps, ByRole.Apart sp (visit n (.pat p)) .pattern)
    (runs : MatchRhs.Sibling.Visits d t first ps b z) (start : Active k b) :
    Active k z ∧ Interval c sp b z := by
  induction runs with
  | nil => exact ⟨start,.empty⟩
  | @cons b z p ps a u m ip enter run _ leave _ ih =>
    have opened : Active k a := by
      cases enter
      exact ⟨start.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,start.mode⟩
    obtain ⟨post,body⟩ := apartPattern walk resolve (away p (.head _)) run opened
    have closed : Active k m := by
      cases leave
      exact ⟨post.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,post.mode⟩
    obtain ⟨last,tail⟩ := ih (fun q mem => away q (.tail _ mem)) closed
    exact ⟨last,.seq (unchanged enter (by cases enter; rfl))
      (.seq body (.seq (unchanged leave (by cases leave; rfl)) tail))⟩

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
  induction pre with
  | nil =>
    change ByRole.Room sp (visit n (.pat p) >>= fun _ => alternatives n post) 1 .pattern at room
    have tail := (room.split cost (ByRole.growsList (fun _ => ByRole.growsVisit))).2
    exact ⟨by simp, fun q mem =>
      (tail.each (fun _ => ByRole.growsVisit) q mem).none ByRole.growsVisit⟩
  | cons q qs ih =>
    change ByRole.Room sp
      (visit n (.pat q) >>= fun _ => alternatives n (qs ++ p::post)) 1 .pattern at room
    have sides := room.split ByRole.growsVisit (charged (by simp) cost)
    have next := ih sides.2
    exact ⟨List.forall_mem_cons.mpr ⟨sides.1.none ByRole.growsVisit,next.1⟩,next.2⟩

/-- Project only the active state through the selected check. Its
own writes are allowed to affect the observation. -/
private theorem selectedActive {ip}
    (walk : WalksPatternRoles)
    (resolve : ∀ i, i < d → ∀ path w, Walks (policy c sp) k (Check.resolveCtorAt i path w))
    (run : (Check.patternAt d p t none).run a = .ok (ip,m)) (start : Active k a) :
    Active k m := by
  let anyRole : Policy := ⟨fun _ _ => True, fun _ _ _ _ _ => True⟩
  refine (walk (P := anyRole) (k := k) (p := p) (n := 0) (d := d)
    (fun _ _ _ => True.intro) ?_ ?_ t none run start).1
  · intro i lt path w b x z ok active
    exact ⟨(resolve i lt path w ok active).1,.checked ok trivial⟩
  · intro s ty role _ b x z ok active
    refine ⟨?_,.checked ok trivial⟩
    cases ok
    exact ⟨active.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,active.mode⟩

theorem branchIntervals (walk : WalksPatternRoles)
    (resolve : ∀ i, i < d → ∀ path w, Walks (policy c sp) k (Check.resolveCtorAt i path w))
    (step : MatchRhs.Sibling.BranchAt d t b z p ps a m)
    (room : ByRole.Room sp (alternatives n ps) 1 .pattern)
    (cost : ByRole.Cost sp (visit n (.pat p)) 1 .pattern)
    (start : Active k b) :
    Active k a ∧ Interval c sp b a ∧ Interval c sp m z := by
  cases step with
  | @first qs u ip run tail =>
    have sides := separate (pre := []) (post := qs) room cost
    have last := apartVisits walk resolve sides.2 tail (selectedActive walk resolve run start)
    exact ⟨start,.empty,last.2⟩
  | @later q qs f _ _ ip head atChild =>
    obtain ⟨pre,post,v,y,_,rfl,prev,enter,run,_,leave,tail⟩ := atChild
    have sides := separate (pre := q::pre) (post := post) room cost
    obtain ⟨first,h⟩ := apartPattern walk resolve (sides.1 q (.head _)) head start
    obtain ⟨before,l⟩ := apartVisits walk resolve (fun r mem => sides.1 r (.tail _ mem)) prev first
    have opened : Active k a := by
      cases enter
      exact ⟨before.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,before.mode⟩
    have checked := selectedActive walk resolve run opened
    have closed : Active k y := by
      cases leave
      exact ⟨checked.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,checked.mode⟩
    have last := apartVisits walk resolve sides.2 tail closed
    exact ⟨opened,.seq h (.seq l (unchanged enter (by cases enter; rfl))),
      .seq (unchanged leave (by cases leave; rfl)) last.2⟩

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
theorem descentIntervals (walk : WalksPatternRoles)
    (resolve : ∀ i, i < d → ∀ path w, Walks (policy c sp) k (Check.resolveCtorAt i path w))
    (path : MatchRhs.Sibling.Descent t leaf j s u d p b z)
    (room : ByRole.Room sp (visit n (.pat p)) 1 .pattern)
    (cost : Charged sp leaf) (start : Active k b) :
    Active k s ∧ Interval c sp b s ∧ Interval c sp u z := by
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
      obtain ⟨opened,l,r⟩ := branchIntervals walk res step group (descentCharge below cost n) start
      obtain ⟨active,left,right⟩ := ih res child opened
      exact ⟨active,.seq l left,.seq right r⟩

theorem descentDepth (path : MatchRhs.Sibling.Descent t leaf j s u d p b z) : j ≤ d := by
  induction path with
  | here => exact Nat.le_refl _
  | expand _ _ ih => exact Nat.le.step ih

/-- A failed bare constructor lookup rolls back to the state at
entry. Only a successful resolver run contributes to the prefix. -/
theorem bareInterval {path : _root_.Surface.Path} {result}
    (resolve : Walks (policy c sp) k (Check.resolveCtorAt d path (some t)))
    (run : (bare d path t).run s = .ok (result,u)) (start : Active k s) :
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
      exact (resolve hit start).2

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
