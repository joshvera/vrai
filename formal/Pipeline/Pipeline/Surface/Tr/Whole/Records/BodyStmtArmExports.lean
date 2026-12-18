import Pipeline.Surface.Tr.Whole.Records.BodyStmtArmRow
import Pipeline.Surface.Tr.Whole.Records.BodyPatternReplay

/-! F0019, #440. Later alternatives use temporary scopes. Check the
types they write against the first alternative's exported names. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs.Sibling
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyExpr
open BodyHistory (bindRun)

abbrev Locals := List (String × Check.Ty × Check.Opaque)
abbrev Names := List (String × Check.Ty)

def locals (s : St) : Locals := s.body.scopes.head?.getD []
def names (xs : Locals) : Names := xs.map fun (x,t,_) => (x,t)

def Fits (ns : Names) (b : St) : Prop :=
  ∀ x t o, (x,t,o) ∈ locals b → ns.lookup x = some t

variable {ns : Names} {d : Nat} {b z : St} {t : Check.Ty}

private theorem unchanged {α} {f : M α} (safe : Lexical.Safe f) :
    Lexical.Keeps (Fits ns) f := by
  intro s pre a u ok
  unfold Fits locals
  rw [(safe.run ok).1]
  exact pre

private theorem bind {x} (hit : ns.lookup x = some t) :
    Lexical.Keeps (Fits ns) (Check.bind x t .none) := by
  intro s pre a u ok
  cases ok
  intro y v o h
  have mem : (y,v,o) ∈ (x,t,.none) :: locals s := by
    unfold locals at *
    cases eq : s.body.scopes <;> simp only [eq] at h <;> exact h
  rcases List.mem_cons.mp mem with eq | rest
  · cases eq; exact hit
  exact pre y v o rest

set_option maxHeartbeats 1500000 in
theorem types (d : Nat) (p : _root_.Surface.Pattern) (t : Check.Ty) :
    Lexical.Keeps (Fits ns) (Check.patternAt d p t (some ns)) := by
  induction d generalizing p t with
  | zero => rw [Check.patternAt.eq_def]; exact Lexical.failure
  | succ d ih =>
    have prev := BodyExpr.Lexical.step d
    obtain ⟨kind,sp⟩ := p
    cases kind <;> rw [Check.patternAt.eq_def] <;> dsimp only
    all_goals
      with_reducible repeat' first
        | exact ih _ _
        | exact Lexical.ret
        | exact Lexical.query
        | exact Lexical.failure
        | (refine Lexical.seq ?_ (fun x => ?_))
        | (refine Lexical.listMap (fun x mem => ?_))
        | (refine Lexical.loop (fun x a => ?_))
        | (refine unchanged ?_; with_unfolding_all lexical_effect)
        | split
        | dsimp only
    all_goals
      apply bind
      rename_i old hit eq
      exact hit.trans (congrArg some (eq_of_beq eq))

/-- The shared body observes name lookup, not the order in which
two patterns installed their bindings. -/
def Agrees (u z : St) := ∀ x, (names (locals u)).lookup x = (names (locals z)).lookup x

theorem Agrees.trans {u} (left : Agrees b u) (right : Agrees u z) : Agrees b z :=
  fun x => (left x).trans (right x)

theorem project (xs : Locals) (x : String) :
    (names xs).lookup x = (xs.lookup x).map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    obtain ⟨y,t,o⟩ := v
    simp only [names,List.map_cons,List.lookup_cons]
    split
    · rfl
    exact ih

private theorem member {x} {xs : Locals} (h : (names xs).lookup x = some t) :
    ∃ o, (x,t,o) ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons v xs ih =>
    obtain ⟨y,u,o⟩ := v
    simp only [names,List.map_cons,List.lookup_cons] at h
    split at h
    · rename_i eq
      cases eq_of_beq eq
      cases h
      exact ⟨o,List.mem_cons_self⟩
    obtain ⟨o,hit⟩ := ih h
    exact ⟨o,.tail _ hit⟩

private theorem absent {x} {xs : Locals} (h : (names xs).lookup x = none) :
    xs.countP (·.1 == x) = 0 := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    obtain ⟨y,u,o⟩ := v
    simp only [names,List.map_cons,List.lookup_cons] at h
    split at h
    · contradiction
    rename_i diff
    simp [ih h,show y ≠ x by intro eq; subst y; simp at diff]

def Complete (ns : Names) (s : St) : Prop :=
  ∀ x t, (x,t) ∈ ns → (locals s).countP (·.1 == x) = 1

theorem agreement {u a ip p}
    (enter : Check.enter.run b = .ok ((),a))
    (run : (Check.patternAt d p t (some (names (locals u)))).run a = .ok (ip,z))
    (all : Complete (names (locals u)) z) : Agrees z u := by
  cases enter
  have fits := types d p t (ns := names (locals u))
    (fun _ _ _ h => by contradiction) run
  intro x
  cases hit : (names (locals z)).lookup x with
  | some ty =>
    obtain ⟨o,mem⟩ := member hit
    exact (fits _ _ o mem).symm
  | none =>
    cases orig : (names (locals u)).lookup x with
    | none => rfl
    | some ty =>
      obtain ⟨o,mem⟩ := member orig
      have count := all x ty (List.mem_map.mpr ⟨_,mem,rfl⟩)
      rw [absent hit] at count
      contradiction

open _root_.Surface.Check (IPat)

private theorem tests {xs : Names} {r : Unit} {P : String → Prop}
    {f : String × Check.Ty → Unit → M (ForInStep Unit)}
    (step : ∀ x ty s y u, (f (x,ty) ()).run s = .ok (y,u) →
      y = .yield () ∧ s = u ∧ P x)
    (run : (forIn xs () f).run b = .ok (r,z)) :
    b = z ∧ ∀ x ty, (x,ty) ∈ xs → P x := by
  induction xs with
  | nil => cases run; exact ⟨rfl,by simp⟩
  | cons v xs ih =>
    obtain ⟨x,ty⟩ := v
    rw [List.forIn_cons] at run
    obtain ⟨_,_,first,rest⟩ := bindRun run
    obtain ⟨rfl,rfl,ok⟩ := step _ _ _ _ _ first
    obtain ⟨eq,more⟩ := ih rest
    refine ⟨eq,?_⟩
    intro y u mem
    rcases List.mem_cons.mp mem with same | later
    · cases same; exact ok
    exact more _ _ later

/-- Keep each sibling's actual state before leaving its private scope. -/
inductive Visits (d : Nat) (t : Check.Ty) (first : St) :
    List _root_.Surface.Pattern → St → St → Prop where
  | nil {b : St} : Visits d t first [] b b
  | cons {b z : St} {p ps a u m ip}
      (enter : Check.enter.run b = .ok ((),a))
      (checked : (Check.patternAt d p t none).run a = .ok (ip,u))
      (agree : Agrees u first)
      (leave : Check.leave.run u = .ok ((),m))
      (later : Visits d t first ps m z) : Visits d t first (p::ps) b z

private theorem visitLoop {ps : List _root_.Surface.Pattern} {acc out : List IPat} {first : St}
    {f : _root_.Surface.Pattern → List IPat → M (ForInStep (List IPat))}
    (step : ∀ p xs s y m, (f p xs).run s = .ok (y,m) →
      ∃ next a ip u, y = .yield next ∧ Check.enter.run s = .ok ((),a) ∧
        (Check.patternAt d p t none).run a = .ok (ip,u) ∧ Agrees u first ∧
        Check.leave.run u = .ok ((),m))
    (run : (forIn ps acc f).run b = .ok (out,z)) : Visits d t first ps b z := by
  induction ps generalizing acc b with
  | nil => cases run; exact .nil
  | cons p ps ih =>
    rw [List.forIn_cons] at run
    obtain ⟨_,_,head,rest⟩ := bindRun run
    obtain ⟨_,_,_,_,rfl,enter,check,agree,leave⟩ := step _ _ _ _ _ head
    exact .cons enter check agree leave (ih rest)

set_option maxHeartbeats 1000000 in
theorem visits {p ps sp ip}
    (empty : locals b = [])
    (run : (Check.patternAt (d+1) (.mk (.or (p::ps)) sp) t none).run b = .ok (ip,z)) :
    ∃ v u, (Check.patternAt d p t none).run b = .ok (v,u) ∧ Visits d t u ps u z := by
  rw [Check.patternAt.eq_def] at run
  dsimp only at run
  obtain ⟨_,_,read,rest⟩ := bindRun run
  cases read
  obtain ⟨v,u,head,rest⟩ := bindRun rest
  obtain ⟨_,_,read,rest⟩ := bindRun rest
  cases read
  obtain ⟨_,_,unique,rest⟩ := bindRun rest
  obtain ⟨rfl,_⟩ := tests (P := fun _ => True) (run := unique) (by
    intro x ty s y a ok
    dsimp only at ok
    split at ok <;> first | contradiction | cases ok; exact ⟨rfl,rfl,trivial⟩)
  obtain ⟨_,_,chain,final⟩ := bindRun rest
  cases final
  refine ⟨v,u,head,visitLoop ?_ chain⟩
  intro alt xs s y m ok
  obtain ⟨_,_,scopedRun,endStep⟩ := bindRun ok
  cases endStep
  obtain ⟨_,_,enter,inside,leave⟩ := BodyHistory.scopeRun scopedRun
  obtain ⟨_,a,pat,rest⟩ := bindRun inside
  obtain ⟨_,_,read,rest⟩ := bindRun rest
  cases read
  obtain ⟨_,_,count,done⟩ := bindRun rest
  cases done
  obtain ⟨rfl,complete⟩ := tests (P := fun x => (locals a).countP (·.1 == x) = 1)
    (run := count) (by
      intro x ty before result after ok
      dsimp only at ok
      split at ok
      · contradiction
      rename_i one
      cases ok
      exact ⟨rfl,rfl,by simpa [locals] using one⟩)
  unfold locals at empty
  simp only [empty,List.length_nil,Nat.sub_zero,List.take_length] at pat complete
  exact ⟨_,_,_,_,rfl,enter,BodyLayout.PatternReplay.erase pat,
    agreement (u := u) enter pat complete,leave⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs.Sibling
