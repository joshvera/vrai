import Pipeline.Surface.Tr.Whole.Records.BodyStmtApart

/-! F0019, #440. The action probe can touch the receiver, generic
arguments, value arguments, and the explicit callee resolution. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Apart
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)
open BodyLimits.Occurrence
open Sites
open Calls (CallSite Children)

variable {r : Slot} {d n : Nat} {args : List Arg} {e : Expr}

theorem note {sp} {v : Check.Res} (off : resolution sp ≠ resolution r.sp ∨ v ≠ .fn r.fn) :
    Safe r (Check.noteRes sp v) := by
  intro s t a run hit
  unfold Check.noteRes at run
  obtain ⟨_,_,get,run⟩ := bindRun run
  cases get
  split at run
  · cases run; exact hit
  split at run
  · split at run
    · cases run
      simp only [Slot.hit,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew] at hit ⊢
      split at hit
      · rename_i ins
        have eq := eq_of_beq ins.1
        simp only [Prod.mk.injEq] at eq
        exact False.elim (off.elim (fun h => h (by simp [resolution,eq.2.2.1,eq.2.2.2]))
          (fun h => h (Option.some.inj hit)))
      · exact hit
    · cases run; exact hit
  · cases run; exact hit

def Args (sp : Span) (args : List Arg) :=
  ∀ name e, Arg.mk name e ∈ args → Clear sp (.expr e)

theorem actuals {ps name sp} (values : Values r) (room : Args r.sp args) :
    Safe r (Check.callArgsAt d args ps name sp) := by
  intro s t a run hit
  have go : ∀ {u v}, Children none args u v → r.hit v → r.hit u := by
    intro u v h
    generalize eq : (none : Option Expr) = recv at h
    induction h with
    | refl => exact id
    | receiver some => cases eq; contradiction
    | argument arg run => exact values _ _ _ (room _ _ arg) run
    | ensure run => exact quiet (Calls.Setup.ensure _ _) run
    | trans _ _ l h => exact fun a => l (h a)
  exact go (Calls.arguments run) hit

theorem different {sp target} (room : AtMost (resolution target) (add .resolution sp) 0) :
    resolution sp ≠ resolution target := by
  intro eq
  rw [← eq] at room
  obtain ⟨x,y,h,b⟩ := room
  cases h
  change (resolution sp :: x).count (resolution sp) ≤ x.count (resolution sp) + 0 at b
  simp at b; omega

theorem argsClear {xs : List Arg} {sp}
    (room : AtMost (resolution sp) (xs.forM (argSites n)) 0) : Args sp xs :=
  fun name x mem => ⟨n,room.each arg (.mk name x) mem⟩

theorem methodParts {x m sp pos}
    (room : Clear sp (.expr (.mk (.method x m args) pos))) :
    Clear sp (.expr x) ∧ resolution m.span ≠ resolution sp ∧ Args sp args := by
  obtain ⟨n,room⟩ := room
  cases n with
  | zero => obtain ⟨_,_,h,_⟩ := room; contradiction
  | succ n =>
    rw [visit.eq_def] at room
    have tail := (room.split mark (AtLeast.seq node (AtLeast.seq mark (many (arg (n := n)))))).2
    obtain ⟨recv,tail⟩ := tail.split node (AtLeast.seq mark (many arg))
    obtain ⟨m,a⟩ := tail.split mark (many arg)
    exact ⟨⟨n,recv⟩,different m,argsClear a⟩

theorem callParts {f sp pos} (room : Clear sp (.expr (.mk (.call f args) pos))) :
    Clear sp (.expr f) ∧ Args sp args := by
  obtain ⟨n,room⟩ := room
  cases n with
  | zero => obtain ⟨_,_,h,_⟩ := room; contradiction
  | succ n =>
    rw [visit.eq_def] at room
    have tail := (room.split mark (AtLeast.seq node (many (arg (n := n))))).2
    obtain ⟨fn,a⟩ := tail.split node (many arg)
    exact ⟨⟨n,fn⟩,argsClear a⟩

theorem pathSpan {p sp pos} (room : Clear sp (.expr (.mk (.path p) pos))) :
    resolution p.span ≠ resolution sp := by
  obtain ⟨n,room⟩ := room
  cases n with
  | zero => obtain ⟨_,_,h,_⟩ := room; contradiction
  | succ n =>
    rw [visit.eq_def] at room
    exact different (room.split mark mark).2

theorem genericParts {p ts mem sp pos}
    (room : Clear sp (.expr (.mk (.genericPath p ts mem) pos))) :
    resolution p.span ≠ resolution sp ∧ ∀ t ∈ ts, Clear sp (.ty t) := by
  obtain ⟨n,room⟩ := room
  cases n with
  | zero => obtain ⟨_,_,h,_⟩ := room; contradiction
  | succ n =>
    rw [visit.eq_def] at room
    dsimp only at room
    have tail := (room.split mark (AtLeast.seq mark (many fun _ => node))).2
    obtain ⟨m,a⟩ := tail.split mark (many fun _ => node)
    exact ⟨different m,fun t h => ⟨n,a.each (fun _ => node) t h⟩⟩

private theorem defOf (id) : Safe r (Check.defOf id) := by
  unfold Check.defOf
  exact seq getState fun _ => ret

local macro "action_safe" ne:ident args:ident : tactic => `(tactic|
  repeat' first
    | with_reducible exact ret
    | with_reducible exact getState
    | with_reducible exact defOf _
    | with_reducible exact quiet (Calls.Setup.ensure _ _)
    | with_reducible exact quiet (Calls.Setup.receiverKey _ _)
    | with_reducible exact quiet (Calls.Setup.methodKey _ _ _)
    | with_reducible exact quiet (Calls.Setup.qualify _)
    | with_reducible exact note (Or.inl $ne)
    | with_reducible exact $args _ _ _
    | with_reducible apply seq
    | with_reducible apply branch
    | with_reducible assumption
    | exact failure
    | split | intro a)

theorem action (values : Values r) (room : Clear r.sp (.expr e)) :
    Safe r (Check.actionCallAt d e) := by
  cases d with
  | zero => rw [Check.actionCallAt.eq_def]; exact failure
  | succ d =>
    rw [Check.actionCallAt.eq_def]
    dsimp only
    split
    case' h_4 => exact ret
    all_goals
      rename_i shape
      obtain ⟨kind,pos⟩ := e
      cases shape
    case h_1 x m args =>
      obtain ⟨recv,ne,a⟩ := methodParts room
      have recvRun := values d x none recv
      have actual : ∀ ps name sp, Safe r (Check.callArgsAt d args ps name sp) :=
        fun _ _ _ => actuals values a
      action_safe ne actual
    case h_2 p loc args =>
      obtain ⟨fn,a⟩ := callParts room
      have ne := pathSpan fn
      have actual : ∀ ps name sp, Safe r (Check.callArgsAt d args ps name sp) :=
        fun _ _ _ => actuals values a
      action_safe ne actual
    case h_3 p ts mem loc args =>
      obtain ⟨fn,a⟩ := callParts room
      obtain ⟨ne,items⟩ := genericParts fn
      have actual : ∀ ps name sp, Safe r (Check.callArgsAt d args ps name sp) :=
        fun _ _ _ => actuals values a
      have inst : ∀ key, Safe r (Check.instGenericAt d key ts loc) := by
        intro key
        apply generic
        intro x m n
        obtain ⟨_,h⟩ := items x m
        exact ty values h
      apply seq (quiet (Calls.Setup.qualify _))
      intro base
      have check := inst base
      action_safe ne actual

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Apart
