import Pipeline.Surface.Tr.Whole.Records.BodyExpr
import Pipeline.Surface.Tr.Whole.Records.BodyExprTuple
import Pipeline.Surface.Tr.Whole.Records.BodyExprWrites
import Pipeline.Surface.Tr.Whole.Records.BodySlotCharge

/-! F0019, #440. Pointwise observation of committed checker calls. No
assumption about scope restoration or preservation of an entire table
is built into the traversal. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open _root_.Surface.Check (St M V)
open Slots (Focus Good)

variable {α β : Type} {b a z : St} {d : Nat} {v x : V} {e : SExpr}
  {w : Option Check.Ty}

/-- Keep signature support separate from the bodies reached through
actual formula registrations. A queued method can have formula return
syntax without being registered as a formula. These projections match
the expression lane's `Signatures` and callable-table support. -/
def SignatureSupport (k : Focus) (imp : ImplItem) : Prop :=
  Good k imp.tyArgs ∧ ∀ f ∈ imp.items, Good k f.params ∧ Good k f.ret

def RegisteredBodySupport (k : Focus) (s : St) : Prop :=
  ∀ name f fair u, s.callables.get? name = some (.formula f fair u) → Good (k.home u) f.body

theorem registeredBodies {key : Focus} (calls : Good key b.callables) :
    RegisteredBodySupport key b :=
  fun name _ _ _ hit => calls name _ hit

/-- A traversal can use an existing proof for an entire subcomputation
or descend to the pair of recording calls at a value. The latter sees
both the state after the intrinsic body and the actual input to expectedV. -/
structure Policy where
  checked : {α : Type} → M α → St → Prop
  value : St → St → SExpr → V → Option Check.Ty → Prop

variable {p : Policy}

/-- Each constructor refers to real, successful computations. In
`finish`, only the suffix following the body belongs to this interval.
The body's own effects must be accounted for separately. -/
inductive CommittedInterval (p : Policy) : St → St → Prop where
  | empty {s} : CommittedInterval p s s
  | checked {α : Type} {f : M α} {s t y}
      (run : f.run s = .ok (y,t)) (allow : p.checked f s) : CommittedInterval p s t
  | finish {d : Nat} {b a z m : St} {e : SExpr} {w : Option Check.Ty} {x v : V}
      (visit : BodyExpr.Trace d b e w x a v z)
      (inner : (Check.exprInnerAt (d+1) e w).run b = .ok (x,m))
      (meet : (Check.expectedV e x w).run m = .ok (v,z))
      (allow : p.value a m e x w) : CommittedInterval p a z
  | seq {s t u} (first : CommittedInterval p s t) (second : CommittedInterval p t u) :
      CommittedInterval p s u

/-- The observer chooses the per-call proof, independently of the
checker recursion and of the lexical effect of the surrounding call. -/
structure Preserves (p : Policy) (slot : St → β) : Prop where
  checked : ∀ {α : Type} {f : M α} {s t y},
    f.run s = .ok (y,t) → p.checked f s → slot t = slot s
  value : ∀ {d b e w x a v z m}, BodyExpr.Trace d b e w x a v z →
    (Check.exprInnerAt (d+1) e w).run b = .ok (x,m) →
    (Check.expectedV e x w).run m = .ok (v,z) →
    p.value a m e x w → slot z = slot a

theorem frame {slot : St → β} (law : Preserves p slot)
    (run : CommittedInterval p b z) : slot z = slot b := by
  induction run with
  | empty => rfl
  | checked run allow => exact law.checked run allow
  | finish visit inner meet allow => exact law.value visit inner meet allow
  | seq _ _ first second => exact second.trans first

/-- Like the lexical traversal, compose only successful calls, using
the actual result and intermediate state in each continuation. -/
def Keeps (p : Policy) (f : M α) : Prop :=
  ∀ ⦃s x t⦄, f.run s = .ok (x,t) → CommittedInterval p s t

theorem Keeps.bind {f : M α} {g : α → M β} (first : Keeps p f)
    (next : ∀ x, Keeps p (g x)) : Keeps p (f >>= g) := by
  intro s x t run
  obtain ⟨y,_,pre,post⟩ := bindRun run
  exact .seq (first pre) (next y post)

theorem Keeps.attempt {f : M α} {g : Check.Diag → M α} (first : Keeps p f)
    (retry : ∀ err, Keeps p (g err)) : Keeps p (tryCatch f g) := by
  intro s x t run
  change tryCatch (f.run s) (fun err => (g err).run s) = _ at run
  cases eq : f.run s with
  | error err => rw [eq] at run; exact retry err run
  | ok pair => cases pair; rw [eq] at run; cases run; exact first eq

/-- Replaying the same intrinsic call fixes the input to expectedV.
No caller can choose a more convenient recording mode. -/
theorem complete (visit : BodyExpr.Trace d b e w x a v z) (before : CommittedInterval p b a)
    (safe : ∀ s, (Check.exprInnerAt (d+1) e w).run b = .ok (x,s) →
      p.value a s e x w) : CommittedInterval p b z := by
  obtain ⟨s,inner,meet,_⟩ := visit.continuation
  exact .seq before (.finish visit inner meet (safe s inner))

/-- A leaf is an expression supported by a caller's existing proof. -/
inductive Direct (leaf : SExpr → Prop) : SExpr → Prop where
  | base {x : SExpr} (ok : leaf x) : Direct leaf x
  | receiver {pos} : Direct leaf (.mk .selfValue pos)
  | tuple {xs pos} (items : ∀ x ∈ xs, Direct leaf x) : Direct leaf (.mk (.tuple xs) pos)
  | range {lo hi inc pos} (left : Direct leaf lo) (right : Direct leaf hi) :
      Direct leaf (.mk (.range lo hi inc) pos)

private theorem itemFrames {xs ws vs} (items : BodyExpr.Items d b xs ws z vs)
    (each : ∀ x ∈ xs, ∀ want, Keeps p (Check.exprAt d x want)) :
    CommittedInterval p b z := by
  induction items with
  | nil => exact .empty
  | cons run _ ih =>
    obtain ⟨one,more⟩ := List.forall_mem_cons.mp each
    exact .seq (one _ run) (ih more)

/-- One source occurrence test suffices for both kinds of observer.
Use a live focus only to project the child facts of this expression. -/
def localFocus (sp : Span) : Focus := ⟨⟨0,none,sp,none,none⟩,⟨0,none,false,false⟩⟩

def Apart (sp : Span) (e : SExpr) : Prop :=
  ∃ n, Slots.Apart sp (BodyLimits.Occurrence.visit (n+1) (.expr e))

private theorem localSpan {sp : Span} (h : Good (localFocus sp) e) (real : e.k ≠ .hole) :
    e.sp ≠ sp := Slots.Good.span h real ⟨rfl,rfl⟩

/-- The same descent works for different observations. At every node
pass the local source separation to the observer's own rule. -/
theorem Direct.keeps {leaf : SExpr → Prop} {sp : Span} (shape : Direct leaf e)
    (base : ∀ {x i w}, leaf x → Good (localFocus sp) x → Keeps p (Check.exprAt i x w))
    (other : ∀ {a m x raw w}, _root_.Surface.Expr.sp x ≠ sp → p.value a m x raw w)
    (source : Good (localFocus sp) e) : Keeps p (Check.exprAt d e w) := by
  induction shape generalizing d w with
  | base ok => exact base ok source
  | receiver =>
    intro s x t run
    obtain ⟨i,_,_,_,trace⟩ := BodyExpr.traceExpr run
    refine complete trace ?_ (fun _ _ => other (localSpan source (by intro h; cases h)))
    have body := trace.body
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      have present := (BodyExpr.selfRun body).1
      rw [Check.exprBodyAt.eq_def] at body
      simp only [_root_.Surface.Expr.k,StateT.run_bind,StateT.run_get,pure_bind,present] at body
      cases body
      exact .empty
  | @tuple xs pos _ ih =>
    intro s x t run
    obtain ⟨i,_,_,_,trace⟩ := BodyExpr.traceExpr run
    refine complete trace ?_ (fun _ _ => other (localSpan source (by intro h; cases h)))
    cases i with
    | zero => have body := trace.body; rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      obtain ⟨_,items,_⟩ := BodyExpr.tupleRun trace.body
      have all : Good (localFocus sp) xs := Slots.Good.ofExpr source
      exact itemFrames items (fun e mem _ => ih e mem (all _ mem))
  | range _ _ left right =>
    intro s x t run
    obtain ⟨i,_,_,_,trace⟩ := BodyExpr.traceExpr run
    refine complete trace ?_ (fun _ _ => other (localSpan source (by intro h; cases h)))
    cases i with
    | zero => have body := trace.body; rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      obtain ⟨_,_,_,_,lo,hi⟩ := BodyExpr.intervalRun trace.body
      exact .seq (left (Slots.Good.ofExpr source).1 lo) (right (Slots.Good.ofExpr source).2 hi)

/-- The ordinary type observer uses the intrinsic body's unit, including
for an expression that narrows a literal during the expected check.
Larger traversals supply their own evidence for non-value calls. -/
def ordinarySlot (u : Nat) (sp : Span) (s : St) := s.tyAt.get? (u,sp.lo,sp.hi)

set_option maxHeartbeats 1200000 in
/-- At a generated or synthetic site even a same-span stamp is
private to the instance. The second part of exprInnerAt can append
to typed in instance mode, so the claim is limited to ordinary maps. -/
theorem specializedStamp {m : St} (body : (Check.exprBodyAt d e w).run b = .ok (x,a))
    (stamp : (Check.exprInnerAt (d+1) e w).run b = .ok (x,m))
    (mode : (a.inMono || a.synthetic) = true) :
    (m.inMono || m.synthetic) = true ∧ m.tyAt = a.tyAt ∧ m.wantAt = a.wantAt := by
  rw [Check.exprInnerAt,StateT.run_bind,body,okBind] at stamp
  cases mono : a.inMono <;> cases syn : a.synthetic <;>
    simp only [mono,syn,Bool.false_or,Bool.true_or,Bool.false_eq_true] at mode <;> try contradiction
  all_goals
    repeat' first
      | simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
          pure_bind,Check.unit,mono,syn,Bool.not_false,Bool.not_true,
          Bool.true_or,Bool.false_or,Bool.and_false,Bool.and_true,
          Bool.false_eq_true,↓reduceIte] at stamp
      | split at stamp
      | cases stamp
    all_goals exact ⟨by simp [mono,syn],rfl,rfl⟩

set_option maxHeartbeats 1000000 in
/-- Literal narrowing and a non-literal destination take different
branches. Neither branch may rewrite an ordinary caller's slot. -/
theorem specializedExpected (meet : (Check.expectedV e x w).run a = .ok (v,z))
    (mode : (a.inMono || a.synthetic) = true) :
    z.tyAt = a.tyAt ∧ z.wantAt = a.wantAt := by
  cases w with
  | none => cases meet; exact ⟨rfl,rfl⟩
  | some t =>
    have ok := (BodyExpr.expectedResult meet).1 t rfl
    simp only [Check.expectedV,ok,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte] at meet
    simp only [Check.expectTy,ok,↓reduceIte,pure_bind] at meet
    split at meet <;> split at meet <;> (try split at meet)
    all_goals try solve | cases meet
    all_goals
      obtain ⟨_,_,read,final⟩ := bindRun meet
      cases read
      simp only [mode,↓reduceIte] at final
      repeat' first | cases final | split at final
      all_goals exact ⟨rfl,rfl⟩

def ordinaryPolicy (u : Nat) (sp : Span)
    (check : {α : Type} → M α → St → Prop) : Policy where
  checked := check
  value a _ e _ _ := (a.cur,e.sp.lo,e.sp.hi) ≠ (u,sp.lo,sp.hi) ∨
    (a.inMono || a.synthetic) = true

/-- A source fact at the actual mode suffices. A generated job can
therefore protect an ordinary slot even when its own source overlaps. -/
theorem ordinaryClear {k : Focus} {m : St} {check : {α : Type} → M α → St → Prop}
    (owner : k.key.owner = none) (mode : Slots.Mode.ofState a = k.mode) (away : k.clear e.sp) :
    (ordinaryPolicy k.key.unit k.key.span @check).value a m e x w := by
  by_cases active : (a.inMono || a.synthetic) = true
  · exact .inr active
  left
  intro same
  obtain ⟨unit,lo,hi⟩ := (Prod.mk.inj same).imp_right Prod.mk.inj
  apply away _ (congr (congrArg Span.mk lo) hi)
  rw [Slots.FocusFor.live,← mode,owner]
  exact ⟨unit,ite_eq_right active⟩

/-- This is the direct-write premise at one actual block. There is
no test on a generated body's spans. Its declaration lookups will
still need support at the mode of the declaration. -/
theorem ordinaryBody {r : Slots.Address} {j : Job} {key : String} {f : FnItem}
    (owner : r.owner = none)
    (direct : Slots.generated j = false → Slots.home j = r.unit →
      Slots.Apart r.span (Slots.bodySites f)) :
    Good (⟨r,Slots.localMode j key⟩ : Focus) f.body := by
  apply Slots.child.block (d := checkDepth)
  intro live
  have unit := live.1
  change (Slots.localMode j key).cur = r.unit at unit
  rw [Slots.modeUnit] at unit
  cases gen : Slots.generated j with
  | false => exact direct gen unit
  | true =>
    have off : (Slots.localMode j key).owner = none := live.2.trans owner
    rw [Slots.monoOwner gen] at off
    contradiction

theorem ordinaryFrame {u sp} {check : {α : Type} → M α → St → Prop}
    (run : CommittedInterval (ordinaryPolicy u sp @check) b z)
    (calls : ∀ {α : Type} {f : M α} {s t y}, f.run s = .ok (y,t) →
      check f s → ordinarySlot u sp t = ordinarySlot u sp s) :
    ordinarySlot u sp z = ordinarySlot u sp b := by
  refine frame ⟨calls,?_⟩ run
  intro _ _ _ _ _ _ _ _ _ visit inner meet safe
  rcases safe with apart | mode
  · exact congrArg Prod.fst (visit.otherSite (key := "") apart)
  · obtain ⟨active,save,_⟩ := specializedStamp visit.body inner mode
    unfold ordinarySlot
    rw [(specializedExpected meet active).1,save]

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
