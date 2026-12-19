import Pipeline.Surface.Tr.Whole.Records.CheckerData

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)
variable {α β κ : Type} [Bound α] [Bound β] {n m : Extent}

namespace Good
variable {a : α} {b : β} {xs : List α} {t u : Check.Ty} {i : Nat}
theorem prod (h : Good n (a,b)) : Good n a ∧ Good n b := h
theorem uncons (h : Good n (a :: xs)) : Good n a ∧ Good n xs :=
  ⟨h _ (.head _),fun _ i => h _ (.tail _ i)⟩
theorem unsome (h : Good n (Option.some a)) : Good n a := h a rfl
theorem setTy (h : Good n (Check.Ty.set t)) : Good n t := by
  cases (show Nominal _ _ from h) with | set p => exact p | scalar x => contradiction
theorem seqTy (h : Good n (Check.Ty.seq t)) : Good n t := by
  cases (show Nominal _ _ from h) with | seq p => exact p | scalar x => contradiction
theorem optTy (h : Good n (Check.Ty.option t)) : Good n t := by
  cases (show Nominal _ _ from h) with | option p => exact p | scalar x => contradiction
theorem tupleTy {ts} (h : Good n (Check.Ty.tuple ts)) : Good n ts := by
  cases (show Nominal _ _ from h) with | list p => exact p | scalar x => contradiction
theorem mapTy (h : Good n (Check.Ty.map t u)) : Good n t ∧ Good n u := by
  cases (show Nominal _ _ from h) with | map p q => exact ⟨p,q⟩ | scalar x => contradiction
theorem named (h : Good n (Check.TypeName.def_ i)) : Good n (Check.Ty.def_ i) :=
  Nominal.single h
theorem allocated (h : Good n (Check.Ty.def_ i)) : i < n.rows := by
  cases (show Nominal _ _ from h) with | single p => exact p | scalar x => contradiction
theorem fn {ps} (h : Good n (Check.Callable.fn ps t)) : Good n ps ∧ Good n t := h
theorem action {ps} (h : Good n (Check.Callable.action ps t)) : Good n ps ∧ Good n t := h
theorem records {fs} (h : Good n (Check.DefKind.struct fs)) : Good n fs := h
theorem variants {cs} (h : Good n (Check.DefKind.variant cs)) : Good n cs := h
theorem first {p : α × β} (h : Good n p) : Good n p.1 := h.1
theorem second {p : α × β} (h : Good n p) : Good n p.2 := h.2
theorem val {x : Check.V} (h : Good n x) : Good n x.ty := h
theorem field {f : Check.Field} (h : Good n f) : Good n f.ty := h
theorem fields {c : Check.Ctor} (h : Good n c) : Good n c.fields := h
theorem kind {d : Check.TypeDef} (h : Good n d) : Good n d.kind := h
theorem scopes {b : Check.Body} (h : Good n b) : Good n b.scopes := h.1
theorem selfTy {b : Check.Body} (h : Good n b) : Good n b.selfTy := h.2.1
theorem owner {b : Check.Body} (h : Good n b) : Good n b.owner := h.2.2
theorem jobOwner {p : Check.Pending} (h : Good n p) : Good n p.owner := h.1.1
theorem jobSubst {p : Check.Pending} (h : Good n p) : Good n p.subst := h.1.2
theorem params {p : Check.ActionCall} (h : Good n p) : Good n p.params := h.1
theorem result {p : Check.ActionCall} (h : Good n p) : Good n p.state := h.2
theorem makePair (x : Good n a) (y : Good n b) : Good n (a,b) := ⟨x,y⟩
theorem makeSet (x : Good n t) : Good n (Check.Ty.set t) := Nominal.set x
theorem makeSeq (x : Good n t) : Good n (Check.Ty.seq t) := Nominal.seq x
theorem makeOption (x : Good n t) : Good n (Check.Ty.option t) := Nominal.option x
theorem makeTuple {ts} (x : Good n ts) : Good n (Check.Ty.tuple ts) := Nominal.list x
theorem makeMap (x : Good n t) (y : Good n u) : Good n (Check.Ty.map t u) := Nominal.map x y
theorem scalar (h : match t with
    | .def_ _ | .tuple _ | .option _ | .set _ | .seq _ | .map .. | .range .. => False
    | _ => True) : Good n t := Nominal.scalar h
theorem makeV {o l f} (h : Good n t) : Good n (Check.V.mk t o l f) := h
theorem makeField {s} (h : Good n t) : Good n (Check.Field.mk s t) := h
theorem makeCtor {x fs} (h : Good n fs) : Good n (Check.Ctor.mk x fs) := h
theorem makeRecords {fs} (h : Good n fs) : Good n (Check.DefKind.struct fs) := h
theorem makeVariants {cs} (h : Good n cs) : Good n (Check.DefKind.variant cs) := h
theorem makeBody {sc haveSelf t owner ctx} (s : Good n sc) (x : Good n t) (y : Good n owner) :
    Good n (Check.Body.mk sc haveSelf t owner ctx) := ⟨s,x,y⟩
theorem qualifiedKey (owner name : String) : s!"{owner}::{name}" ≠ "" := by
  intro empty
  have suffix := (String.append_eq_empty_iff.mp empty).1
  exact (by decide : ("::" : String) ≠ "") (String.append_eq_empty_iff.mp suffix).2

theorem makeJob {u sub} {owner : String} {f : FnItem} (v : Good n t) (s : Good n sub) :
    Good n (Check.Pending.mk u t s!"{owner}::{f.name.text}" f sub) :=
  ⟨⟨v,s⟩,qualifiedKey _ _⟩
theorem makeAction {ts} (h : Good n ts) (r : Good n t) : Good n (Check.Callable.action ts t) := ⟨h,r⟩
theorem makeFn {ts} (h : Good n ts) (r : Good n t) : Good n (Check.Callable.fn ts t) := ⟨h,r⟩
theorem makeCall {s ts} (h : Good n ts) (r : Good n t) : Good n (Check.ActionCall.mk s ts t) := ⟨h,r⟩
theorem yielding (v : Good n a) : Good n (ForInStep.yield a) := v
theorem done (v : Good n a) : Good n (ForInStep.done a) := v
theorem nil : Good n ([] : List α) := by intro a i; contradiction
theorem none : Good n (Option.none : Option α) := by intro a i; contradiction
theorem rewrite {x y : α} (eq : x = y) (v : Good n x) : Good n y := eq ▸ v
theorem branch {p : Prop} [Decidable p] {x y : α} (a : Good n x) (b : Good n y) :
    Good n (if p then x else y) := by split <;> assumption
end Good

theorem allList {xs : List α} (p : ∀ a : α, Good n a) : Good n xs := fun a _ => p a
theorem allOpt {x : Option α} (p : ∀ a : α, Good n a) : Good n x := fun a _ => p a
theorem allPair {p : α × β} (a : ∀ a : α, Good n a) (b : ∀ b : β, Good n b) : Good n p :=
  ⟨a _,b _⟩
theorem allStep {p : ForInStep α} (a : ∀ a : α, Good n a) : Good n p := by
  cases p <;> apply a

theorem goodState {s} (h : State n s) : Good n s := h
theorem sameState {s : St} (h : Good n s) : State n s := h
theorem newer {s : St} (h : n ≤ m) (valid : State n s) : State m s :=
  sameState (Bound.more h (goodState valid))
theorem idsLater {x} (h : n ≤ m) (valid : Ids n x) : Ids m x :=
  fun k v e p i => Nat.lt_of_lt_of_le (valid k v e p i) h.1

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
