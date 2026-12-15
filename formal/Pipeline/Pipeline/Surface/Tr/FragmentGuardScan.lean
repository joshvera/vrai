import Pipeline.Surface.Tr.FragmentSeriesRun
import Pipeline.Surface.Tr.FragmentLocalGuardStep

/-! # Experimental F0019 / #248, common traversal of measured guards -/

namespace Pipeline.Surface.Tr.Fragment.Series
open _root_.Surface _root_.Surface.Check Syntax Mixed LocalTail Sequential TypedTLA CoveredBody
open CompareGuards (atFuel)
open Scope (Seen)
open LocalGuards (Recorded)

variable {s : Schema} {h : Header} {ss : List SStmt} {e : SExpr} {a : Info}
  {p sp : Span} {st last : St} {id : Nat} {w : Writes}

/-- A guard recognizer supplies only syntax. Both the original numeric
sequence and the mixed sequence discharge the same four obligations. -/
structure Scanner where
  inspect : SExpr → Option Info
  size : ∀ (_s : Schema) (_h : Header) {c a}, inspect c = some a → FitsSize c a
  range : ∀ (_s : Schema) (_h : Header) {c a p}, inspect c = some a →
    Located p c → Fits c.sp a.marks
  consume : ∀ {q c ty outer a p s h id st ss e}, inspect c = some a → a.height ≤ 256 →
    Located p c → Ready s h id st a.marks.types → h.2.selfParam.isSome = true →
    (stepBlockAt checkDepth (.mk (.require c q :: ss) e outer) ty).run st =
      (stepBlockAt checkDepth (.mk ss e outer) ty).run
        (write id (headerKey h) st a.marks.types a.marks.names)
  render : ∀ {e a p} {h : Header} {last s id d}, inspect e = some a → Located p e →
    h.2.selfParam.isSome = true → NamedLt.Plain last → Scalar s id last →
    (∀ q, Inside p q → bvAt (NamedLt.bound h last) q = none) →
    Seen id (NamedLt.bound h last) a.marks → 3 * a.height ≤ d →
    ∃ t : Tm .empty (Model.selfTy .int) .bool,
      tr d .empty (Model.selfTy .int) (NamedLt.bound h last) e = .ok ⟨.bool,t⟩

namespace Scanner
variable (F : Scanner)

/-- All costs are source computations. Unrecognized syntax is refused
by Conditions, independently of the numeric value of cost. -/
def Conditions (ss : List SStmt) := ∀ stmt ∈ ss, ∃ c q a, stmt = .require c q ∧ F.inspect c = some a

def cost : List SStmt → Nat
  | .require c _ :: tail => 1 + ((F.inspect c).map Info.height).getD 0 + cost tail
  | _ => 0

def budget (ss : List SStmt) := 3 * F.cost ss + 4

inductive Plan (F : Scanner) (sp : Span) : List SStmt → Writes → Prop where
  | done : Plan F sp [] ⟨[(sp,.state)],[]⟩
  | guard {c q a ss w} (ok : F.inspect c = some a) (tail : Plan F sp ss w) :
      Plan F sp (.require c q :: ss) (a.marks.thenWrite w)

theorem derive {outer} (placed : Placed h.2) (sig : Signature s h) (input : BodyInput s h)
    (size : Budget s h) (shape : h.2.body = .mk ss (.mk .selfValue sp) outer)
    (forms : F.Conditions ss) :
    h.2.selfParam.isSome = true ∧ F.cost ss ≤ 256 ∧ ∃ w, Plan F sp ss w := by
  refine CompareGuards.scan placed sig input size shape F.Conditions (fun xs => ∃ w, Plan F sp xs w)
    F.cost forms rfl ⟨_,.done⟩ ?_ ?_
  · intro _ _ ok
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨_,_,_,rfl,_⟩ := first
    exact ⟨_,_,rfl,rest⟩
  · intro c q tail v ok _ val ih
    obtain ⟨_,_,_,eq,run⟩ := (List.forall_mem_cons.mp ok).1
    cases eq
    obtain ⟨_,rest⟩ := ih
    have len := F.size s h run val
    exact ⟨by simp [cost,run]; omega,_,.guard run rest⟩

variable {F}

include s h in
theorem Plan.range (plan : Plan F sp ss w) (loc : Suffix p ss (.mk .selfValue sp)) : Fits p w := by
  induction plan generalizing p with
  | done => exact ⟨⟨List.forall_mem_singleton.mpr loc.nil.span,List.pairwise_singleton _ _⟩,
      by simp [LocalRange]⟩
  | @guard c _ _ _ _ ok _ ih =>
    cases c
    obtain ⟨here,_,sub,sep,later⟩ := SuffixAt.require loc
    exact (F.range s h ok here).concat (ih later) here.span sub sep

theorem Plan.run {outer} (plan : Plan F sp ss w) (loc : Suffix p ss (.mk .selfValue sp))
    (has : h.2.selfParam.isSome = true) (slots : Ready s h id st w.types) (small : F.cost ss ≤ 256) :
    (Check.stepBlock (.mk ss (.mk .selfValue sp) outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st w.types w.names) := by
  unfold Check.stepBlock
  induction plan generalizing st p with
  | done => exact step_block_state_ok 99994 outer (slots.self has) (slots.fresh _ (.head _))
  | @guard c _ a _ v ok _ ih =>
    cases c
    obtain ⟨here,_,_,_,later⟩ := SuffixAt.require loc
    have fresh : Ready s h id st (v.types ++ a.marks.types) := slots
    simp only [cost,ok,Option.map_some,Option.getD_some] at small
    rw [F.consume ok (by omega) here fresh.append.1 has,
        ih (st := write id (headerKey h) st a.marks.types a.marks.names) later
          ((fresh.locals a.marks.names).append.2) (by omega)]
    simp only [Writes.thenWrite,write_append]

theorem Plan.render (plan : Plan F sp ss w) (loc : Suffix p ss (.mk .selfValue sp))
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (safe : ∀ q, Inside p q → bvAt (NamedLt.bound h last) q = none)
    (seen : Seen id (NamedLt.bound h last) w) {k : Nat} (room : F.budget ss ≤ k) :
    ∃ t, atFuel h last ss sp k = .ok t := by
  unfold budget at room
  induction plan generalizing p k with
  | done =>
    simp only [cost] at room
    have no : NamedLt.Plain (NamedLt.bound h last).st := by
      rw [show (NamedLt.bound h last).st = last from (Witness.Action.context_frame true h last).1]
      exact plain
    have self : (NamedLt.bound h last).self = some "self" := by
      obtain ⟨_,eq⟩ := Option.isSome_iff_exists.mp has
      simp [NamedLt.bound,Cx.bindState,eq]
    exact ⟨_,(Fuel.self_run (p := sp) (Γ := Model.selfTy .int) (S := .int) .empty
      no self rfl).enough (by omega)⟩
  | @guard c _ a _ v ok _ ih =>
    cases c
    obtain ⟨here,_,sub,_,later⟩ := SuffixAt.require loc
    simp only [cost,ok,Option.map_some,Option.getD_some] at room
    obtain ⟨d,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
    obtain ⟨x,guardTerm⟩ := F.render ok here has plain scalar safe seen.seq.1 (d := d) (by omega)
    obtain ⟨y,suffix⟩ := ih later (fun q i => safe q (sub.trans i)) seen.seq.2 (k := d+1) (by omega)
    refine ⟨(Alg.act .empty .int).req x y,?_⟩
    unfold atFuel at suffix ⊢
    rw [trBlockA.eq_def]
    simp only [BoolTree.atBool guardTerm,suffix]
    rfl


theorem Plan.advance {outer} (plan : Plan F sp ss w) (small : F.cost ss ≤ 256)
    (has : h.2.selfParam.isSome = true) (act : h.2.kind = .action)
    (shape : h.2.body = .mk ss (.mk .selfValue sp) outer) :
    Variant.Advance s h (TypedChain.After h (Recorded s h w)) :=
  LocalGuards.advanceRecorded has act shape (plan.range (s := s) (h := h))
    (fun loc slots => plan.run loc has slots small)

theorem Plan.finish {outer} (plan : Plan F sp ss w) (recorded : Recorded s h w last)
    (shape : h.2.body = .mk ss (.mk .selfValue sp) outer)
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last)
    (scalar : Scalar s id last) (owner : last.names.get? s.state = some (.def_ id))
    {k} (room : F.budget ss ≤ k) : ∃ t, atFuel h last ss sp k = .ok t := by
  obtain ⟨j,st,hs,ready,name,_,_,body,range,seen,_⟩ := recorded
  cases name.symm.trans owner
  obtain ⟨_,sub,loc⟩ := (ready.inputs _ (.head _)).1.suffix shape
  exact plan.render loc has plain scalar
    (fun q i => written_no_bv range.1 ready body plain scalar (sub.trans i)) seen room

def family (F : Scanner) : LocalGuards.Measured F.cost F.budget 772 where
  upper := by decide
  bound := fun _ h => by unfold budget; omega
  conditions := F.Conditions
  plan := fun _ _ sp ss w => F.cost ss ≤ 256 ∧ Plan F sp ss w
  derive := by
    intro s h ss sp outer placed sig input size shape forms
    obtain ⟨has,lim,w,plan⟩ := F.derive placed sig input size shape forms
    exact ⟨has,lim,fun _ _ => ⟨w,lim,plan⟩⟩
  execute := fun p => p.2.advance p.1
  render := fun r p => p.2.finish r

/-- Compute the exact final recording from the raw require list. -/
def analyze (sp : Span) : List SStmt → Option Writes
  | [] => some ⟨[(sp,.state)],[]⟩
  | .require c _ :: ss => do
    let a ← F.inspect c
    return a.marks.thenWrite (← analyze sp ss)
  | _ => none

theorem conditions (ok : F.analyze sp ss = some w) : F.Conditions ss := by
  induction ss generalizing w with
  | nil => simp [Conditions]
  | cons st ss ih =>
    cases st <;> try contradiction
    simp only [analyze,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨_,head,_,tail,_⟩ := ok
    exact List.forall_mem_cons.mpr ⟨⟨_,_,_,rfl,head⟩,ih tail⟩

theorem Plan.exact (p : Plan F sp ss w) : F.analyze sp ss = some w := by
  induction p with
  | done => rfl
  | guard ok _ ih => simp [analyze,ok,ih]

end Scanner
end Pipeline.Surface.Tr.Fragment.Series
