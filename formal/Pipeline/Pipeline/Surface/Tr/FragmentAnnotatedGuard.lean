import Pipeline.Surface.Tr.FragmentAnnotatedRoot

/-! # Experimental F0019 / #248, annotated guard blocks and measured require lists -/

namespace Pipeline.Surface.Tr.Fragment.Annotated
open _root_.Surface _root_.Surface.Check Syntax TypedTLA Mixed LocalTail Sequential CoveredBody
open Series (Info)
open DualTail (Context push empty)
open Sorted (bindings bindingTail guardInfo bindingScanner)
open CompareGuards (atFuel)
open Scope (Seen)
open LocalGuards (Recorded)

variable {s : Schema} {h : Header} {ss : List SStmt} {e : SExpr} {a : Info}
  {p sp : Span} {st last : St} {id : Nat} {w : Writes} {ρ : Context}

/-- Keep the previous initializer and tail grammars. The inferred
sort is compared with the optional spelling before extending the scope. -/
def walk (ρ : Context) : List SStmt → SExpr → Option Info
  | [], e => bindingTail ρ e
  | b :: ss, e =>
    match b with
    | .let_ (.mk (.path ⟨[x],_⟩) _) ann v _ => do
      let (k,u) ← bindings.pick (bindings.number 16) ρ v
      if agrees k ann then
        return Series.cons u (← walk (push ρ x.text k) ss e)
      else none
    | _ => none

def inspect : SExpr → Option Info
  | .mk (.block (.mk (x :: xs) e _)) sp => (walk empty (x :: xs) e).map (guardInfo sp)
  | _ => none

include s h in
theorem walk_sound (ok : walk ρ ss e = some a) : Line .flag ρ ss e a := by
  induction ss generalizing ρ a with
  | nil => exact .done (Sorted.bindingTail_sound ok)
  | cons b ss ih =>
    simp only [walk] at ok
    split at ok <;> try contradiction
    rename_i x path pat ann value span
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure] at ok
    obtain ⟨⟨j,u⟩,l,r⟩ := ok
    split at r <;> try contradiction
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at r
    obtain ⟨_,next,rfl⟩ := r
    exact .step ⟨x,path,pat,value,span⟩ (by assumption)
      (bindings.sound (fun hit =>
        (Sorted.Initializers.number_sound (I := bindings) (s := s) (h := h) (by decide) hit).direct) l)
      (ih next)

include s h in
theorem sound (ok : inspect e = some a) : Guard e a := by
  rw [inspect.eq_def] at ok
  split at ok <;> try contradiction
  obtain ⟨_,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact .block _ _ (walk_sound (s := s) (h := h) hit)

theorem walk_keep (ok : bindings.walk (bindings.number 16) bindingTail ρ ss e = some a) :
    walk ρ ss e = some a := by
  induction ss generalizing ρ a with
  | nil => exact ok
  | cons b ss ih =>
    simp only [Sorted.Initializers.walk] at ok
    split at ok <;> try contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨⟨_,_⟩,init,_,tail,rfl⟩ := ok
    simp only [walk,init,Option.bind_eq_bind,Option.bind_some,agrees,↓reduceIte,ih tail,pure]

theorem inspect_keep (ok : bindingScanner.inspect e = some a) : inspect e = some a := by
  change bindings.inspectWith bindingTail e = _ at ok
  rw [Sorted.Initializers.inspectWith.eq_def] at ok
  split at ok <;> try contradiction
  obtain ⟨_,run,rfl⟩ := Option.map_eq_some_iff.mp ok
  simp only [inspect,walk_keep run,Option.map_some]


/-- Prefer the old recording verbatim. On a miss, allow nonempty
blocks in initializer and result positions up to the source depth cap. -/
def inspectNested (e : SExpr) : Option Info :=
  match inspect e with
  | some a => some a
  | none =>
    match e with
    | .mk (.block (.mk (b :: ss) t _)) sp =>
      match scan (nestedPick 16) empty (b :: ss) t with
      | some (.flag,u) => some (guardInfo sp u)
      | _ => none
    | _ => none

include s h in
theorem nested_guard (ok : inspectNested e = some a) : ScopedGuard e a := by
  unfold inspectNested at ok
  split at ok
  · cases ok
    exact (sound (s := s) (h := h) (by assumption)).lift
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    exact .block _ _ (scan_sound (nested_sound s h 16) (by assumption))

theorem nested_keep (old : inspect e = some a) : inspectNested e = some a := by
  simp only [inspectNested,old]

/- Reference policy for the prior outer-only annotation route. -/
namespace Outer

def Conditions (ss : List SStmt) := ∀ stmt ∈ ss, ∃ c q a, stmt = .require c q ∧ inspect c = some a

def cost : List SStmt → Nat
  | .require c _ :: tail => 1 + ((inspect c).map Info.height).getD 0 + cost tail
  | _ => 0

def budget (ss : List SStmt) := 3 * cost ss + 4

def analyze (sp : Span) : List SStmt → Option Writes
  | [] => some ⟨[(sp,.state)],[]⟩
  | .require c _ :: ss => do
    let a ← inspect c
    return a.marks.thenWrite (← analyze sp ss)
  | _ => none

end Outer

/-- Keep the exact choice on any guard already covered without the
operator extension. Both the initializer and the tail use formulaPick. -/
def inspectFormula (e : SExpr) : Option Info :=
  match inspectNested e with
  | some a => some a
  | none =>
    match e with
    | .mk (.block (.mk (b :: ss) t _)) sp =>
      match scan (formulaPick 16) empty (b :: ss) t with
      | some (.flag,u) => some (guardInfo sp u)
      | _ => none
    | _ => none

include s h in
theorem formula_guard (ok : inspectFormula e = some a) : ScopedGuard e a := by
  unfold inspectFormula at ok
  split at ok
  · cases ok
    exact nested_guard (s := s) (h := h) (by assumption)
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    exact .block _ _ (scan_sound (formula_sound s h 16) (by assumption))

theorem formula_keep (old : inspectNested e = some a) : inspectFormula e = some a := by
  simp only [inspectFormula,old]

/- Reference policy before composition through Boolean operators. -/
namespace Blocks

def Conditions (ss : List SStmt) := ∀ stmt ∈ ss, ∃ c q a, stmt = .require c q ∧ inspectNested c = some a

def cost : List SStmt → Nat
  | .require c _ :: tail => 1 + ((inspectNested c).map Info.height).getD 0 + cost tail
  | _ => 0

def budget (ss : List SStmt) := 3 * cost ss + 4

def analyze (sp : Span) : List SStmt → Option Writes
  | [] => some ⟨[(sp,.state)],[]⟩
  | .require c _ :: ss => do
    let a ← inspectNested c
    return a.marks.thenWrite (← analyze sp ss)
  | _ => none

end Blocks

/-- Keep the entire recording of a previously recognized guard.
Only a miss starts the extended comparison walk. -/
def inspectCompare (e : SExpr) : Option Info :=
  match inspectFormula e with
  | some a => some a
  | none =>
    match e with
    | .mk (.block (.mk (b :: ss) t _)) sp =>
      match scan (comparisonPick 16) empty (b :: ss) t with
      | some (.flag,u) => some (guardInfo sp u)
      | _ => none
    | _ => none

include s h in
theorem compare_guard (ok : inspectCompare e = some a) : ScopedGuard e a := by
  unfold inspectCompare at ok
  split at ok
  · cases ok
    exact formula_guard (s := s) (h := h) (by assumption)
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    exact .block _ _ (scan_sound (comparison_sound s h 16) (by assumption))

theorem compare_keep (old : inspectFormula e = some a) : inspectCompare e = some a := by
  simp only [inspectCompare,old]

/- Reference policy before integer operands gained annotated blocks. -/
namespace Operators

def Conditions (ss : List SStmt) := ∀ stmt ∈ ss, ∃ c q a, stmt = .require c q ∧ inspectFormula c = some a

def cost : List SStmt → Nat
  | .require c _ :: tail => 1 + ((inspectFormula c).map Info.height).getD 0 + cost tail
  | _ => 0

def budget (ss : List SStmt) := 3 * cost ss + 4

def analyze (sp : Span) : List SStmt → Option Writes
  | [] => some ⟨[(sp,.state)],[]⟩
  | .require c _ :: ss => do
    let a ← inspectFormula c
    return a.marks.thenWrite (← analyze sp ss)
  | _ => none

end Operators

/-- Previously recognized guards keep their entire old trace. The
new branch admits arithmetic above annotated integer operands. -/
def inspectArithmetic (e : SExpr) : Option Info :=
  match inspectCompare e with
  | some a => some a
  | none =>
    match e with
    | .mk (.block (.mk (b :: ss) t _)) sp =>
      match scan (arithmeticPick 16) empty (b :: ss) t with
      | some (.flag,u) => some (guardInfo sp u)
      | _ => none
    | _ => none

include s h in
theorem arithmetic_guard (ok : inspectArithmetic e = some a) : ScopedGuard e a := by
  unfold inspectArithmetic at ok
  split at ok
  · cases ok
    exact compare_guard (s := s) (h := h) (by assumption)
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    exact .block _ _ (scan_sound (arithmeticPick_sound s h 16) (by assumption))

theorem arithmetic_keep (old : inspectCompare e = some a) : inspectArithmetic e = some a := by
  simp only [inspectArithmetic,old]

/- Reference policy for direct annotated comparisons. -/
namespace Comparisons

def Conditions (ss : List SStmt) := ∀ stmt ∈ ss, ∃ c q a, stmt = .require c q ∧ inspectCompare c = some a

def cost : List SStmt → Nat
  | .require c _ :: tail => 1 + ((inspectCompare c).map Info.height).getD 0 + cost tail
  | _ => 0

def budget (ss : List SStmt) := 3 * cost ss + 4

def analyze (sp : Span) : List SStmt → Option Writes
  | [] => some ⟨[(sp,.state)],[]⟩
  | .require c _ :: ss => do
    let a ← inspectCompare c
    return a.marks.thenWrite (← analyze sp ss)
  | _ => none

end Comparisons

/-- Preserve the complete previous trace before extending the
binding walk to arithmetic over annotated blocks. -/
def inspectTyped (e : SExpr) : Option Info :=
  match inspectArithmetic e with
  | some a => some a
  | none =>
    match e with
    | .mk (.block (.mk (b :: ss) t _)) sp =>
      match scan (typedPick 16) empty (b :: ss) t with
      | some (.flag,u) => some (guardInfo sp u)
      | _ => none
    | _ => none

include s h in
theorem typed_guard (ok : inspectTyped e = some a) : ScopedGuard e a := by
  unfold inspectTyped at ok
  split at ok
  · cases ok
    exact arithmetic_guard (s := s) (h := h) (by assumption)
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    exact .block _ _ (scan_sound (typedPick_sound s h 16) (by assumption))

theorem typed_keep (old : inspectArithmetic e = some a) : inspectTyped e = some a := by
  simp only [inspectTyped,old]

/- Reference policy for arithmetic in comparisons alone. -/
namespace ArithmeticGuards

def Conditions (ss : List SStmt) := ∀ stmt ∈ ss, ∃ c q a, stmt = .require c q ∧ inspectArithmetic c = some a

def cost : List SStmt → Nat
  | .require c _ :: tail => 1 + ((inspectArithmetic c).map Info.height).getD 0 + cost tail
  | _ => 0

def budget (ss : List SStmt) := 3 * cost ss + 4

def analyze (sp : Span) : List SStmt → Option Writes
  | [] => some ⟨[(sp,.state)],[]⟩
  | .require c _ :: ss => do
    let a ← inspectArithmetic c
    return a.marks.thenWrite (← analyze sp ss)
  | _ => none

end ArithmeticGuards

/-- Preserve the entire existing trace on a block hit. A direct
require inspects its condition in the empty lexical environment. -/
def inspectRoot (e : SExpr) : Option Info :=
  match inspectTyped e with
  | some a => some a
  | none =>
    match typedPick 16 empty e with
    | some (.flag,a) => some a
    | _ => none

include s h in
theorem root_guard (ok : inspectRoot e = some a) : ScopedValue .flag empty e a := by
  unfold inspectRoot at ok
  split at ok
  · cases ok
    exact (typed_guard (s := s) (h := h) (by assumption)).value
  split at ok <;> try contradiction
  cases ok
  exact typedPick_sound s h 16 (by assumption)

theorem root_keep (old : inspectTyped e = some a) : inspectRoot e = some a := by
  simp only [inspectRoot,old]

/- Reference policy for nonempty blocks at the require root. -/
namespace TypedGuards

def Conditions (ss : List SStmt) := ∀ stmt ∈ ss, ∃ c q a, stmt = .require c q ∧ inspectTyped c = some a

def cost : List SStmt → Nat
  | .require c _ :: tail => 1 + ((inspectTyped c).map Info.height).getD 0 + cost tail
  | _ => 0

def budget (ss : List SStmt) := 3 * cost ss + 4

def analyze (sp : Span) : List SStmt → Option Writes
  | [] => some ⟨[(sp,.state)],[]⟩
  | .require c _ :: ss => do
    let a ← inspectTyped c
    return a.marks.thenWrite (← analyze sp ss)
  | _ => none

end TypedGuards

/-- The cost charges the same heights as the unannotated scanner.
Source sizes additionally count the annotation nodes. -/
def Conditions (ss : List SStmt) := ∀ stmt ∈ ss, ∃ c q a, stmt = .require c q ∧ inspectRoot c = some a

def cost : List SStmt → Nat
  | .require c _ :: tail => 1 + ((inspectRoot c).map Info.height).getD 0 + cost tail
  | _ => 0

def budget (ss : List SStmt) := 3 * cost ss + 4

/-- Unlike Series.Scanner, this traversal passes PlainScope to the
checker at each guard and to the translator at the final state. -/
inductive Plan (sp : Span) : List SStmt → Writes → Prop where
  | done : Plan sp [] ⟨[(sp,.state)],[]⟩
  | guard {c q a ss w} (ok : inspectRoot c = some a) (tail : Plan sp ss w) :
      Plan sp (.require c q :: ss) (a.marks.thenWrite w)

theorem derive {outer} (placed : Placed h.2) (sig : Signature s h) (input : BodyInput s h)
    (size : Budget s h) (shape : h.2.body = .mk ss (.mk .selfValue sp) outer)
    (forms : Conditions ss) :
    h.2.selfParam.isSome = true ∧ cost ss ≤ 256 ∧ ∃ w, Plan sp ss w := by
  refine CompareGuards.scan placed sig input size shape Conditions (fun xs => ∃ w, Plan sp xs w)
    cost forms rfl ⟨_,.done⟩ ?_ ?_
  · intro _ _ ok
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨_,_,_,rfl,_⟩ := first
    exact ⟨_,_,rfl,rest⟩
  · intro c q tail v ok _ val ih
    obtain ⟨_,_,_,eq,run⟩ := (List.forall_mem_cons.mp ok).1
    cases eq
    obtain ⟨_,rest⟩ := ih
    have len := (root_guard (s := s) (h := h) run).size val
    exact ⟨by simp [cost,run]; omega,_,.guard run rest⟩

include s h in
theorem Plan.range (plan : Plan sp ss w) (loc : Suffix p ss (.mk .selfValue sp)) : Fits p w := by
  induction plan generalizing p with
  | done => exact ⟨⟨List.forall_mem_singleton.mpr loc.nil.span,List.pairwise_singleton _ _⟩,
      by simp [LocalRange]⟩
  | @guard c _ _ _ _ ok _ ih =>
    cases c
    obtain ⟨here,_,sub,sep,later⟩ := SuffixAt.require loc
    exact ((root_guard (s := s) (h := h) ok).range here).concat (ih later) here.span sub sep

theorem Plan.run {outer} (plan : Plan sp ss w) (loc : Suffix p ss (.mk .selfValue sp))
    (scope : PlainScope st) (has : h.2.selfParam.isSome = true)
    (slots : Ready s h id st w.types) (small : cost ss ≤ 256) :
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
    rw [(root_guard (s := s) (h := h) ok).consume (by omega) scope here fresh.append.1 has,
        ih (st := write id (headerKey h) st a.marks.types a.marks.names) later (scope_write scope _ _ _ _)
          ((fresh.locals a.marks.names).append.2) (by omega)]
    simp only [Writes.thenWrite,write_append]

theorem Plan.render (plan : Plan sp ss w) (loc : Suffix p ss (.mk .selfValue sp))
    (scope : PlainScope last) (has : h.2.selfParam.isSome = true)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (safe : ∀ q, Inside p q → bvAt (NamedLt.bound h last) q = none)
    (seen : Seen id (NamedLt.bound h last) w) {k : Nat} (room : budget ss ≤ k) :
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
    obtain ⟨x,guardTerm⟩ := (root_guard (s := s) (h := h) ok).render scope here has plain scalar
      safe seen.seq.1 (d := d) (by omega)
    obtain ⟨y,suffix⟩ := ih later (fun q i => safe q (sub.trans i)) seen.seq.2 (k := d+1) (by omega)
    refine ⟨(Alg.act .empty .int).req x y,?_⟩
    unfold atFuel at suffix ⊢
    rw [trBlockA.eq_def]
    simp only [BoolTree.atBool guardTerm,suffix]
    rfl

theorem Plan.advance {outer} (plan : Plan sp ss w) (small : cost ss ≤ 256)
    (has : h.2.selfParam.isSome = true) (act : h.2.kind = .action)
    (shape : h.2.body = .mk ss (.mk .selfValue sp) outer) :
    Variant.Advance s h (TypedChain.After h (Recorded s h w)) :=
  LocalGuards.advanceScoped has act shape (plan.range (s := s) (h := h))
    (fun loc slots plain => plan.run loc plain has slots small)

theorem Plan.finish {outer} (plan : Plan sp ss w) (recorded : Recorded s h w last)
    (shape : h.2.body = .mk ss (.mk .selfValue sp) outer)
    (scope : PlainScope last) (has : h.2.selfParam.isSome = true)
    (plain : NamedLt.Plain last)
    (scalar : Scalar s id last) (owner : last.names.get? s.state = some (.def_ id))
    {k} (room : budget ss ≤ k) : ∃ t, atFuel h last ss sp k = .ok t := by
  obtain ⟨j,st,hs,ready,name,_,_,body,range,seen,_⟩ := recorded
  cases name.symm.trans owner
  obtain ⟨_,sub,loc⟩ := (ready.inputs _ (.head _)).1.suffix shape
  exact plan.render loc scope has plain scalar
    (fun q i => written_no_bv range.1 ready body plain scalar (sub.trans i)) seen room

/-- Compute the exact final recording from the raw require list. -/
def analyze (sp : Span) : List SStmt → Option Writes
  | [] => some ⟨[(sp,.state)],[]⟩
  | .require c _ :: ss => do
    let a ← inspectRoot c
    return a.marks.thenWrite (← analyze sp ss)
  | _ => none

theorem conditions (ok : analyze sp ss = some w) : Conditions ss := by
  induction ss generalizing w with
  | nil => simp [Conditions]
  | cons st ss ih =>
    cases st <;> try contradiction
    simp only [analyze,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨_,head,_,tail,_⟩ := ok
    exact List.forall_mem_cons.mpr ⟨⟨_,_,_,rfl,head⟩,ih tail⟩

theorem Plan.exact (p : Plan sp ss w) : analyze sp ss = some w := by
  induction p with
  | done => rfl
  | guard ok _ ih => simp [analyze,ok,ih]

end Pipeline.Surface.Tr.Fragment.Annotated
