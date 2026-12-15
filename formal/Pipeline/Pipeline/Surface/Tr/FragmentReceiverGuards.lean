import Pipeline.Surface.Tr.FragmentAnnotatedTerms

/-! # Experimental F0019 / #248, receiver formulas among scoped require roots -/

namespace Pipeline.Surface.Tr.Fragment.ReceiverGuards
open _root_.Surface _root_.Surface.Check Syntax TypedTLA Mixed LocalTail CoveredBody
open Annotated (inspectRoot root_guard)
open CompareGuards (view atFuel)
open Scope (Seen)
open LocalGuards (Recorded)

variable {s : Schema} {h : Header} {ss : List SStmt} {c : SExpr} {sp p : Span}
  {st last : St} {id : Nat} {w : Writes} {g : Graph}

/-- Decide coverage per occurrence. A grouped formula has no local path
writes. Its field names still have to resolve by independent inference. -/
def Conditions (ss : List SStmt) :=
  ∀ stmt ∈ ss, ∃ c q, stmt = .require c q ∧
    ((inspectRoot c).isSome ∨ ∃ ps flat n, GroupedFormula c ps flat [] n)

def Form (h : Header) :=
  h.2.kind = .action ∧ ∃ ss sp outer,
    h.2.body = .mk ss (.mk .selfValue sp) outer ∧ Conditions ss

def Coverage (g : Graph) :=
  ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Guarded.Prior h ∨ Form h

theorem annotated (old : Annotated.Coverage g) : Coverage g := by
  intro f mem h hit
  rcases old f mem h hit with prior | ⟨act,ss,sp,b,shape,forms⟩
  · exact .inl prior
  refine .inr ⟨act,ss,sp,b,shape,?_⟩
  intro stmt member
  obtain ⟨_,_,_,eq,ok⟩ := forms stmt member
  exact ⟨_,_,eq,.inl (Option.isSome_iff_exists.mpr ⟨_,ok⟩)⟩

theorem comparisons (old : CompareGuards.Coverage g) : Coverage g := by
  intro f mem h hit
  rcases old f mem h hit with prior | ⟨act,ss,sp,b,shape,forms⟩
  · exact .inl prior
  refine .inr ⟨act,ss,sp,b,shape,?_⟩
  intro stmt member
  obtain ⟨_,_,_,_,_,eq,tree⟩ := forms stmt member
  exact ⟨_,_,eq,.inr ⟨_,_,_,tree⟩⟩

/-- Each trBlockA call shares the remaining fuel between the condition
and the suffix. A miss on the scoped route uses the independent depth
bound for grouped formulas, never a per-statement surcharge of 48. -/
def budget : List SStmt → Nat
  | .require c _ :: tail =>
    max (3 * ((inspectRoot c).map Series.Info.height).getD 16 + 2) (budget tail + 1)
  | _ => 4

theorem budget_bound (ss : List SStmt) :
    budget ss ≤ max (Annotated.cost ss + 49) (Annotated.budget ss) := by
  unfold Annotated.budget
  induction ss with
  | nil => decide
  | cons stmt ss ih =>
    cases stmt <;> simp only [budget,Annotated.cost] <;> try omega
    rename_i e _
    cases eq : inspectRoot e <;>
      simp only [Option.map_some,Option.map_none,Option.getD_some,
        Option.getD_none] <;> omega

theorem budget_annotated (old : Annotated.Conditions ss) : budget ss ≤ Annotated.budget ss := by
  unfold Annotated.budget
  induction ss with
  | nil => decide
  | cons stmt ss ih =>
    obtain ⟨first,more⟩ := List.forall_mem_cons.mp old
    obtain ⟨_,_,_,rfl,ok⟩ := first
    have := ih more
    simp only [budget,Annotated.cost,ok,Option.map_some,Option.getD_some]
    omega

/-- The source scan supplies the actual inferred input to the comparison
induction. Keep the existing scoped route whenever it recognizes a root. -/
inductive Head (s : Schema) (h : Header) : SExpr → Writes → Prop where
  | direct {c a} (hit : inspectRoot c = some a) : Head s h c a.marks
  | grouped {c ps flat n} (miss : inspectRoot c = none)
      (tree : GroupedFormula c ps flat [] n) (small : n ≤ 16) (input : Input s (view h) c) :
      Head s h c ⟨ps,[]⟩

inductive Plan (s : Schema) (h : Header) (sp : Span) : List SStmt → Writes → Prop where
  | done : Plan s h sp [] ⟨[(sp,.state)],[]⟩
  | guard {c q ss u v} (head : Head s h c u) (tail : Plan s h sp ss v) :
      Plan s h sp (.require c q :: ss) (u.thenWrite v)

theorem Head.exact (head : Head s h c w) {a} (hit : Annotated.inspectRoot c = some a) :
    w = a.marks := by
  cases head with
  | direct ok => cases Option.some.inj (ok.symm.trans hit); rfl
  | grouped miss => rw [miss] at hit; contradiction

/-- Overlapping guard grammars do not introduce a second recording
order on a list already recognized by the scoped analyzer. -/
theorem Plan.exact {v} (plan : Plan s h sp ss w) (old : Annotated.analyze sp ss = some v) :
    w = v := by
  induction plan generalizing v with
  | done => exact Option.some.inj old
  | guard head _ ih =>
    simp only [Annotated.analyze,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at old
    obtain ⟨_,hit,_,rest,rfl⟩ := old
    rw [head.exact hit,ih rest]

theorem derive {outer} (placed : Placed h.2) (sig : Signature s h) (input : BodyInput s h)
    (size : Sequential.Budget s h) (shape : h.2.body = .mk ss (.mk .selfValue sp) outer)
    (forms : Conditions ss) :
    h.2.selfParam.isSome = true ∧ Annotated.cost ss ≤ 256 ∧ ∃ w, Plan s h sp ss w := by
  refine CompareGuards.scan placed sig input size shape Conditions (fun xs => ∃ w, Plan s h sp xs w)
    Annotated.cost forms rfl ⟨_,.done⟩ ?_ ?_
  · intro _ _ ok
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨_,_,rfl,_⟩ := first
    exact ⟨_,_,rfl,rest⟩
  · rintro c q tail v ok signature val ⟨_,rest⟩
    obtain ⟨_,_,eq,form⟩ := (List.forall_mem_cons.mp ok).1
    cases eq
    cases hit : inspectRoot c with
    | some a =>
      have len := (root_guard (s := s) (h := h) hit).size val
      exact ⟨by simp [Annotated.cost,hit]; omega,_,.guard (.direct hit) rest⟩
    | none =>
      obtain ⟨_,_,_,tree⟩ := form.resolve_left (by simp [hit])
      exact ⟨by simp [Annotated.cost,hit],_,.guard (.grouped hit tree
        (group_bound (s := s) (h := view h) tree val).1
        ⟨placed.guardSignature,signature,rfl,16,false,some .bool,v,val⟩) rest⟩

theorem Head.range (head : Head s h c w) (loc : Located p c) : Fits c.sp w := by
  cases head with
  | direct hit => exact (root_guard (s := s) (h := h) hit).range loc
  | grouped _ tree small input =>
    exact (LocalGuards.Guard.plain tree small input).range loc

theorem Head.consume {q e ty outer} (head : Head s h c w)
    (scope : PlainScope st) (loc : Located p c) (ready : Ready s h id st w.types)
    (has : h.2.selfParam.isSome = true) (small : Annotated.cost (.require c q :: ss) ≤ 256) :
    (stepBlockAt checkDepth (.mk (.require c q :: ss) e outer) ty).run st =
      (stepBlockAt checkDepth (.mk ss e outer) ty).run (write id (headerKey h) st w.types w.names) := by
  cases head with
  | direct hit =>
    simp only [Annotated.cost,hit,Option.map_some,Option.getD_some] at small
    exact (root_guard (s := s) (h := h) hit).consume (by omega) scope loc ready has
  | grouped _ tree bound input => exact CompareGuards.consume tree bound input loc ready has

theorem Head.render (head : Head s h c w) (scope : PlainScope last) (loc : Located p c)
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (safe : ∀ q, Inside p q → bvAt (NamedLt.bound h last) q = none)
    (seen : Seen id (NamedLt.bound h last) w) {d : Nat}
    (room : 3 * ((inspectRoot c).map Series.Info.height).getD 16 ≤ d) :
    ∃ t : Tm .empty (Model.selfTy .int) .bool,
      tr d .empty (Model.selfTy .int) (NamedLt.bound h last) c = .ok ⟨.bool,t⟩ := by
  cases head with
  | direct hit =>
    simp only [hit,Option.map_some,Option.getD_some] at room
    exact (root_guard (s := s) (h := h) hit).render scope loc has plain scalar safe seen room
  | grouped miss tree small input =>
    simp only [miss,Option.map_none,Option.getD_none] at room
    have env := CompareGuards.context has last
    have run := group_translate tree plain scalar input loc (by rw [env]; exact safe)
      (.inl (by rw [env]; exact seen.1)) (by simp [Names]) d (by omega)
    rw [env] at run
    exact run

end Pipeline.Surface.Tr.Fragment.ReceiverGuards
