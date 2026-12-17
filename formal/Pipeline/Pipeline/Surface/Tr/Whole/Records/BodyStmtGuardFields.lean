import Pipeline.Surface.Tr.Whole.Records.BodyStmtGuardTerms

/-! F0019, #440. Align the scanner's field order and decreasing fuel
with the checker states and the projections used by subPats. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St M)
open BodyHistory (bindRun)
open Front (CTy lay layDepth)

namespace Guard
variable {Φ : FnTyEnv} {a c : Cx} {b u m z : St} {n d i j : Nat}
  {x : Var} {ξ τ : Ty} {t : CTy} {p : Pattern} {s : Span}
  {ts pts : List Ty} {fs : List Check.Field} {ps : List Pattern}
  {qs : List (Pattern × CTy)} {rs : List (Nat × Pattern × CTy)}

/-- Nested matches can bind locals or allocate temporaries. They must
resolve constructor paths in the scanner's recording and source unit. -/
structure SameSource (c a : Cx) : Prop where
  state : c.st = a.st
  unit : c.unit = a.unit

def Translates (a : Cx) (b : St) (p : Pattern) (t : CTy) (z : St) : Prop :=
  ∀ {Φ : FnTyEnv} {c : Cx} {x : Var} {ξ τ : Ty} {v : Open Φ τ} {n : Nat},
    SameSource c a → lay a.st layDepth t = some τ → Protected c x → Reads x ξ v →
    BodyLimits.pattern a false n t p = .ok () →
    ∃ r, matchPat n c p t τ v = .ok r ∧ Valid x ξ b z c r

/-- Only matching checked children in traversal order. The index need
not increase, since a named pattern may permute or omit fields. -/
inductive Fields (a : Cx) (ts : List Ty) :
    St → List (Pattern × CTy) → List (Nat × Pattern × CTy) → St → Prop where
  | nil {b : St} : Fields a ts b [] [] b
  | cons {b m z : St} {p : Pattern} {t : CTy} {i : Nat} {σ : Ty}
      {qs : List (Pattern × CTy)} {rs : List (Nat × Pattern × CTy)}
      (hit : ts[i]? = some σ) (layout : lay a.st layDepth t = some σ)
      (first : Translates a b p t m) (rest : Fields a ts m qs rs z) :
      Fields a ts b ((p,t)::qs) ((i,p,t)::rs) z

def FieldBudget (a : Cx) (n : Nat) (qs : List (Pattern × CTy)) : Prop :=
  qs.length < n ∧ ∀ q i, (q,i) ∈ qs.zipIdx →
    BodyLimits.pattern a false (n-1-i) q.2 q.1 = .ok ()

private theorem loopSeen {xs : List ((Pattern × CTy) × Nat)} {k : Nat}
    (scan : (do for ((q,t),j) in xs do BodyLimits.pattern a false (k-j) t q
                BodyLimits.budget a s n "pattern fields") = .ok ()) :
    0 < n ∧ ∀ q i, (q,i) ∈ xs → BodyLimits.pattern a false (k-i) q.2 q.1 = .ok () := by
  induction xs with
  | nil =>
    rw [List.forIn_nil] at scan
    cases n with
    | zero => contradiction
    | succ => exact ⟨Nat.succ_pos _,by simp⟩
  | cons x xs ih =>
    obtain ⟨⟨q,t⟩,j⟩ := x
    rw [List.forIn_cons] at scan
    cases h : BodyLimits.pattern a false (k-j) t q with
    | error _ =>
      simp only [h,Bind.bind,Except.bind] at scan
      contradiction
    | ok v =>
      cases v
      simp only [h,Bind.bind,Except.bind,pure,Except.pure] at scan
      obtain ⟨room,all⟩ := ih scan
      refine ⟨room,?_⟩
      intro pair i mem
      rcases List.mem_cons.mp mem with eq | hit
      · cases eq; exact h
      · exact all _ _ hit

def checkFields (a : Cx) (s : Span) (n cost : Nat) (xs : List (Pattern × CTy)) :
    BodyLimits.Result := do
  for ((p,t),i) in xs.zipIdx do BodyLimits.pattern a false (n-cost-i) t p
  BodyLimits.budget a s (n+1-cost-xs.length) "pattern fields"

theorem fieldBudget {cost} (scan : checkFields a s n cost qs = .ok ()) :
    FieldBudget a (n+1-cost) qs := by
  obtain ⟨room,all⟩ := loopSeen (xs := qs.zipIdx) (k := n-cost)
    (n := n+1-cost-qs.length) (a := a) (s := s) scan
  rw [show n-cost = n+1-cost-1 by omega] at all
  exact ⟨by omega,all⟩

theorem FieldBudget.cons (budget : FieldBudget a (n+1) ((p,t)::qs)) :
    BodyLimits.pattern a false n t p = .ok () ∧ FieldBudget a n qs := by
  obtain ⟨room,all⟩ := budget
  simp only [List.zipIdx_cons,List.mem_cons,Nat.add_sub_cancel] at all
  refine ⟨all (p,t) 0 (.inl rfl),Nat.lt_of_succ_lt_succ room,?_⟩
  intro q i hit
  have step : (q,i+1) ∈ qs.zipIdx 1 := by
    rw [List.mem_zipIdx_iff_le_and_getElem?_sub]
    simpa using List.mem_zipIdx_iff_getElem?.mp hit
  rw [show n-1-i = n-(i+1) by omega]
  exact all q (i+1) (.inr step)

theorem Fields.run {v : Open Φ (Front.tupTy ts)} {acc : PRes Φ} {start : St} {cx : Cx}
    (fields : Fields a ts b qs rs z) (room : FieldBudget a n qs)
    (same : SameSource c a) (safe : Protected c x) (read : Reads x ξ v)
    (prior : Valid x ξ start b c acc) :
    ∃ r, subPats n cx ts v rs acc = .ok r ∧ Valid x ξ start z c r := by
  induction fields generalizing n acc with
  | nil =>
    cases n
    · exact False.elim (Nat.not_lt_zero _ room.1)
    · rw [subPats.eq_def]; exact ⟨_,rfl,prior⟩
  | @cons b m z q t i σ qs rs hit layout first rest ih =>
    cases n
    · exact False.elim (Nat.not_lt_zero _ room.1)
    obtain ⟨scan,next⟩ := room.cons
    obtain ⟨r,run,ok⟩ := first ⟨prior.state.trans same.state,prior.unit.trans same.unit⟩
      layout (prior.keep _ safe).1 (read.field hit) scan
    have get : ts.getD i .bool = σ := by simp [List.getD,hit]
    subst σ
    rw [subPats.eq_def]
    simp only [run,Bind.bind,Except.bind]
    exact ih next (prior.joined ok safe)

abbrev Subs := List (Nat × Pattern)

def projected (fs : List Check.Field) (subs : Subs) : List (Nat × Pattern × CTy) :=
  subs.map fun (i,p) => (i,p,(fs.getD i default).ty)

def Layouts (a : Cx) (cs : List CTy) (ts : List Ty) : Prop :=
  ∀ (i : Nat) t, cs[i]? = some t → ∃ σ, ts[i]? = some σ ∧ lay a.st layDepth t = some σ

theorem tupleLayout {cs : List CTy} (layout : lay a.st layDepth (.tuple cs) = some τ) :
    ∃ ts, τ = Front.tupTy ts ∧ cs.mapM a.lay = .ok ts ∧ Layouts a cs ts := by
  cases cs with
  | nil =>
    have eq : τ = .bool := (Option.some.inj layout).symm
    exact ⟨[],eq,rfl,by intro i t; simp⟩
  | cons t cs =>
    obtain ⟨ts,_,eq,map,_,_⟩ := BodyExpr.projectionLayout (c := a) (i := 0) layout rfl
    refine ⟨ts,eq,map,?_⟩
    intro i u atIndex
    obtain ⟨ts',σ,_,map',hit,lay⟩ := BodyExpr.projectionLayout (c := a) layout atIndex
    cases map.symm.trans map'
    exact ⟨σ,hit,lay⟩

/-- The result of a constructor lookup in the final table. The equations
compare the source fields, the translator index and the sum layout. -/
def Table (a : Cx) (t : CTy) (path : _root_.Surface.Path) (i : Nat)
    (fs : List Check.Field) : Prop :=
  BodyLimits.fields a t path = fs ∧
  ∀ τ, lay a.st layDepth t = some τ → ∃ pts ts,
    ctorOf a t path = .ok (some (i,fs,pts)) ∧ τ = Front.sumTy pts ∧
    pts[i]? = some (Front.tupTy ts) ∧ fs.mapM (a.lay ·.ty) = .ok ts ∧
    Layouts a (fs.map (·.ty)) ts

theorem sameCtor {path} (same : SameSource c a) : ctorOf c t path = ctorOf a t path := by
  obtain ⟨state,unit⟩ := same
  cases c; cases a; cases state; cases unit; rfl

theorem sameLay (same : c.st = a.st) : c.lay = a.lay := by
  funext u; simp only [Cx.lay,same]

theorem Reads.cast (msg : String) {v : Open Φ τ} (input : Reads x ξ v) :
    Reads x ξ (τ := τ) (fun Δ => do (← v Δ).at? τ msg) := by
  intro Δ get
  obtain ⟨y,h⟩ := input get
  simp [h,Tm.at?,Bind.bind,Except.bind,pure,Except.pure]

theorem Fields.payload {subs : Subs} {w : Open Φ (Front.sumTy pts)}
    (fields : Fields a ts b qs (projected fs subs) z) (room : FieldBudget a n qs)
    (same : SameSource c a) (read : Reads x ξ w)
    (index : pts[i]? = some (Front.tupTy ts)) (mapped : fs.mapM (a.lay ·.ty) = .ok ts) :
    ∃ r, Tr.payload (n+1) c (generated "m") pts i fs subs (Front.sumTy pts) w = .ok r ∧
      Valid x ξ b z c r := by
  let v : Open Φ (Front.tupTy ts) := fun _ => varAt (c.temp "p") (Front.tupTy ts)
  obtain ⟨r,run,ok⟩ := fields.run (cx := c.deeper) (v := v) (c := c.deeper) room
    ⟨same.state,same.unit⟩ (protectedTemp (c := c) (.inr rfl)) (variableRead (ξ := Front.tupTy ts)) empty
  let sv : Open Φ (Front.sumTy pts) := fun Δ => do (← w Δ).at? (Front.sumTy pts) "a variant"
  refine ⟨wrap c pts i sv (Front.tupTy ts) r,?_,ok.wrapped (read.cast _) index⟩
  have get : pts.getD i .bool = Front.tupTy ts := by simp [List.getD,index]
  rw [Tr.payload.eq_def]
  unfold projected v at run
  simp only [sameLay same.state,mapped,Bind.bind,Except.bind]
  rw [run]
  rw [← get]
  rfl

end Guard

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
