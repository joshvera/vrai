import Pipeline.IR.Ops
import Pipeline.Surface.Tr.Whole.Records.BodyQuantListed

/-! F0019, #440. Count and quote the values of collection and range
fields when they occur inside a listed product or constructor. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open BodyLimits (ScanCx cap boundedPow)
open BodyLayout (Sizing)

namespace Listed
variable {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty} {xs : List Val}
  {a : ScanCx} {d n m : Nat} {t : Check.Ty} {c : Cx}

/-- A quoted element must still denote the same value when the
surrounding collection introduces a variable. -/
def Literal (τ : Ty) (x : Val) : Prop :=
  ∀ {Φ Γ}, ∃ term : Tm Φ Γ τ, quoteAt τ x = some term ∧
    ∀ ρ, evalM elabCfg .empty ρ term.e = .ok x

/-- The ordered, quotable result of the domain itself. -/
structure Enumerates (dom : Tm Φ Γ (.set τ)) (xs : List Val) : Prop where
  run : ∀ ρ, evalM elabCfg .empty ρ dom.e = .ok (.set xs)
  ordered : IR.Inc xs
  each : ∀ x ∈ xs, Literal τ x

def Domain (d : Nat) (a : ScanCx) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx)
    (t : Check.Ty) : Prop :=
  ∀ {n τ m}, Front.lay c.st Front.layDepth t = some τ →
    Counted d a (Sizing.ofType a n .typeDom t) m →
    ∃ dom xs, typeDom n Φ Γ c t = .ok ⟨.set τ,dom⟩ ∧ Enumerates dom xs ∧
      cap xs.length = cap m

def evalTerm (ρ : ValEnv) (term : Tm Φ Γ τ) := evalM elabCfg .empty ρ term.e

theorem quoteList (each : ∀ x ∈ xs, Literal τ x) :
    ∃ terms : List (Tm Φ Γ τ), quoteAllAt τ xs = some terms ∧
      terms.length = xs.length ∧ ∀ ρ, terms.map (evalTerm ρ) = xs.map EvalRes.ok := by
  induction xs with
  | nil => exact ⟨[],by rw [quoteAllAt],rfl,fun _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨t,head,run⟩ := each x (.head _) (Φ := Φ) (Γ := Γ)
    obtain ⟨ts,tail,len,more⟩ := ih fun y mem => each y (.tail _ mem)
    refine ⟨t :: ts,?_,by simp [len],?_⟩
    · rw [quoteAllAt,head,tail]; rfl
    · intro ρ
      rw [List.map_cons,more,List.map_cons,evalTerm,run]

theorem evalSet {terms : List (Tm Φ Γ τ)} {ρ : ValEnv}
    (run : terms.map (evalTerm ρ) = xs.map EvalRes.ok) :
    evalM elabCfg .empty ρ (setLit τ terms).e = .ok (.set (canonSet xs)) := by
  induction terms generalizing xs with
  | nil => cases xs <;> first | contradiction | rfl
  | cons t ts ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨head,tail⟩ := List.cons.inj run
      unfold evalTerm at head
      rw [setLit,Tm.setInsert,evalM,head,ih tail]
      have eq : canonSet (x :: canonSet xs) = canonSet (x :: xs) :=
        IR.canonSet_eq_of (IR.inc_canonSet _) fun z => by simp only [List.mem_cons,mem_canonSet]
      exact congrArg (fun vs => EvalRes.ok (.set vs)) eq

theorem Literal.set (ordered : IR.Inc xs) (each : ∀ x ∈ xs, Literal τ x) :
    Literal (.set τ) (.set xs) := by
  intro Φ Γ
  obtain ⟨ts,quoted,_,runs⟩ := quoteList (Φ := Φ) (Γ := Γ) each
  refine ⟨setLit τ ts,?_,fun ρ => ?_⟩
  · rw [quoteAt,quoted]; rfl
  · rw [evalSet (runs ρ),IR.canonSet_inc ordered]

theorem Enumerates.closed {dom : Tm Φ Γ (.set τ)} (h : Enumerates dom xs) (what : String) :
    ∃ ts : List (Tm Φ Γ τ), closedElems what τ dom.e = .ok ts ∧ ts.length = xs.length ∧
      ∀ ρ, ts.map (evalTerm ρ) = xs.map EvalRes.ok := by
  obtain ⟨ts,quoted,len,run⟩ := quoteList (Φ := Φ) (Γ := Γ) h.each
  exact ⟨ts,by simp only [closedElems,h.run,quoted]; rfl,len,run⟩

/-- These three types have matching domain and value dispatch costs.
In the value branch the result of tyDom passes through closedElems. -/
inductive Direct : Check.Ty → Prop where
  | range {lo hi} : Direct (.range lo hi)
  | set {u} : Direct (.set u)
  | map {u v} : Direct (.map u v)

theorem Domain.listed (dom : Domain d a Φ Γ c t) (direct : Direct t) :
    ListedValues d a Φ Γ c t := by
  intro n τ m lay scan
  cases n with
  | zero => have := scan.size; contradiction
  | succ k =>
    have dispatch : Sizing.ofType a (k+1) .typeDom t = Sizing.ofType a (k+1) .tyVals t := by
      cases direct <;> rfl
    rw [← dispatch] at scan
    obtain ⟨term,xs,run,values,count⟩ := dom lay scan
    obtain ⟨ts,read,len,_⟩ := values.closed "a binder over a type"
    refine ⟨ts,?_,by rw [len,count]⟩
    cases direct <;> rw [typeDom.eq_def] at run <;> rw [tyVals.eq_def] <;>
      simp only [Bool.false_eq_true,↓reduceIte] at run <;> simp only [run] <;> exact read

theorem Domain.bool : Domain d a Φ Γ c .bool := by
  intro n τ m lay scan
  change some Ty.bool = some τ at lay
  cases lay
  have size := scan.size
  match n with
  | 0 | 1 => contradiction
  | k+2 =>
    change Except.ok 2 = _ at size
    cases size
    refine ⟨setLit .bool [Tm.boolLit false,Tm.boolLit true],[.bool false,.bool true],
      ?_,⟨fun _ => rfl,?_,?_⟩,rfl⟩
    · rw [typeDom.eq_def]
      change tyDom (k+1) _ _ _ _ = _
      rw [tyDom.eq_def]; rfl
    · simp [IR.Inc]; rfl
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro _ (rfl | rfl) Φ Γ <;> exact ⟨Tm.boolLit _,by rw [quoteAt],fun _ => rfl⟩

end Listed
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
