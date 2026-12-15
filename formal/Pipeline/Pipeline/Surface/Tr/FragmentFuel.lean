import Pipeline.Surface.Tr.FragmentScanInduction
import Pipeline.Surface.Tr.FragmentBoolNest

/-! # Experimental F0019 / #248, syntax budgets for predicates and guarded steps

The costs count calls on the longest recursive path. No checker or
translation result is consulted. An unsupported form returns none.
-/

namespace Pipeline.Surface.Tr.Fragment.Fuel
open _root_.Surface Sequential

/-- One tr call at a literal. Both trAt and trBlock take one extra
call between a parent expression and its child. -/
def expression : SExpr → Option Nat
  | .mk (.bool _) _ => some 1
  | .mk (.unary .not e) _ | .mk (.block (.mk [] e _)) _ =>
    (expression e).map (· + 2)
  | _ => none

def predicate : _root_.Surface.Block → Option Nat
  | .mk [] e _ => (expression e).map (· + 2)
  | _ => none

/-- Charge the terminal separately. Each require pays trBlockA
once and gives the same remainder to trAt and the suffix. -/
def guards (base : Nat) : List SStmt → Option Nat
  | [] => some base
  | .require c _ :: ss => do
    let n ← expression c
    let m ← guards base ss
    return max (n+1) m + 1
  | _ => none

def step : _root_.Surface.Block → Option Nat
  | .mk ss (.mk .selfValue _) _ => guards 3 ss
  | _ => none

variable {e : SExpr} {n : Nat} {ss : List SStmt} {h : Header} {s : Schema}

theorem nest (cost : expression e = some n) :
    ∃ ps, BoolNest e ps ∧ n+1 = 2 * ps.length := by
  induction e using expression.induct generalizing n with
  | case1 => cases cost; exact ⟨_,.lit _ _,rfl⟩
  | case2 _ _ ih | case3 _ _ _ ih =>
    rw [expression] at cost
    obtain ⟨a,child,rfl⟩ := Option.map_eq_some_iff.mp cost
    obtain ⟨ps,tree,eq⟩ := ih child
    first
    | exact ⟨_,.neg _ tree,by simp; omega⟩
    | exact ⟨_,.group _ _ tree,by simp; omega⟩
  | case4 => rw [expression.eq_def] at cost; split at cost <;> grind

theorem descent {method d env action want t} (cost : expression e = some n)
    (typed : expr s method d env action want e = some t) : n+1 ≤ 2*d := by
  obtain ⟨ps,tree,eq⟩ := nest cost
  have := tree.bound typed
  omega

/-- Independent descent bounds each guard, but does not pay for
visiting its siblings. Their count is charged to the source node sum. -/
theorem suffix {base d method env action want sizes t} (cost : guards base ss = some n)
    (run : scanAt d s method env action want sizes ss e = some t) :
    ss.length + base ≤ n ∧ n ≤ ss.length + max base (2*d) ∧
      ss.length + (sizes.map (·.nodes)).sum ≤ t.size.nodes ∧
      ∃ v, expr s method d env action want e = some v := by
  refine scan_induction (fun ρ zs tail => ∀ m, guards base tail = some m →
    tail.length + base ≤ m ∧ m ≤ tail.length + max base (2*d) ∧
    tail.length + (zs.map (·.nodes)).sum ≤ t.size.nodes ∧
    ∃ v, expr s method d ρ action want e = some v) run ?_ ?_ n cost
  · intro ρ zs v last shape m nil
    cases nil
    refine ⟨by simp,by simp; omega,?_,v,last⟩
    simp [shape,node]
    omega
  · intro ρ zs st tail _ guard m more
    cases st <;> try contradiction
    rw [guards] at more
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at more
    obtain ⟨a,cond,b,rest,rfl⟩ := more
    obtain ⟨_,_,typed,_,ih⟩ := guard _ _ rfl
    have := descent cond typed
    obtain ⟨low,high,len,last⟩ := ih b rest
    simp [node] at len
    simp only [List.length_cons]
    exact ⟨by omega,by omega,by omega,last⟩

theorem predicate_bound (input : BodyInput s h) (cost : predicate h.2.body = some n) :
    n ≤ 33 := by
  obtain ⟨t,run,_⟩ := input
  unfold predicate at cost
  split at cost <;> try contradiction
  rename_i e sp shape
  rw [shape] at run
  simp only [block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.some.injEq] at run
  obtain ⟨_,typed,_⟩ := run
  obtain ⟨_,val,rfl⟩ := Option.map_eq_some_iff.mp cost
  have := descent val typed
  omega

theorem step_inputs (input : BodyInput s h) (budget : Budget s h) (placed : Syntax.Placed h.2)
    (sig : Signature s h) (cost : step h.2.body = some n) :
    n ≤ 288 ∧ h.2.selfParam.isSome = true := by
  obtain ⟨t,run,_⟩ := input
  have small := budget t run
  unfold step at cost
  split at cost <;> try contradiction
  rename_i ss sp p shape
  rw [shape] at run
  obtain ⟨_,high,len,v,last⟩ := suffix (d := 16) (s := s) (method := h.1.isSome)
    (env := locals h []) (action := h.2.kind == .action) (want := some (resultSort h.2))
    (sizes := []) (e := .mk .selfValue sp) cost run
  refine ⟨by omega,?_⟩
  rw [expr] at last
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at last
  obtain ⟨_,hit,rfl⟩ := last
  have params := sig.2.2
  unfold Params at params
  split at params
  · rename_i absent empty
    simp [locals,formalNames,absent,empty] at hit
  · rename_i present empty
    simp [present]
  · rename_i x ty pos absent one
    have ne := placed.param_name (x := x) (t := ty) (sp := pos) (by simp [one])
    simp [locals,formalNames,absent,one,List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm ne)] at hit
  · contradiction

end Pipeline.Surface.Tr.Fragment.Fuel
