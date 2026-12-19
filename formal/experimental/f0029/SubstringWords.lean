import SubstringInput
import AllResults

namespace F0029.Cohort.Substring
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

def alphabet : List Val := [.int 0,.int 1,.int 2]
def yes (_ : Val) := EvalRes.ok (.bool true)

def extendWord (w d : Val) : EvalRes :=
  match w with
  | .seq xs => .ok (.seq (xs ++ [d]))
  | _ => .err

def children (w : Val) : EvalRes :=
  match buildSet yes (extendWord w) alphabet with
  | some ys => .ok (.set (canonSet ys))
  | none => .err

def unite : EvalRes → EvalRes
  | .ok (.set ys) =>
    match flattenSets ys with
    | some zs => .ok (.set (canonSet zs))
    | none => .err
  | _ => .err

def layer (r : EvalRes) : EvalRes := unite <| match r with
  | .ok (.set xs) =>
    match buildSet yes children xs with
    | some ys => .ok (.set (canonSet ys))
    | none => .err
  | _ => .err

-- Extract the resolved body. Keep the caller environment arbitrary.
def generator (ρ : ValEnv) (go : Val → EvalRes) (arg : Val) : EvalRes :=
  match medium.source.plan.functions with
  | ⟨_,_,_,.recursive key x _ _ body _⟩ :: _ =>
    body.evalIn 0 (Calls.bind (fun _ => none) key go) (ρ.extend x arg)
  | _ => .err

theorem zero (ρ : ValEnv) (go : Val → EvalRes) :
    generator ρ go (.int 0) = .ok (.set [.seq []]) := by kernel_rfl

theorem rule (ρ : ValEnv) (go : Val → EvalRes) (n : Int) :
    generator ρ go (.int n) =
    iteR (.ok (.bool (decide (Val.int n = .int 0)))) (.ok (.set [.seq []]))
      (layer (bindR (Raw.literal (n-1)) go)) := by kernel_rfl

theorem succ (ρ : ValEnv) (go : Val → EvalRes) (k : Nat) (small : k < 8) :
    generator ρ go (.int (k+1)) = layer (go (.int k)) := by
  have ne : (k : Int)+1 ≠ 0 := by omega
  have down : Raw.literal ((k : Int)+1-1) = .ok (.int k) := by
    rw [Int.add_sub_cancel]
    exact ite_eq_left (by constructor <;> omega)
  rw [rule,down]
  simp [ne,iteR,bindR]

def stepWords (xs : List Val) := alphabet.map (fun d => xs ++ [d])
def words : Nat → List (List Val)
  | 0 => [[]]
  | k+1 => (words k).flatMap stepWords

def Generated (k : Nat) (r : EvalRes) : Prop :=
  ∃ xs, r = .ok (.set xs) ∧ ∀ v, v ∈ xs ↔ ∃ w ∈ words k, v = .seq w

theorem build_total {xs : List Val}
    (h : ∀ v ∈ xs, ∃ w, v = Val.seq w) :
    ∃ ys, buildSet yes children xs = some ys ∧
      ∀ y, y ∈ ys ↔ ∃ w, Val.seq w ∈ xs ∧ y = .set (canonSet ((stepWords w).map Val.seq)) := by
  induction xs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons v xs ih =>
    obtain ⟨w,rfl⟩ := h v List.mem_cons_self
    obtain ⟨ys,ok,mem⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have one : children (.seq w) = .ok (.set (canonSet ((stepWords w).map Val.seq))) := by rfl
    refine ⟨.set (canonSet ((stepWords w).map Val.seq)) :: ys,?_,?_⟩
    · rw [buildSet,yes,one,ok]
    · intro y
      simp only [List.mem_cons,mem,Val.seq.injEq]
      constructor
      · rintro (rfl|⟨a,ha,rfl⟩)
        · exact ⟨w,.inl rfl,rfl⟩
        · exact ⟨a,.inr ha,rfl⟩
      · rintro ⟨a,rfl|ha,rfl⟩
        · exact .inl rfl
        · exact .inr ⟨a,ha,rfl⟩

theorem generated_layer {k : Nat} {r : EvalRes} (h : Generated k r) : Generated (k+1) (layer r) := by
  obtain ⟨xs,rfl,mem⟩ := h
  obtain ⟨ys,ok,my⟩ := build_total (xs := xs) fun v hv => by
    obtain ⟨w,_,rfl⟩ := (mem _).mp hv
    exact ⟨w,rfl⟩
  obtain ⟨zs,hz⟩ := flattenSets_isSome (xs := canonSet ys) fun y hy => by
    obtain ⟨w,_,rfl⟩ := (my _).mp (mem_canonSet.mp hy)
    exact ⟨_,rfl⟩
  refine ⟨canonSet zs,?_,?_⟩
  · simp only [layer,ok,unite,hz]
  · intro v
    rw [mem_canonSet,mem_flattenSets hz]
    simp only [mem_canonSet,my,mem,Val.seq.injEq,Val.set.injEq,words,List.mem_flatMap]
    constructor
    · rintro ⟨a,⟨w,⟨u,hu,rfl⟩,rfl⟩,hv⟩
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (mem_canonSet.mp hv)
      exact ⟨b,⟨w,hu,hb⟩,rfl⟩
    · rintro ⟨b,⟨u,hu,hb⟩,rfl⟩
      exact ⟨_,⟨u,⟨u,hu,rfl⟩,rfl⟩,mem_canonSet.mpr (List.mem_map.mpr ⟨b,hb,rfl⟩)⟩

theorem generated (ρ : ValEnv) {n d : Nat} (small : n ≤ 8) (depth : n < d) :
    Generated n (runCalls (generator ρ) d (.int n)) := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => omega
    | succ d =>
      rw [runCalls,show ((0 : Nat) : Int) = 0 from rfl,zero]
      exact ⟨_,rfl,by simp [words]⟩
  | succ n ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [runCalls,show ((n+1 : Nat) : Int) = n+1 from rfl,succ _ _ n (by omega)]
      exact generated_layer (ih (by omega) (by omega))

#print axioms generated
end F0029.Cohort.Substring
