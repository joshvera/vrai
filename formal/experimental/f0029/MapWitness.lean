import ModelVerdicts

namespace F0029.Machine
open TypedTLA

/-- Check a proposed map at a draw without enumerating the Cartesian
product. An exact ordered domain rules out duplicate or missing keys. -/
def validDraw : EvalRes → EvalRes → Val → Bool
  | .ok (.set ks), .ok (.set vs), .map es =>
    decide (mapDomain es = canonSet ks) && es.all (fun p => decide (p.2 ∈ canonSet vs))
  | _,_,_ => false

theorem validDraw_sound {n ρ a b x} (h : validDraw (a.eval n ρ) (b.eval n ρ) x = true) :
    ∃ xs, (Term.allMaps a b).eval n ρ = .ok (.set xs) ∧ x ∈ xs := by
  unfold validDraw at h
  split at h <;> try contradiction
  rename_i ks vs es ha hb
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact ⟨_,by simp only [Term.eval,Term.evalIn] at ha hb ⊢; rw [ha,hb],mem_mapsVals.mpr ⟨es,rfl,h⟩⟩

theorem collect_member {x y : Val} {f : Val → Outcomes} {xs : List Val}
    (hx : x ∈ xs) (hy : y ∈ (f x).1) : y ∈ (collect f xs).1 := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    simp only [collect,together,List.mem_append]
    rcases List.mem_cons.mp hx with rfl | rest
    · exact .inl hy
    · exact .inr (ih rest)

/-- Partial witness reader. A miss implies nothing about other choices
or faults elsewhere. Every supplied map must be consumed. -/
def witness (n : Nat) : Step → ValEnv → List Val → Option Val
  | .give e, ρ, [] => match e.eval n ρ with | .ok v => some v | _ => none
  | .letVal x a b, ρ, ds => match a.eval n ρ with
    | .ok v => witness n b (ρ.extend x v) ds
    | _ => none
  | .require a b, ρ, ds =>
    if a.eval n ρ = .ok (.bool true) then witness n b ρ ds else none
  | .over x (.allMaps a b) body, ρ, d :: ds =>
    if validDraw (a.eval n ρ) (b.eval n ρ) d then witness n body (ρ.extend x d) ds else none
  | _,_,_ => none

theorem witness_sound {n b ρ ds v} (ok : witness n b ρ ds = some v) :
    v ∈ (b.run n ρ).1 := by
  induction b,ρ,ds using witness.induct n with
  | case1 _ _ _ eq =>
    simp only [witness,eq,Option.some.injEq] at ok
    simp [Step.run,eq,ok]
  | case3 _ _ _ _ _ _ eq ih | case5 _ _ _ _ eq ih =>
    simp only [witness,eq,↓reduceIte] at ok
    simpa only [Step.run,eq] using ih ok
  | case7 _ _ _ _ _ _ _ h ih =>
    simp only [witness,h,↓reduceIte] at ok
    obtain ⟨xs,eq,mem⟩ := validDraw_sound h
    rw [Step.run,eq]
    exact collect_member (mem_sortVals.mpr mem) (ih ok)
  | _ => simp_all [witness]

end F0029.Machine
