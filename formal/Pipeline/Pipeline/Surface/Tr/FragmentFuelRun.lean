import Pipeline.Surface.Tr.FragmentFuel

/-! # Experimental F0019 / #248, exact cutoffs for real translator calls -/

namespace Pipeline.Surface.Tr.Fragment.Fuel
open _root_.Surface TypedTLA

/-- The same typed object at every sufficient fuel, and precisely the
translator's resource error at every smaller fuel. -/
def Exact {α : Type} (run : Nat → E α) (n : Nat) (v : α) :=
  ∀ k, run k = if n ≤ k then .ok v else fuelErr

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {e : SExpr} {n : Nat}

theorem Exact.enough {α} {run : Nat → E α} {v k} (spec : Exact run n v) (room : n ≤ k) :
    run k = .ok v := by rw [spec k,ite_eq_left room]

theorem Exact.short {α} {run : Nat → E α} {v k} (spec : Exact run n v) (low : k < n) :
    run k = .error "translator: out of fuel" := by rw [spec k,ite_eq_right (by omega)]; rfl

theorem at_bool {t : Tm Φ Γ .bool}
    (child : Exact (fun k => tr k Φ Γ cx e) n ⟨.bool,t⟩) :
    Exact (fun k => trAt k Φ Γ cx .bool e) (n+1) t := by
  simp only [Exact] at child ⊢
  intro k
  cases k with
  | zero => rw [trAt.eq_def,ite_eq_right (by omega)]
  | succ k =>
    rw [trAt.eq_def]
    change (do let v ← tr k Φ Γ cx e; v.at .bool "an expression") = _
    simp only [child k,Nat.succ_le_succ_iff]
    split <;> rfl

/-- Shared by the predicate result and each guard. The syntactic
evidence is obtained from expression alone, without a depth cap. -/
theorem translate (Φ : FnTyEnv) (Γ : TyEnv) (plain : NamedLt.Plain cx.st)
    (cost : expression e = some n) :
    ∃ t : Tm Φ Γ .bool, Exact (fun k => tr k Φ Γ cx e) n ⟨.bool,t⟩ := by
  obtain ⟨ps,tree,eq⟩ := nest cost
  clear eq
  induction tree generalizing n with
  | lit b sp =>
    cases cost
    refine ⟨Tm.boolLit b,?_⟩
    intro k; dsimp only
    cases k with
    | zero => rw [tr.eq_def]; rfl
    | succ k => rw [tr,plain.want,ite_eq_left (by omega)]; rfl
  | neg sp inner ih =>
    rw [expression] at cost
    obtain ⟨a,val,rfl⟩ := Option.map_eq_some_iff.mp cost
    obtain ⟨t,child⟩ := ih val
    refine ⟨Tm.not t,?_⟩
    intro k; dsimp only
    cases k with
    | zero => rw [tr.eq_def,ite_eq_right (by omega)]
    | succ k =>
      have cast := at_bool child
      simp only [Exact] at cast
      rw [tr,plain.want]
      simp only [cast k,Nat.succ_le_succ_iff]
      split <;> rfl
  | group sp p inner ih =>
    rw [expression] at cost
    obtain ⟨a,val,rfl⟩ := Option.map_eq_some_iff.mp cost
    obtain ⟨t,child⟩ := ih val
    refine ⟨t,?_⟩
    intro k; dsimp only
    match k with
    | 0 => rw [tr.eq_def,ite_eq_right (by omega)]
    | 1 => rw [tr,plain.want,ite_eq_right (by omega)]; simp only [trBlock]
    | k+2 =>
      rw [tr,plain.want]
      simp only [trBlock,Nat.succ_le_succ_iff]
      exact child k

theorem pred_run (Φ : FnTyEnv) (Γ : TyEnv) (plain : NamedLt.Plain cx.st)
    (cost : expression e = some n) :
    ∃ t, Exact (fun k => trBlockAt k Φ Γ cx .bool [] e) (n+2) t := by
  obtain ⟨t,child⟩ := translate Φ Γ plain cost
  refine ⟨t,?_⟩
  intro k; dsimp only
  match k with
  | 0 => rw [trBlockAt.eq_def,ite_eq_right (by omega)]
  | 1 => rw [trBlockAt,ite_eq_right (by omega),trBlock.eq_def]; rfl
  | k+2 =>
    rw [trBlockAt,trBlock.eq_def]
    simp only [Nat.succ_le_succ_iff]
    change (do let v ← tr k Φ Γ cx e; v.at .bool "a block") = _
    simp only [Exact] at child
    rw [child k]
    split <;> rfl

/-- Prefixing guards works for an arbitrary terminal cost and suffix.
The proof never sums the two subcalls. Both receive k, and either can
exhaust it. The terminal is established separately for self below. -/
theorem prepend {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
    {base ss rest} {tail : F Γ} (plain : NamedLt.Plain cx.st)
    (cost : guards base ss = some n)
    (last : Exact (fun k => trBlockA k Φ Γ cx F alg out rest e) base tail) :
    ∃ t, Exact (fun k => trBlockA k Φ Γ cx F alg out (ss ++ rest) e) n t := by
  induction ss generalizing n with
  | nil => cases cost; exact ⟨tail,last⟩
  | cons st ss ih =>
    cases st <;> try contradiction
    rw [guards] at cost
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at cost
    obtain ⟨a,cond,b,remaining,rfl⟩ := cost
    obtain ⟨x,term⟩ := translate Φ Γ plain cond
    obtain ⟨y,more⟩ := ih remaining
    have guardTerm := at_bool term
    refine ⟨alg.req x y,?_⟩
    simp only [Exact,List.cons_append] at guardTerm more ⊢
    intro k
    cases k with
    | zero => rw [trBlockA.eq_def,ite_eq_right (by omega)]
    | succ k =>
      rw [trBlockA.eq_def]
      simp only [guardTerm k,more k,Nat.succ_le_succ_iff]
      by_cases aok : a+1 ≤ k <;> by_cases bok : b ≤ k <;>
        simp [Nat.max_le,aok,bok] <;> rfl

theorem self_run {S : Ty} {p : Span} (Φ : FnTyEnv) (plain : NamedLt.Plain cx.st)
    (receiver : cx.self = some "self") (slot : Γ "self" = some S) :
    Exact (fun k => trBlockA k Φ Γ cx _ (Alg.act Φ S) (Out.top S) [] (.mk .selfValue p))
      3 (Ta.ret ⟨.var "self",.var slot⟩) := by
  intro k; dsimp only
  match k with
  | 0 => rw [trBlockA.eq_def]; rfl
  | 1 => simp only [trBlockA,trA]; rfl
  | 2 => simp only [trBlockA,trA,tr]; rfl
  | k+3 =>
    rw [trBlockA.eq_def,ite_eq_left (by omega)]
    change trA (k+2) Φ Γ cx _ (Alg.act Φ S) (Out.top S) (.mk .selfValue p) = _
    rw [trA.eq_def]
    change (do let v ← tr (k+1) Φ Γ cx (.mk .selfValue p)
               (Out.top (Φ := Φ) S).k Γ v) = _
    have var : Tm.var (Φ := Φ) (Γ := Γ) "self" = .ok ⟨S,⟨.var "self",.var slot⟩⟩ := by
      unfold Tm.var
      split <;> rename_i hit <;> rw [slot] at hit
      · cases hit; rfl
      · contradiction
    rw [tr,plain.want]
    simp only [receiver,var,Out.top,Bind.bind,Except.bind,STm.at,Tm.at?,dite_true]
    rfl

theorem step_run {S : Ty} {ss p} (Φ : FnTyEnv) (plain : NamedLt.Plain cx.st)
    (receiver : cx.self = some "self") (slot : Γ "self" = some S)
    (cost : guards 3 ss = some n) :
    ∃ t, Exact (fun k => trBlockA k Φ Γ cx _ (Alg.act Φ S) (Out.top S) ss (.mk .selfValue p)) n t := by
  simpa only [List.append_nil] using prepend plain cost (self_run (p := p) Φ plain receiver slot)

end Pipeline.Surface.Tr.Fragment.Fuel
