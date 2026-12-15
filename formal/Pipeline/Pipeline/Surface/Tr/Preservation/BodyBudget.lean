import Pipeline.Surface.Tr.Preservation.Actions

/-! # Experimental F0019, the two independent budgets of a recorded body

Take source depth from one derivation and translation fuel from another.
Neither extra allowance changes the syntax, its context or the checked
operands. The lower bounds below concern Body, not executable failure.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation
open _root_.Surface TypedTLA

variable {id d k : Nat} {cx : Cx} {key : String} {Δ : TyEnv} {ss : List SStmt} {e : SExpr}

variable {flags : List String}

private theorem numberParts {op sp l r t}
    (h : ScalarAt id key cx Δ flags .int d k (.mk (.binary op l r) sp) t) :
    ∃ i j x y, k = j+3 ∧ ScalarAt id key cx Δ flags .int i j l x ∧ ScalarAt id key cx Δ flags .int i j r y := by
  cases h with
  | op _ _ a b _ _ => exact ⟨_,_,_,_,rfl,a,b⟩

-- A single expression in one environment cannot initialize both sorts.
-- A nonempty block either disagrees on the first initializer or inherits
-- the disagreement from its shorter suffix.
private theorem separate {i j t u} (g : GuardAt id key cx Δ flags d k e t)
    (n : ScalarAt id key cx Δ flags .int i j e u) : False := by
  generalize sum : k+j = total
  induction total using Nat.strongRecOn generalizing cx Δ flags d k i j e with
  | ind total ih =>
    cases n with
    | group _ _ arg =>
      cases g with
      | group _ _ other => exact ih _ (by omega) other arg rfl
    | read _ _ _ typed =>
      cases g with
      | flagRead _ _ _ _ flag => rw [typed] at flag; contradiction
    | op _ add => cases add <;> cases g
    | bindFlag _ _ _ _ init rest =>
      cases g with
      | bindFlag _ _ _ _ _ tail => exact ih _ (by omega) tail rest rfl
      | bindInt _ _ _ _ rhs _ => exact ih _ (by omega) init rhs rfl
    | bindInt _ _ _ _ init rest =>
      cases g with
      | bindFlag _ _ _ _ rhs _ => exact ih _ (by omega) rhs init rfl
      | bindInt _ _ _ _ _ tail => exact ih _ (by omega) tail rest rfl
    | _ => cases g

theorem ScalarAt.recombine {ty t} (left : ScalarAt id key cx Δ flags ty d k e t) (a b : Nat) :
    ∀ {i j u}, ScalarAt id key cx Δ flags ty i j e u →
      ScalarAt id key cx Δ flags ty (a+d) (b+j) e t := by
  induction left with
  | lit n plain =>
    intro _ _ _ other
    cases other
    exact .lit n plain
  | negative n fits plain =>
    intro _ _ _ other
    cases other
    exact .negative n fits plain
  | read x hit bound typed =>
    intro _ _ _ other
    cases other
    exact .read x hit bound typed
  | field x name slot hit =>
    intro _ _ _ other
    cases other
    exact .field x name slot hit
  | op sp add _ _ vl vr il ir =>
    intro i j u other
    obtain ⟨_,_,_,_,rfl,l,r⟩ := numberParts other
    exact .op sp add (il l) (ir r) vl vr

  | flag sp v =>
    intro _ _ _ other
    cases other
    exact .flag sp v
  | lt sp _ _ vl vr il ir =>
    intro _ _ _ other
    cases other with
    | lt _ x y _ _ => exact .lt sp (il x) (ir y) vl vr

  | conj sp _ _ vl vr il ir =>
    intro _ _ _ other
    cases other with
    | conj _ x y _ _ => exact .conj sp (il x) (ir y) vl vr

  | group sp inner _ ih =>
    intro _ _ _ other
    cases other with
    | group _ _ arg => exact .group sp inner (ih arg)
  | neg sp _ ih =>
    intro _ _ _ other
    cases other with
    | neg _ arg => exact .neg sp (ih arg)
  | equal sp l _ vl vr il ir =>
    intro _ _ _ other
    cases other with
    | equal _ x y _ _ => exact .equal sp (il x) (ir y) vl vr
    | intEq _ x _ _ _ => exact (separate l x).elim
  | intEq sp l _ vl vr il ir =>
    intro _ _ _ other
    cases other with
    | intEq _ x y _ _ => exact .intEq sp (il x) (ir y) vl vr
    | equal _ x _ _ _ => exact (separate x l).elim

  | flagRead x live hit bound typed =>
    intro _ _ _ other
    cases other
    exact .flagRead x live hit bound typed
  | bindFlag name fresh label note left _ il ir =>
    intro _ _ _ other
    cases other with
    | bindFlag _ _ _ _ v rest => exact .bindFlag name fresh label note (il v) (ir rest)
    | bindInt _ _ _ _ v _ => exact (separate left v).elim
  | bindInt name fresh label note left _ il ir =>
    intro _ _ _ other
    cases other with
    | bindFlag _ _ _ _ v _ => exact (separate v left).elim
    | bindInt _ _ _ _ v rest => exact .bindInt name fresh label note (il v) (ir rest)

theorem Number.recombine {t} (left : Number id cx key Δ d k e t) (a b : Nat) :
    ∀ {i j u}, Number id cx key Δ i j e u → Number id cx key Δ (a+d) (b+j) e t := by
  exact fun other => ScalarAt.recombine left a b other

theorem GuardAt.recombine {t} (left : GuardAt id key cx Δ flags d k e t) (a b : Nat) :
    ∀ {i j u}, GuardAt id key cx Δ flags i j e u → GuardAt id key cx Δ flags (a+d) (b+j) e t :=
  fun other => ScalarAt.recombine left a b other

theorem Guard.recombine {t} (left : Guard id cx key Δ d k e t) (a b : Nat) :
    ∀ {i j u}, Guard id cx key Δ i j e u → Guard id cx key Δ (a+d) (b+j) e t :=
  fun other => GuardAt.recombine left a b other

/-- Padding on the left commutes definitionally with each constructor's
fixed cost. The two bind continuations use the same extended environment. -/
theorem Body.recombine (left : Body id key cx Δ d k ss e) (a b : Nat) :
    ∀ {i j}, Body id key cx Δ i j ss e → Body id key cx Δ (a+d) (b+j) ss e := by
  induction left with
  | ret p x label hit num =>
    intro _ _ other
    cases other with
    | ret _ _ _ _ rhs => exact .ret p x label hit (num.recombine a b rhs)
  | require sp test _ ih =>
    intro _ _ other
    cases other with
    | require _ cond rest => exact .require sp (test.recombine a b cond) (ih rest)
  | bind x p pat stmt name src dst init _ ih =>
    intro _ _ other
    cases other with
    | bind _ _ _ _ _ _ _ rhs rest =>
      exact .bind x p pat stmt name src dst (init.recombine a b rhs) (ih rest)
  | block sp outer _ ih =>
    intro _ _ other
    cases other with
    | block _ _ inner => exact .block sp outer (ih inner)
  | any sp alts _ ih =>
    intro _ _ other
    cases other with
    | any _ _ arms => exact .any sp alts (fun e mem => ih e mem (arms e mem))

private theorem leastBudget {P : Nat → Prop} {n : Nat} (hit : P n) :
    ∃ m, P m ∧ ∀ j, P j → m ≤ j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases lower : ∃ j, j < n ∧ P j
    · obtain ⟨j,lt,p⟩ := lower
      exact ih j lt p
    · exact ⟨n,hit,fun j p => Nat.le_of_not_lt (fun lt => lower ⟨j,lt,p⟩)⟩

/-- The separate minima can be attained simultaneously, even when
different branches impose the two tightest requirements. -/
theorem Body.budgets (h : Body id key cx Δ d k ss e) :
    ∃ D K, ∀ i j, Body id key cx Δ i j ss e ↔ D ≤ i ∧ K ≤ j := by
  obtain ⟨D,⟨_,hD⟩,lowD⟩ :=
    leastBudget (P := fun i => ∃ j, Body id key cx Δ i j ss e) (n := d) ⟨k,h⟩
  obtain ⟨K,⟨_,hK⟩,lowK⟩ :=
    leastBudget (P := fun j => ∃ i, Body id key cx Δ i j ss e) (n := k) ⟨d,h⟩
  refine ⟨D,K,?_⟩
  intro i j
  constructor
  · exact fun b => ⟨lowD i ⟨j,b⟩,lowK j ⟨i,b⟩⟩
  · rintro ⟨hd,hk⟩
    have joined := hD.recombine (i-D) (j-K) hK
    rw [Nat.sub_add_cancel hd, Nat.sub_add_cancel hk] at joined
    exact joined

end Pipeline.Surface.Tr.Fragment.Preservation
