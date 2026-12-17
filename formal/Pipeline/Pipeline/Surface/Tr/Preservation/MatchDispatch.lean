import Std.Do
import Std.Tactic.Do
import Pipeline.Surface.Tr.Expr
import Pipeline.Surface.Tr.Preservation.MatchArms
import Pipeline.Surface.Tr.Preservation.MatchTag

/-! Experimental F0019 / #249. Compile the constructor list once. Exactly one
guard can contribute a result, even when the selected body yields no rows. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.FirstMatch
open _root_.Surface TypedTLA Pipeline.SymEval Std.Do

abbrev ArmStep (Δ : TyEnv) := Ta .empty Δ .int
abbrev inner (Δ : TyEnv) (cx : Cx) (pts : List Ty) :=
  Δ.extend cx.matchVar (Front.sumTy pts)
abbrev translate (Δ : TyEnv) (cx : Cx) (k : Nat) :=
  trA k .empty Δ cx _ (Alg.act .empty .int) (Out.top .int)

variable {Δ : TyEnv} {cx : Cx} {k : Nat} {s : Schema} {owner : String}
  {arms : List Arm} {pts : List Ty} {P : SExpr → TypedTLA.Action → Prop}

def BodyAt (Δ : TyEnv) (cx : Cx) (k : Nat) (P : SExpr → TypedTLA.Action → Prop)
    (e : SExpr) : Prop :=
  ∃ a, translate Δ cx k e = .ok a ∧ P e a.a

private abbrev Item := (String × List Check.Field) × Nat

/-- This premise isolates one iteration of the actual mapM in trMatchA. -/
private def Iteration (Δ : TyEnv) (cx : Cx) (k : Nat) (arms : List Arm) (pts : List Ty)
    (f : Item → E (ArmStep (inner Δ cx pts))) : Prop :=
  ∀ name i e a g, ctorArm name [] (k+1) arms = .ok ([],e) →
    translate (inner Δ cx pts) cx (k+1) e = .ok a →
    isCtor (Φ := .empty) (generated "m") pts i (fun _ => varAt cx.matchVar _)
      (inner Δ cx pts) = .ok g →
    f ((name,[]),i) = .ok (Ta.req g a)

def constructors (names : List String) : List (String × List Check.Field) :=
  names.map fun name => (name,[])

private def result (cx : Cx) (pts : List Ty) (η : ValEnv) (j : Nat)
    (as : List TypedTLA.Action) :=
  evalActionsM elabCfg (η.extend cx.matchVar (code pts.length j)) as

/-- At an offset past the selected tag the suffix is silent. At the tag,
the earlier guards and the entire suffix are silent. -/
private theorem branches {tags : List String} (ne : pts ≠ [])
    (hs : Arms s owner (BodyAt (inner Δ cx pts) cx (k+1) P) tags arms)
    (names : List String) (offset : Nat) (sub : names ⊆ tags) :
    ∃ bs : List (ArmStep (inner Δ cx pts)),
      (∀ f, Iteration Δ cx k arms pts f →
        ((constructors names).zipIdx offset).mapM f = .ok bs) ∧
      ∀ η j, j < pts.length →
        (j < offset → result cx pts η j (Ta.branches bs).val = ([],false)) ∧
        ∀ l tag, j = offset + l → names[l]? = some tag →
          ∃ e a, selectArm s owner tag arms = some e ∧ P e a ∧
            result cx pts η j (Ta.branches bs).val =
              evalActionM elabCfg (η.extend cx.matchVar (code pts.length j)) a := by
  induction names generalizing offset with
  | nil =>
    refine ⟨[],fun _ _ => rfl,fun η j _ => ⟨fun _ => rfl,?_⟩⟩
    simp
  | cons name names ih =>
    obtain ⟨bs,built,run⟩ := ih (offset+1) (fun _ h => sub (List.mem_cons_of_mem _ h))
    obtain ⟨e,src,dst,a,body,agree⟩ := hs.select name k (sub (by simp))
    obtain ⟨g,test,ev⟩ := guardAt (Δ := Δ) (generated "m") cx.matchVar offset pts ne
    refine ⟨Ta.req g a :: bs,?_,fun η j bound => ?_⟩
    · intro f step
      rw [show constructors (name :: names) = (name,[]) :: constructors names from rfl,
        List.zipIdx_cons,List.mapM_cons,step name offset e a g dst body test,built f step]
      rfl
    · have tail := run η j bound
      have skip (neq : j ≠ offset) :
          result cx pts η j (Ta.branches (Ta.req g a :: bs)).val =
            result cx pts η j (Ta.branches bs).val := by
        simp only [result, Ta.branches, Ta.req, evalActionsM_cons, evalActionM_req, ev η j bound,
          decide_eq_false neq, reqR, List.nil_append, Bool.false_or]
      constructor
      · intro lt
        rw [skip (by omega)]
        exact tail.1 (by omega)
      · intro l tag eq atTag
        cases l with
        | zero =>
          simp only [Nat.add_zero] at eq
          simp only [List.getElem?_cons_zero,Option.some.injEq] at atTag
          subst tag j
          refine ⟨e,a.a,src,agree,?_⟩
          have silent := tail.1 (Nat.lt_succ_self _)
          unfold result at silent ⊢
          simp only [Ta.branches,Ta.req,evalActionsM_cons,evalActionM_req,ev η offset bound,
            decide_true,reqR,silent,List.append_nil,Bool.or_false]
        | succ l =>
          rw [skip (by omega)]
          exact tail.2 l tag (by omega) (by simpa using atTag)

private theorem bindOk {α β} (x : α) (f : α → E β) :
    (Except.ok x >>= f) = f x := rfl

private theorem spec {α : Type} {p : E α} {x : α} (hit : p = .ok x)
    (Q : PostCond α (.except String .pure)) : Triple p (Q.1 x) Q := by
  rw [hit]
  exact fun h => h

private theorem okOfWp {α : Type} {p : E α} {x : α}
    (h : ⦃⌜True⌝⦄ p ⦃⇓ y => ⌜y = x⌝⦄) : p = .ok x := by
  cases p with
  | ok y =>
    change True → y = x at h
    rw [h trivial]
  | error _ =>
    change True → False at h
    exact False.elim (h trivial)

private theorem finish {α β : Type} {p : E α} {x : α} (emit : α → β)
    (retry : String → E β) (hit : p = .ok x) :
    tryTranslation (do let v ← p; pure (emit v)) pure retry = .ok (emit x) := by
  rw [hit]
  rfl

/-- The flat path succeeds, so exhaustion or sequential retry cannot change
the selected arm. Compose the body and guard specifications at their actual fuel. -/
private theorem matchWp {scrut : SExpr} {c : Check.Ty} {names : List String}
    {t : Tm .empty Δ (Front.sumTy pts)} {bs : List (ArmStep (inner Δ cx pts))}
    (check : cx.checkTy scrut.sp = .ok c)
    (term : tr (k+1) .empty Δ cx scrut = .ok ⟨_,t⟩)
    (known : flatNames names arms = true)
    (cs : cx.ctorInfo c = .ok (constructors names)) (types : cx.payloadTys c = .ok pts)
    (built : ∀ f, Iteration Δ cx k arms pts f → ((constructors names).zipIdx).mapM f = .ok bs)
    (Q : PostCond (ArmStep Δ) (.except String .pure)) :
    Triple (trMatchA (k+2) .empty Δ cx _ (Alg.act .empty .int) (Out.top .int) scrut arms)
      (Q.1 (Ta.letAct cx.matchVar t (Ta.any bs))) Q := by
  apply spec
  rw [trMatchA]
  have labels : (constructors names).map Prod.fst = names := by
    simp [constructors,List.map_map,Function.comp_def]
  simp only [check,bindOk,term,cs,labels,known,Bool.not_true,Bool.false_eq_true,↓reduceIte,types]
  apply finish (x := bs) (fun ys => Ta.letAct cx.matchVar t (Ta.any ys))
  apply built
  intro name i e a g selected body test
  simp only [List.map_nil,selected,bindOk,List.mapM_nil,List.isEmpty_nil,↓reduceIte]
  apply okOfWp
  unfold translate inner at body
  unfold inner at test
  have bodyWp := spec body
  have testWp := spec test
  mvcgen [bodyWp, testWp] <;> exact fun h => h

/-- A single translated match works for every input environment and
constructor. The body contract P can describe an empty, erroneous or
multi-row outcome. It is only needed for individual source arms. -/
theorem dispatch {scrut : SExpr} {c : Check.Ty} {names : List String}
    {t : Tm .empty Δ (Front.sumTy pts)}
    (check : cx.checkTy scrut.sp = .ok c)
    (term : tr (k+1) .empty Δ cx scrut = .ok ⟨_,t⟩)
    (known : flatNames names arms = true)
    (cs : cx.ctorInfo c = .ok (constructors names)) (types : cx.payloadTys c = .ok pts)
    (ne : pts ≠ []) (hs : Arms s owner (BodyAt (inner Δ cx pts) cx (k+1) P) names arms) :
    ∃ a, trMatchA (k+2) .empty Δ cx _ (Alg.act .empty .int) (Out.top .int) scrut arms = .ok a ∧
      ∀ η j tag, j < pts.length → names[j]? = some tag →
        evalM elabCfg .empty η t.e = .ok (code pts.length j) →
        ∃ e b, selectArm s owner tag arms = some e ∧ P e b ∧
          evalActionM elabCfg η a.a =
            evalActionM elabCfg (η.extend cx.matchVar (code pts.length j)) b := by
  obtain ⟨bs,built,run⟩ := branches ne hs names 0 (fun _ h => h)
  refine ⟨Ta.letAct cx.matchVar t (Ta.any bs),?_,fun η j tag hj idx ev => ?_⟩
  · apply okOfWp
    have wp := matchWp check term known cs types built
    mvcgen [wp] <;> exact fun h => h
  · obtain ⟨e,b,sel,post,out⟩ := (run η j hj).2 j tag (by omega) idx
    refine ⟨e,b,sel,post,?_⟩
    simp only [Ta.letAct,Ta.any,evalActionM_letAct,ev,bindA,evalActionM_any]
    exact out

end Pipeline.Surface.Tr.Fragment.Preservation.FirstMatch
