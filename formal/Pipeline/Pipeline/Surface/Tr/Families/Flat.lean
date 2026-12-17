import Pipeline.Surface.Tr.Families.Match

/-! F0019, #248. A flat match shares its arm budget across the
constructor list. The body sees the projected payload bindings. -/
namespace Pipeline.Surface.Tr.Fragment.Families.Matching
open _root_.Surface TypedTLA
open Pipeline.Surface.Front (CTy)

abbrev Constructor := String × List Check.Field
abbrev Cases := List (Constructor × Ty)
abbrev sum (cs : Cases) := Front.sumTy (cs.map Prod.snd)

def Branch (Φ : FnTyEnv) (cx : Cx) (τ : Ty) (k : Nat) (arms : List _root_.Surface.Arm)
    (env : TyEnv) (ctor : Constructor) (p : Ty) : Prop :=
  ∃ binds e ts, ctorArm ctor.1 (ctor.2.map cx.patternField) k arms = .ok (binds,e) ∧
    ctor.2.mapM (cx.lay ·.ty) = .ok ts ∧
    let x := if binds.isEmpty then generated "ignore" else generated "p"
    let pair := fieldLets (Φ := Φ) cx ts x binds
    ∃ b, Bound (fun Δ => trAt k Φ Δ pair.2 τ e) pair.1 (env.extend x p) b

inductive Covered (Φ : FnTyEnv) (cx : Cx) (τ : Ty) (k : Nat) (arms : List _root_.Surface.Arm) :
    TyEnv → Cases → Prop where
  | last {env ctor p} : Branch Φ cx τ k arms env ctor p → Covered Φ cx τ k arms env [(ctor,p)]
  | more {env ctor p next rest} : Branch Φ cx τ k arms env ctor p →
      Covered Φ cx τ k arms (env.extend (generated "m") (sum (next::rest))) (next::rest) →
      Covered Φ cx τ k arms env ((ctor,p)::next::rest)

variable {Φ : FnTyEnv} {cx : Cx} {τ : Ty} {k : Nat} {arms : List _root_.Surface.Arm} {Δ : TyEnv} {cs : Cases}

private theorem chain (h : Covered Φ cx τ k arms Δ cs) (s : Tm Φ Δ (sum cs))
    (run : (env : TyEnv) → Constructor → (p : Ty) → E ((x : Var) × Tm Φ (env.extend x p) τ))
    (one : ∀ env ctor p, Branch Φ cx τ k arms env ctor p → ∃ t, run env ctor p = .ok t) :
    ∃ t, matchChain (generated "m") run Δ cs s = .ok t := by
  induction h with
  | last ready =>
    obtain ⟨⟨x,b⟩,hit⟩ := one _ _ _ ready
    exact ⟨Tm.letIn x s b,by rw [matchChain,hit]; rfl⟩
  | @more env ctor p next rest ready _ ih =>
    obtain ⟨⟨x,b⟩,hit⟩ := one _ _ _ ready
    let tmp := generated "m"
    let ty := sum (next::rest)
    have lookup : env.extend tmp ty tmp = some ty := by simp [TyEnv.extend]
    let v : Tm Φ (env.extend tmp ty) ty := ⟨.var tmp,.var lookup⟩
    have read : varAt tmp ty = .ok v := by
      have term : Tm.var (Φ := Φ) (Γ := env.extend tmp ty) tmp = .ok ⟨ty,v⟩ := by
        unfold Tm.var
        split
        · rename_i t ht
          rw [lookup] at ht
          cases ht
          rfl
        · rename_i ht
          rw [lookup] at ht
          cases ht
      rw [varAt,term]
      simp [STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]
    obtain ⟨r,restHit⟩ := ih v
    refine ⟨Tm.matchSum s x b tmp r,?_⟩
    cases next
    rw [matchChain,hit]
    simp only [Bind.bind,Except.bind]
    erw [read]
    simp only [sum] at restHit
    simp only [restHit]
    rfl

theorem flatArms (known : flatNames (cs.map (·.1.1)) arms = true)
    (h : Covered Φ cx τ k arms Δ cs) (s : Tm Φ Δ (sum cs)) :
    ∃ t, trArms (k+1) Φ Δ cx τ (generated "m") (generated "p") arms cs s = .ok t := by
  rw [trArms]
  simp only [known, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  apply chain h
  intro env ctor p ready
  obtain ⟨binds,e,ts,selected,laid,b,body⟩ := ready
  refine ⟨⟨_,b⟩,?_⟩
  simp only [selected,laid,Bind.bind,Except.bind,body.sound]
  rfl

theorem flat {s : SExpr} {sp : Span} {c : CTy} {ctors : List Constructor} {pts : List Ty}
    (plain : cx.wantAtRec cx.unit sp = none) (result : cx.tyAt sp = .ok τ)
    (checked : cx.checkTy s.sp = .ok c) (names : cx.ctorInfo c = .ok ctors)
    (payloads : cx.payloadTys c = .ok pts) (aligned : ctors.length = pts.length)
    {a : Tm Φ Δ (sum (ctors.zip pts))}
    (child : tr (k+1) Φ Δ cx s = .ok ⟨_,a⟩)
    (known : flatNames ((ctors.zip pts).map (·.1.1)) arms = true)
    (covered : Covered Φ cx τ k arms Δ (ctors.zip pts)) :
    ∃ t, tr (k+2) Φ Δ cx (.mk (.match_ s arms) sp) = .ok ⟨τ,t⟩ := by
  obtain ⟨t,hit⟩ := flatArms known covered a
  refine ⟨t,?_⟩
  rw [tr,plain]
  simp only [result,checked,child,names,payloads,Bind.bind,Except.bind,aligned,bne_self_eq_false,
    Bool.false_eq_true,↓reduceIte,STm.at,Tm.at?,sum,dite_eq_left rfl,pure,Except.pure,Tm.cast]
  erw [hit]
  rfl

/-- Nested patterns can make the flat arm strategy decline a variant.
Only a completed refusal licenses the sequential derivation. -/
theorem retry {s : SExpr} {sp : Span} {c : CTy} {ctors : List Constructor} {pts : List Ty}
    (plain : cx.wantAtRec cx.unit sp = none) (result : cx.tyAt sp = .ok τ)
    (checked : cx.checkTy s.sp = .ok c) (names : cx.ctorInfo c = .ok ctors)
    (payloads : cx.payloadTys c = .ok pts) (aligned : ctors.length = pts.length)
    {a : Tm Φ Δ (sum (ctors.zip pts))} {msg}
    (child : tr k Φ Δ cx s = .ok ⟨_,a⟩)
    (refused : trArms k Φ Δ cx τ (generated "m") (generated "p") arms (ctors.zip pts) a =
      .error msg) (finished : msg ≠ exhausted)
    {b : Tm Φ (Δ.extend (cx.temp "ms") (sum (ctors.zip pts))) τ}
    (branches : Ordered cx.deeper c (fun _ => varAt (cx.temp "ms") (sum (ctors.zip pts)))
      _ τ k arms b) :
    tr (k+1) Φ Δ cx (.mk (.match_ s arms) sp) =
      .ok ⟨τ,Tm.letIn (cx.temp "ms") a b⟩ := by
  rw [tr,plain]
  simp only [result,checked,child,names,payloads,Bind.bind,Except.bind,aligned,bne_self_eq_false,
    Bool.false_eq_true,↓reduceIte,STm.at,Tm.at?,sum,dite_eq_left rfl,pure,Except.pure,Tm.cast]
  erw [refused]
  simp only [tryTranslation,finished,↓reduceIte]
  erw [branches.sound]

end Pipeline.Surface.Tr.Fragment.Families.Matching
