import Pipeline.Surface.Tr.Expr

/-! F0019, #248. A sequential match tries arms in source order.
A successful unconditional arm needs no translations for the suffix. -/
namespace Pipeline.Surface.Tr.Fragment.Families.Matching
open _root_.Surface TypedTLA
open Pipeline.Surface.Front (CTy)

variable {Φ : FnTyEnv} {Δ : TyEnv} {cx : Cx} {k : Nat} {τ sty : Ty} {c : CTy}
  {v : Open Φ sty} {arms : List _root_.Surface.Arm} {t : Tm Φ Δ τ}

/-- Check each projection in the environment preceding its binder. Only
the body gets all the extensions. Both translation strategies use this. -/
inductive Bound (body : Open Φ τ) : List (PLet Φ) → (env : TyEnv) → Tm Φ env τ → Prop where
  | done {env a} : body env = .ok a → Bound body [] env a
  | bind {env l ls x b} : l.v env = .ok x →
      Bound body ls (env.extend l.x l.ty) b →
      Bound body (l::ls) env (Tm.letIn l.x x b)

theorem Bound.sound {body : Open Φ τ} {ls} (h : Bound body ls Δ t) :
    wrapLets ls Δ body = .ok t := by
  induction h with
  | done hit => exact hit
  | bind read _ ih => rw [wrapLets,read,ih]; rfl

inductive Ordered (cx : Cx) (c : CTy) (v : Open Φ sty) (Δ : TyEnv) (τ : Ty) :
    Nat → List _root_.Surface.Arm → Tm Φ Δ τ → Prop where
  | empty {k : Nat} : Ordered cx c v Δ τ (k+1) [] (Tm.mapIdx (Tm.mapEmpty .bool τ) (Tm.boolLit false))
  | alternatives {k : Nat} {ps : List _root_.Surface.Pattern} {sp e asp rest b} :
      Ordered cx c v Δ τ k (ps.map (_root_.Surface.Arm.mk · e asp) ++ rest) b →
      Ordered cx c v Δ τ (k+1) (.mk (.mk (.or ps) sp) e asp :: rest) b
  | stop {k : Nat} {pat e asp rest r b} (single : ∀ ps sp, pat ≠ _root_.Surface.Pattern.mk (.or ps) sp)
      (pattern : matchPat .testing k cx pat c sty v = .ok r)
      (body : Bound (fun env => trAt k Φ env r.cx τ e) r.lets Δ b)
      (always : r.isTrue = true) :
      Ordered cx c v Δ τ (k+1) (.mk pat e asp :: rest) b
  | test {k : Nat} {pat e asp rest r b a tail} (single : ∀ ps sp, pat ≠ _root_.Surface.Pattern.mk (.or ps) sp)
      (pattern : matchPat .testing k cx pat c sty v = .ok r)
      (body : Bound (fun env => trAt k Φ env r.cx τ e) r.lets Δ b)
      (conditional : r.isTrue = false) (read : r.cond Δ = .ok a)
      (later : Ordered cx c v Δ τ k rest tail) :
      Ordered cx c v Δ τ (k+1) (.mk pat e asp :: rest) (Tm.ite a b tail)

theorem Ordered.sound (h : Ordered cx c v Δ τ k arms t) :
    trArmsSeq k Φ Δ cx τ c sty v arms = .ok t := by
  induction h with
  | empty => rw [trArmsSeq]; rfl
  | alternatives _ ih => rw [trArmsSeq]; exact ih
  | stop single pat body always =>
    rw [trArmsSeq]
    · simp only [pat,Bind.bind,Except.bind,body.sound,always,↓reduceIte]; rfl
    · exact single
  | test single pat body cond read _ ih =>
    rw [trArmsSeq]
    · simp only [pat,Bind.bind,Except.bind,body.sound,cond,Bool.false_eq_true,↓reduceIte,read,ih]
      rfl
    · exact single

theorem sequential {s : SExpr} {sp : Span} {a : Tm Φ Δ sty} {msg}
    (plain : cx.wantAtRec cx.unit sp = none) (result : cx.tyAt sp = .ok τ)
    (checked : cx.checkTy s.sp = .ok c) (child : tr k Φ Δ cx s = .ok ⟨sty,a⟩)
    (refused : cx.ctorInfo c = .error msg) (finished : msg ≠ exhausted)
    {b : Tm Φ (Δ.extend (cx.temp "ms") sty) τ}
    (branches : Ordered cx.deeper c (fun _ => varAt (cx.temp "ms") sty) _ τ k arms b) :
    tr (k+1) Φ Δ cx (.mk (.match_ s arms) sp) =
      .ok ⟨τ,Tm.letIn (cx.temp "ms") a b⟩ := by
  rw [tr,plain]
  simp only [result,checked,child,refused,Bind.bind,Except.bind,tryTranslation,finished,
    ↓reduceIte,branches.sound]
  rfl

theorem wildcard {e : SExpr} (body : trAt (k+1) Φ Δ cx τ e = .ok t)
    (pat sp : Span) :
    Ordered cx c v Δ τ (k+2) (.mk (.mk .wild pat) e sp :: arms) t := by
  refine .stop (r := ⟨trueO,true,[],cx⟩) (by intros; simp) ?_ (.done body) rfl
  rw [matchPat]
  rfl

theorem integer {e : SExpr} {input : Open Φ .int} {x : Tm Φ Δ .int} {tail : Tm Φ Δ τ}
    (read : input Δ = .ok x) (body : trAt (k+1) Φ Δ cx τ e = .ok t)
    (later : Ordered cx .int input Δ τ (k+1) arms tail) (n : Int) (pat sp : Span) :
    Ordered cx .int input Δ τ (k+2) (.mk (.mk (.int n) pat) e sp :: arms)
      (Tm.ite (Tm.eq x (Tm.intLit n)) t tail) := by
  let test : Open Φ .bool := fun env => do
    return Tm.eq (← (← input env).at? .int "an integer") (Tm.intLit n)
  refine .test (r := ⟨test,false,[],cx⟩) (by intros; simp) ?_ (.done body) rfl ?_ later
  · rw [matchPat]; rfl; simp
  · change test Δ = _
    unfold test
    rw [read]
    rfl

end Pipeline.Surface.Tr.Fragment.Families.Matching
