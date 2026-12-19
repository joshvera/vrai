import Pipeline.Surface.Tr.Whole.Records.BodyBoundSignature
import Pipeline.Surface.Tr.Whole.Records.BodyLayoutRange
import Pipeline.Surface.Tr.Whole.Records.BodyStmtGuardTerms

/-! F0019, #440. Range bounds run in a fresh source body. Recover the
scalar type of the saved occurrence even when its payload was folded,
then discharge the conversion wrapper separately from the expression. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface TypedTLA
open BodyLimits (ScanCx boundVisit site typed)
variable {c : ScanCx} {cx : Cx} {sp : Span} {e : SExpr} {k : Nat}
  {key : String} {g : Graph} {m : String} {Φ : FnTyEnv} {Γ : TyEnv}

def IntegerSite (cx : Cx) (sp : Span) : Prop :=
  ∃ t, typed cx sp = some t ∧ Check.isInt t = true

open BodyHistory
variable {cut : Check.St}

/-- Keep the actual intrinsic visit and its exit. An operand checked
without an expectation has the same interface as the outer Int visit. -/
def IntegerVisit (c : ScanCx) (cut : Check.St) (x : SExpr) : Prop :=
  ∃ d b w v a z, ValueRun (d+1) b x w z ∧ Index.Good (Index.extent b) w ∧
    EndpointRegion c cut b z ∧ (Check.exprBodyAt (d+1) x w).run b = .ok (v,a) ∧
    Check.isInt v.ty = true

theorem EndpointRun.integerVisit {d b z v} (run : EndpointRun c key e d b z v)
    (later : Pass.CallFrame z cut) : IntegerVisit c cut e := by
  obtain ⟨i,raw,_,rfl,trace⟩ := BodyExpr.traceExpr run.checked
  have body := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    refine ⟨i,b,_,raw,_,z,⟨_,.inl run.checked⟩,Index.Good.some (Index.Nominal.scalar trivial),
      run.region later,body,?_⟩
    have accepted := trace.accepts _ rfl
    cases eq : raw.ty <;> rw [eq] at accepted <;> first | rfl | contradiction

theorem IntegerVisit.recorded (visit : IntegerVisit c cut e)
    (hc : Check.checkModel g m true = .ok c.st) (ok : site c e.sp = .ok ()) :
    IntegerSite c e.sp := by
  obtain ⟨_,_,_,_,_,_,run,_,region,body,scalar⟩ := visit
  rcases region.agreement run hc ok body with same | ⟨_,nat⟩
  · exact ⟨_,same,scalar⟩
  exact ⟨_,nat,rfl⟩

theorem endpointInteger {u adj}
    (hc : Check.checkModel g m true = .ok c.st)
    (hit : c.st.boundExprs.get? key = some (e,u,adj))
    (seen : boundVisit (endpoint c key u) (1000-2) e = .ok ()) :
    IntegerSite (endpoint c key u) e.sp := by
  have ok := (BodyLimits.Failure.valueSite (d := 1000) (n := 998) (e := e)
    (c := endpoint c key u) seen).1
  obtain ⟨_,_,_,_,_,_,stored,run⟩ := endpointWriter hc hit
  cases stored <;> exact (run.integerVisit (.same rfl rfl)).recorded hc ok

namespace IntegerSite

theorem noBits (h : IntegerSite cx sp) : bvAt cx sp = none := by
  obtain ⟨t,read,scalar⟩ := h
  unfold typed at read
  rw [bvAt,read]
  cases t <;> first | contradiction | rfl

private theorem natural (x : Var) (a : Tm Φ Γ .int) : ∃ b, toNat x a = .ok b := by
  obtain ⟨b,ok⟩ := BodyStmt.Guard.variableRead (Φ := Φ) (Γ := Γ.extend x .int)
    (x := x) (ξ := .int) (by simp [TyEnv.extend])
  unfold toNat
  split
  · split
    · exact ⟨_,rfl⟩
    · simp only [ok,Bind.bind,Except.bind]; exact ⟨_,rfl⟩
  · simp only [ok,Bind.bind,Except.bind]; exact ⟨_,rfl⟩

private theorem unchanged {src dst : Check.Ty} (integer : Check.isInt src = true)
    (other : (dst == .nat) = false) (a : STm Φ Γ) :
    natMeet cx src dst a = .ok a := by
  let x := cx.temp "natMap"
  obtain ⟨_,ok⟩ := BodyStmt.Guard.variableRead (Φ := Φ) (Γ := Γ.extend x a.ty)
    (x := x) (ξ := a.ty) (by simp [TyEnv.extend])
  dsimp only [x] at ok
  have noneNeeded : ∀ {Δ} (v : STm Φ Δ), natParts cx 64 Δ src dst v = .ok none := by
    intro Δ v
    rw [natParts.eq_def]
    dsimp only
    split
    · rfl
    split <;> first | contradiction | rfl
  simp only [natMeet,ok,noneNeeded,Bind.bind,Except.bind]
  rfl

/-- The guard on the recursive call prevents a second application at
the same occurrence. A nested expression may already carry that guard. -/
def Skip (cx : Cx) (sp : Span) : Prop :=
  cx.wantAtRec cx.unit sp = none ∨
    ∃ w, cx.wantAtRec cx.unit sp = some w ∧ cx.met = some (cx.unit,sp.lo,sp.hi)

private theorem marked {kind : ExprKind} {w : Check.Ty}
    (h : IntegerSite cx sp) (want : cx.wantAtRec cx.unit sp = some w)
    (fresh : (cx.met != some (cx.unit,sp.lo,sp.hi)) = true)
    {t : Tm Φ Γ .int}
    (raw : tr k Φ Γ {cx with met := some (cx.unit,sp.lo,sp.hi)} (.mk kind sp) =
      .ok ⟨.int,t⟩) :
    ∃ a, tr (k+1) Φ Γ cx (.mk kind sp) = .ok ⟨.int,a⟩ := by
  obtain ⟨src,read,scalar⟩ := h
  unfold typed at read
  rw [tr.eq_def]
  simp only [want]
  simp only [fresh,↓reduceIte,read,raw,Bind.bind,Except.bind]
  cases dst : w == .nat with
  | true =>
    obtain ⟨a,converted⟩ := natural (cx.temp "n") t
    simp only [↓reduceIte,
      show t.at? .int "an Int meeting a Nat" = .ok t from rfl,converted]
    exact ⟨_,rfl⟩
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,unchanged scalar dst]
    exact ⟨_,rfl⟩

/-- The unwrapped expression gets at least the budget left by the
scanner. This also covers a previously marked occurrence. -/
theorem ready {n : Nat} (h : IntegerSite cx e.sp)
    (room : BodyLimits.Failure.charge cx e.sp < n)
    (core : ∀ k met, n - BodyLimits.Failure.charge cx e.sp ≤ k+1 →
      Skip {cx with met} e.sp →
      ∃ a, tr (k+1) Φ Γ {cx with met} e = .ok ⟨.int,a⟩) :
    BodyExpr.Ready n Φ Γ cx e .int := by
  suffices ∃ a, tr n Φ Γ cx e = .ok ⟨.int,a⟩ by
    obtain ⟨a,ok⟩ := this
    exact ⟨⟨a,ok⟩,⟨a,BodyExpr.intAt ok⟩⟩
  cases e with
  | mk kind sp =>
    cases n with
    | zero => omega
    | succ k =>
      cases want : cx.wantAtRec cx.unit sp with
      | none => exact core k cx.met (Nat.sub_le ..) (.inl want)
      | some w =>
        cases fresh : cx.met != some (cx.unit,sp.lo,sp.hi) with
        | false =>
          have eq : cx.met = some (cx.unit,sp.lo,sp.hi) := by simpa [bne] using fresh
          exact core k cx.met (Nat.sub_le ..) (.inr ⟨w,want,eq⟩)
        | true =>
          have cost : BodyLimits.Failure.charge cx (_root_.Surface.Expr.mk kind sp).sp = 1 := by
            simp [BodyLimits.Failure.charge,_root_.Surface.Expr.sp,want]
          rw [cost] at room
          cases k with
          | zero => omega
          | succ j =>
            obtain ⟨a,raw⟩ := core j (some (cx.unit,sp.lo,sp.hi))
              (by rw [cost]; omega) (.inr ⟨w,want,rfl⟩)
            exact marked h want fresh raw

theorem literal {i : Int} {n : Nat} (h : IntegerSite cx sp)
    (room : BodyLimits.Failure.charge cx sp < n) :
    BodyExpr.Ready n Φ Γ cx (.mk (.int i) sp) .int := by
  apply ready h room
  intro k met _ skip
  have bits : bvAt {cx with met} sp = none := h.noBits
  change Skip {cx with met} sp at skip
  rcases skip with plain | ⟨w,want,done⟩
  · exact ⟨_,BodyExpr.intValue i plain bits⟩
  change met = some (cx.unit,sp.lo,sp.hi) at done
  subst met
  rw [tr,want]
  simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte,bits]
  exact ⟨_,rfl⟩

theorem minus {x : SExpr} (h : IntegerSite cx sp) (skip : Skip cx sp)
    (arg : (∀ i p, x ≠ .mk (.int i) p) → ∃ a, trAt k Φ Γ cx .int x = .ok a) :
    ∃ a, tr (k+1) Φ Γ cx (.mk (.unary .neg x) sp) = .ok ⟨.int,a⟩ := by
  rw [tr.eq_def]
  have bits := h.noBits
  rcases skip with plain | ⟨w,want,done⟩
  case' inl => simp only [plain,bits]
  case' inr => simp only [want,done,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,bits]
  all_goals
    split
    · exact ⟨_,rfl⟩
    · rename_i other
      obtain ⟨_,child⟩ := arg other
      rw [child]
      exact ⟨_,rfl⟩

end IntegerSite
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
