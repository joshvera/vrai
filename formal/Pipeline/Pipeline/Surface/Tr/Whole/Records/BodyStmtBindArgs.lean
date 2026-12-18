import Pipeline.Surface.Tr.Whole.Records.BodyStmtInvoke

/-! F0019, #440. Bind the receiver and parameters of an inlined
action in order, preserving the suspended caller's live variables. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Invoke
open _root_.Surface TypedTLA
open _root_.Surface.Check (St ActionCall)
open BodyLimits (RequestRoots ScanCx)
open BodyLimits.Failure (visit destination callScope)

variable {st b first last : St} {rs : RequestRoots st} {Γ Δ : TyEnv} {c localCx : Cx}
  {a : ScanCx} {depth d j : Nat} {call : ActionCall} {recv : Option SExpr} {args : List Arg}
  {f : FnItem} {home : Nat} {e : SExpr} {Φ : FnTyEnv} {F : TyEnv → Type}
  {alg : Alg Φ F} {σ : Ty}

/-- The actual translated receiver selects the initial callee scope. -/
inductive Start (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (j : Nat) (base : Cx) :
    Option SExpr → TyEnv → Cx → Prop where
  | direct : Start Φ Γ c j base none Γ base
  | reused {x r y} (read : tr j Φ Γ c x = .ok r) (var : r.tm.e = .var y) :
      Start Φ Γ c j base (some x) Γ { base with self := some y }
  | saved {x r} (read : tr j Φ Γ c x = .ok r) (other : ∀ y, r.tm.e ≠ .var y) :
      Start Φ Γ c j base (some x) (Γ.extend (base.temp "receiver") r.ty)
        { base with self := some (base.temp "receiver") }

/-- Each step consumes the same argument on both sides. Only the
translator environment extends, and only translation spends fuel. -/
inductive Prefix (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (j d : Nat) (first : St)
    (call : ActionCall) (recv : Option SExpr) (args : List Arg) (f : FnItem) (home : Nat) :
    Nat → St → TyEnv → Cx → List _root_.Surface.Param → List Check.Ty → List Arg → Prop where
  | start {Δ l : _} (initial : Start Φ Γ c j (inlineScope c home call.key) recv Δ l) :
      Prefix Φ Γ c j d first call recv args f home 0 first Δ l f.params (params call recv) args
  | next {i u Δ l p ty pos ps t ts label x rest v z τ : _}
      (prev : Prefix Φ Γ c j d first call recv args f home i u Δ l
        (.mk p ty pos :: ps) (t :: ts) (.mk label x :: rest))
      (checked : (Check.exprAt (d-2) x (some t)).run u = .ok (v,z))
      (layout : Front.lay c.st Front.layDepth t = some τ) :
      Prefix Φ Γ c j d first call recv args f home (i+1) z (Δ.extend (l.name p.text) τ)
        (l.bind p.text) ps ts rest

private theorem extend {x τ} (ext : Preserves c Γ Δ) (fresh : x ∉ c.live) :
    Preserves c Γ (Δ.extend x τ) := by
  intro y mem
  have ne : y ≠ x := by rintro rfl; contradiction
  simp only [TyEnv.extend,ite_eq_right ne,ext y mem]

theorem Prefix.caller {i u ps ts rest}
    (fresh : ∀ a : Cx, a.temp "receiver" ∉ c.live)
    (path : Prefix Φ Γ c j d first call recv args f home i u Δ localCx ps ts rest) :
    Preserves c Γ Δ ∧ localCx.fn = c.freshScope call.key := by
  induction path with
  | start initial =>
    cases initial with
    | direct | reused => exact ⟨fun _ _ => rfl,rfl⟩
    | saved =>
      exact ⟨extend (fun _ _ => rfl) (fresh _),rfl⟩
  | next _ _ _ ih =>
    refine ⟨extend ih.1 ?_,ih.2⟩
    rw [Cx.name,ih.2]
    exact c.freshScope_avoids _ _

/-- Children at the explicit argument, receiver and block visits. The
callee gets the caller's continuation only after the last parameter. -/
structure Children (Φ : FnTyEnv) (alg : Alg Φ F) (Γ : TyEnv) (c : Cx) (depth j d : Nat)
    (b first last : St) (call : ActionCall) (recv : Option SExpr) (args : List Arg)
    (f : FnItem) (home : Nat) (a : ScanCx) (σ : Ty) : Prop where
  receiver : ∀ {x v u τ}, recv = some x → Frame b Γ c →
    (Check.exprAt (d-1) x none).run b = .ok (v,u) → call.params.head? = some v.ty →
    Front.lay c.st Front.layDepth v.ty = some τ → visit depth a j (.value x) = .ok () →
    ∃ r, tr j Φ Γ c x = .ok ⟨τ,r⟩
  argument : ∀ {i u Δ l p ps t ts label x rest v z τ},
    Prefix Φ Γ c j d first call recv args f home i u Δ l (p :: ps) (t :: ts) (.mk label x :: rest) →
    Frame u Δ c → (Check.exprAt (d-2) x (some t)).run u = .ok (v,z) →
    Front.lay c.st Front.layDepth t = some τ → destination depth a (j-1-i) t x = .ok () →
    ∃ term, trDest (j-1-i) Φ Δ c t τ x = .ok term
  body : ∀ {Δ l xs tail pos},
    Prefix Φ Γ c j d first call recv args f home args.length last Δ l [] [] [] →
    Preserves c Γ Δ → f.body = .mk xs tail pos →
    visit depth (callScope a call.key f home) (j-1-args.length) (.block true f.body) = .ok () →
    ∀ ret : Out Φ F, (∀ Ξ, Preserves c Γ Ξ → ∀ t : Tm Φ Ξ σ, ∃ act, ret.k Ξ ⟨σ,t⟩ = .ok act) →
    ∃ act, trBlockA (j-1-args.length) Φ Δ l F alg ret xs tail = .ok act

private theorem layoutCons {t ts pts}
    (mapped : (t :: ts).mapM c.lay = .ok pts) :
    ∃ τ more, pts = τ :: more ∧ Front.lay c.st Front.layDepth t = some τ ∧
      ts.mapM c.lay = .ok more := by
  rw [List.mapM_cons] at mapped
  cases hit : Front.lay c.st Front.layDepth t with
  | none => simp [Cx.lay,hit,Bind.bind,Except.bind,throw] at mapped
  | some τ =>
    have ok : c.lay t = .ok τ := by rw [Cx.lay,hit]; rfl
    rw [ok] at mapped
    cases tail : ts.mapM c.lay with
    | error err => rw [tail] at mapped; contradiction
    | ok more =>
      rw [tail] at mapped
      cases mapped
      exact ⟨τ,more,rfl,rfl,rfl⟩

theorem bind {i u ps ts rest pts xs tail pos}
    (input : Inputs Γ c depth j d b e call recv args f home a first last)
    (ih : Children Φ alg Γ c depth j d b first last call recv args f home a σ)
    (body : f.body = .mk xs tail pos) (ret : Out Φ F)
    (resume : ∀ Ξ, Preserves c Γ Ξ → ∀ t : Tm Φ Ξ σ, ∃ act, ret.k Ξ ⟨σ,t⟩ = .ok act)
    (path : Prefix Φ Γ c j d first call recv args f home i u Δ localCx ps ts rest)
    (frame : Frame u Γ c) (checks : Sequence (d-2) u (rest.zip ts) last)
    (reads : ∀ pair ∈ (rest.zip ts).zipIdx i, pair ∈ (args.zip (params call recv)).zipIdx)
    (arity : rest.length = ps.length) (len : rest.length = ts.length)
    (index : i + rest.length = args.length) (mapped : ts.mapM c.lay = .ok pts) :
    ParamTerms c alg ret xs tail (j-i) Δ localCx ((ps.zip ts).zip (pts.zip rest)) := by
  induction rest generalizing i u ps ts pts Δ localCx with
  | nil =>
    simp only [List.length_nil,eq_comm (a := 0),List.length_eq_zero_iff] at arity len
    subst ps ts
    cases checks
    simp only [List.length_nil,Nat.add_zero] at index
    subst i
    simp only [List.zip_nil_left,ParamTerms]
    rw [Nat.sub_right_comm]
    exact ih.body path (path.caller input.fresh).1 body input.scans.body ret resume
  | cons arg rest more =>
    obtain ⟨label,x⟩ := arg
    cases ps with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨name,ty,sp⟩ := p
      cases ts with
      | nil => contradiction
      | cons t ts =>
        obtain ⟨τ,pts,rfl,layout,map⟩ := layoutCons mapped
        simp only [List.zip_cons_cons,List.zipIdx_cons] at checks reads
        simp only [List.length_cons,Nat.succ.injEq] at arity len index
        cases checks with
        | cons run next =>
          have scan := input.scans.actuals label x t i (reads _ (.head _))
          have target := frame.preserve (path.caller input.fresh).1
          obtain ⟨term,ok⟩ := ih.argument path target run layout scan
          have prior := path.next run layout
          have after := frame.restore (BodyExpr.exprPreserves run)
          have later := more prior after next (fun pair mem => reads pair (.tail _ mem))
            arity len (by omega) map
          simp only [List.zip_cons_cons,ParamTerms]
          rw [Nat.sub_right_comm j i 1]
          rw [show j-1-i = j-(i+1) by omega] at ok ⊢
          exact ⟨⟨term,ok⟩,later⟩

private theorem fromStart {pts xs tail pos}
    (input : Inputs Γ c depth j d b e call recv args f home a first last)
    (ih : Children Φ alg Γ c depth j d b first last call recv args f home a σ)
    (body : f.body = .mk xs tail pos)
    (start : Start Φ Γ c j (inlineScope c home call.key) recv Δ localCx)
    (mapped : (params call recv).mapM c.lay = .ok pts) :
    ∀ ret : Out Φ F, (∀ Ξ, Preserves c Γ Ξ → ∀ t : Tm Φ Ξ σ, ∃ act, ret.k Ξ ⟨σ,t⟩ = .ok act) →
      ParamTerms c alg ret xs tail j Δ localCx ((f.params.zip (params call recv)).zip (pts.zip args)) :=
  fun ret resume => bind input ih body ret resume (.start start) input.before input.sequence
    (fun _ mem => mem) input.arity input.length (by simp) mapped

theorem inline {pts}
    (input : Inputs Γ c depth j d b e call recv args f home a first last)
    (ih : Children Φ alg Γ c depth j d b first last call recv args f home a σ)
    (mapped : call.params.mapM c.lay = .ok pts) :
    InlineTerms Γ c j alg σ call recv args f home pts := by
  unfold InlineTerms
  cases body : f.body with
  | mk xs tail sp =>
    cases recv with
    | none => exact fromStart input ih body .direct mapped
    | some x =>
      obtain ⟨v,u,τ,run,head,layout⟩ := input.receiver x rfl
      obtain ⟨r,read⟩ := ih.receiver rfl input.frame run head layout (input.scans.receiver _ rfl)
      have map : (params call (some x)).mapM c.lay = .ok pts.tail := by
        unfold params
        cases h : call.params with
        | nil => rw [h] at head; contradiction
        | cons t ts =>
          rw [h] at mapped
          obtain ⟨_,_,rfl,_,more⟩ := layoutCons mapped
          exact more
      refine ⟨_,read,?_⟩
      have drop : call.params.drop 1 = params call (some x) := by
        unfold params
        cases call.params <;> rfl
      split <;> rw [drop]
      · rename_i y var
        exact fromStart input ih body (.reused read var) map
      · rename_i other
        exact fromStart input ih body (.saved read other) map

/-- Each child receives the actual inputs of the positive probe and
the scanner context selected for that same call. -/
def Cases (rs : RequestRoots st) (alg : Alg Φ F) : Prop :=
  ∀ {Γ c j d b e call recv args f home a first last σ},
    Source rs Γ c j d b e call recv args →
    Inputs Γ c 999 j d b e call recv args f home a first last →
    Front.lay st Front.layDepth call.state = some σ →
    Children Φ alg Γ c 999 j d b first last call recv args f home a σ

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Invoke
