import Pipeline.Surface.Tr.Whole.Records.BodyStmtGuardTerms

/-! F0019, #440. One sequence fold for literal and enumerated domains.
Only the latter re-quote the domain under a larger environment. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open TypedTLA

variable {Φ : FnTyEnv} {Γ Δ : TyEnv}

private theorem somePair {α β γ} (x : Option α) (y : Option β) (f : α → β → γ) :
    (do return f (← x) (← y)).isSome = true ↔ x.isSome = true ∧ y.isSome = true := by
  cases x <;> cases y <;> simp

private theorem someOne {α β} (x : Option α) (f : α → β) :
    (do return f (← x)).isSome = true ↔ x.isSome = true := by
  cases x <;> simp

private def QuoteStable (t : Ty) : Prop :=
  ∀ v, (quoteAt (Φ := Φ) (Γ := Γ) t v).isSome = true →
    (quoteAt (Φ := Φ) (Γ := Δ) t v).isSome = true

private theorem allQuoteStable {t} (one : QuoteStable (Φ := Φ) (Γ := Γ) (Δ := Δ) t)
    (vs : List Val) :
    (quoteAllAt (Φ := Φ) (Γ := Γ) t vs).isSome = true →
    (quoteAllAt (Φ := Φ) (Γ := Δ) t vs).isSome = true := by
  induction vs with
  | nil => exact fun _ => rfl
  | cons v vs ih =>
    rw [quoteAllAt,quoteAllAt,somePair,somePair]
    intro h
    exact ⟨one v h.1,ih h.2⟩

private theorem someThree {α β γ δ} (x : Option α) (y : Option β) (z : Option γ)
    (f : α → β → γ → δ) :
    (do return f (← x) (← y) (← z)).isSome = true ↔
      x.isSome = true ∧ y.isSome = true ∧ z.isSome = true := by
  cases x <;> cases y <;> cases z <;> simp

private theorem pairsQuoteStable {k v}
    (key : QuoteStable (Φ := Φ) (Γ := Γ) (Δ := Δ) k)
    (val : QuoteStable (Φ := Φ) (Γ := Γ) (Δ := Δ) v)
    (es : List (Val × Val)) :
    (quotePairsAt (Φ := Φ) (Γ := Γ) k v es).isSome = true →
    (quotePairsAt (Φ := Φ) (Γ := Δ) k v es).isSome = true := by
  induction es with
  | nil => exact fun _ => rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    rw [quotePairsAt,quotePairsAt,someThree,someThree]
    intro h
    exact ⟨ih h.1,key x h.2.1,val y h.2.2⟩

private theorem quoteStable (t : Ty) : QuoteStable (Φ := Φ) (Γ := Γ) (Δ := Δ) t := by
  induction t <;> intro v <;> cases v <;> try exact id
  all_goals rw [quoteAt,quoteAt]
  case pair.pair a b ia ib x y =>
    rw [somePair,somePair]
    intro h
    exact ⟨ia x h.1,ib y h.2⟩
  case sum.inl a b ia ib x =>
    rw [someOne,someOne]
    exact ia x
  case sum.inr a b ia ib y =>
    rw [someOne,someOne]
    exact ib y
  case set.set t ih vs | seq.seq t ih vs =>
    rw [someOne,someOne]
    exact allQuoteStable ih vs
  case map.map k v ik iv es => exact pairsQuoteStable ik iv es

private theorem quoteLength {t vs} {es : List (Tm Φ Γ t)}
    (hit : quoteAllAt t vs = some es) : es.length = vs.length := by
  induction vs generalizing es with
  | nil => cases hit; rfl
  | cons v vs ih =>
    rw [quoteAllAt] at hit
    cases a : quoteAt (Φ := Φ) (Γ := Γ) t v <;>
      cases b : quoteAllAt (Φ := Φ) (Γ := Γ) t vs <;> rw [a,b] at hit <;> cases hit
    exact congrArg Nat.succ (ih b)

/-- The translator enumerates a closed domain once for its length
and again under the accumulator for each index. -/
theorem closedLength {msg t e} {es : List (Tm Φ Γ t)}
    (read : closedElems msg t e = .ok es) (Δ : TyEnv) :
    ∃ ys : List (Tm Φ Δ t), closedElems msg t e = .ok ys ∧ ys.length = es.length := by
  unfold closedElems at *
  split at read <;> try contradiction
  rename_i vs _
  split at read <;> try contradiction
  rename_i xs hit
  cases read
  have found := allQuoteStable (quoteStable (Φ := Φ) (Γ := Γ) (Δ := Δ) t) vs
    (by rw [hit]; rfl)
  cases eq : quoteAllAt (Φ := Φ) (Γ := Δ) t vs with
  | none => rw [eq] at found; contradiction
  | some ys =>
    exact ⟨ys,rfl,(quoteLength eq).trans (quoteLength hit).symm⟩

/-- The fold reads each element after binding the accumulator. It
calls the continuation only for nonempty input. -/
theorem foldTerm {α : Type} {a xv : Var} {xs : List α} {t te : Ty}
    {acc : Open Φ (.seq te)} {read : α → Open Φ t}
    {next : (Γ : TyEnv) → E (Tm Φ ((Γ.extend a (.seq te)).extend xv t) (.seq te))}
    (start : ∃ r, acc Γ = .ok r)
    (each : ∀ x ∈ xs, ∃ u, read x (Γ.extend a (.seq te)) = .ok u)
    (more : xs ≠ [] → ∃ r, next Γ = .ok r) :
    ∃ r, seqFold a xv xs acc read next Γ = .ok r := by
  induction xs generalizing acc with
  | nil => exact start
  | cons x xs ih =>
    obtain ⟨_,prior⟩ := start
    obtain ⟨_,hit⟩ := each x (by simp)
    obtain ⟨r,ok⟩ := more (by simp)
    rw [seqFold,List.foldl_cons]
    apply ih
    · simp only [ok,prior,hit,Bind.bind,Except.bind,pure,Except.pure]
      exact ⟨_,rfl⟩
    · exact fun y mem => each y (List.mem_cons_of_mem _ mem)
    · exact fun _ => ⟨r,ok⟩

/-- Inputs still needed from the checker and scan at each visited binder.
A zero-length enumeration makes the remaining suffix unreachable. -/
inductive SeqInputs (Φ : FnTyEnv) (te : Ty) (value : SExpr) (filter : Option SExpr) :
    Nat → TyEnv → Cx → List SBinder → Prop where
  | leaf {k} {Γ : TyEnv} {c : Cx}
      (body : ∃ v, trAt k Φ (Γ.extend (c.temp "q") (.seq te)) c.deeper te value = .ok v)
      (guard : ∀ f, filter = some f →
        ∃ b, trAt k Φ (Γ.extend (c.temp "q") (.seq te)) c.deeper .bool f = .ok b) :
      SeqInputs Φ te value filter (k+1) Γ c []
  | literal {k} {Γ : TyEnv} {c : Cx} {x : _root_.Surface.Ident} {ps p es s sp bs u t}
      (record : c.patTyRec c.unit p = some u) (layout : c.lay u = .ok t)
      (terms : ∀ e ∈ es, ∃ v, trAt k Φ (Γ.extend (c.temp "q") (.seq te)) c.deeper t e = .ok v)
      (tail : es ≠ [] → SeqInputs Φ te value filter k
        ((Γ.extend (c.temp "q") (.seq te)).extend (c.name x.text) t) (c.deeper.bind x.text) bs) :
      SeqInputs Φ te value filter (k+1) Γ c
        (.mk (.mk (.path ⟨[x],ps⟩) p) (.in_ (.mk (.seq es) s)) sp :: bs)
  | closed {k} {Γ : TyEnv} {c : Cx} {x : _root_.Surface.Ident} {ps p dom sp bs u t d y flag r es}
      (other : ∀ xs s, dom ≠ _root_.Surface.Domain.in_ (.mk (.seq xs) s))
      (record : c.patTyRec c.unit p = some u) (layout : c.lay u = .ok t)
      (domain : binderDom k Φ Γ c p dom = .ok (d,y,flag))
      (typed : d.at (.set t) "a sequence comprehension's domain" = .ok r)
      (listed : closedElems (Φ := Φ) (Γ := Γ) "a sequence comprehension" t r.e = .ok es)
      (tail : es ≠ [] → SeqInputs Φ te value filter k
        ((Γ.extend (c.temp "q") (.seq te)).extend (c.name x.text) t) (c.deeper.bind x.text) bs) :
      SeqInputs Φ te value filter (k+1) Γ c (.mk (.mk (.path ⟨[x],ps⟩) p) dom sp :: bs)

theorem SeqInputs.term {te x f n bs c} (inputs : SeqInputs Φ te x f n Γ c bs)
    {acc : Open Φ (.seq te)} (start : ∃ r, acc Γ = .ok r) :
    ∃ r, trSeqOf n Φ Γ c te x bs f acc = .ok r := by
  induction inputs generalizing acc with
  | @leaf k Γ c body guard =>
    obtain ⟨_,ok⟩ := BodyStmt.Guard.variableRead (Φ := Φ)
      (Γ := Γ.extend (c.temp "q") (.seq te)) (x := c.temp "q") (ξ := .seq te)
      (by simp [TyEnv.extend])
    obtain ⟨_,init⟩ := start
    obtain ⟨_,hit⟩ := body
    cases f with
    | none =>
      simp only [trSeqOf.eq_def,ok,hit,init,Bind.bind,Except.bind,pure,Except.pure]
      exact ⟨_,rfl⟩
    | some f =>
      obtain ⟨_,cond⟩ := guard f rfl
      simp only [trSeqOf.eq_def,ok,hit,init,cond,Bind.bind,Except.bind,pure,Except.pure]
      exact ⟨_,rfl⟩
  | @literal k Γ c id ps p es s sp bs u t record layout terms tail ih =>
    obtain ⟨_,ok⟩ := BodyStmt.Guard.variableRead (Φ := Φ)
      (Γ := Γ.extend (c.temp "q") (.seq te)) (x := c.temp "q") (ξ := .seq te)
      (by simp [TyEnv.extend])
    rw [trSeqOf.eq_def]
    simp only [ok,record,layout,Bind.bind,Except.bind]
    apply foldTerm start terms
    intro ne
    apply ih ne
    apply BodyStmt.Guard.variableRead
    simp [TyEnv.extend,c.temp_ne_name c]
  | @closed k Γ c id ps p dom sp bs u t d y flag r es other record layout domain typed listed tail ih =>
    obtain ⟨_,ok⟩ := BodyStmt.Guard.variableRead (Φ := Φ)
      (Γ := Γ.extend (c.temp "q") (.seq te)) (x := c.temp "q") (ξ := .seq te)
      (by simp [TyEnv.extend])
    rw [trSeqOf.eq_def]
    simp only [ok,record,layout,Bind.bind,Except.bind]
    simp only [domain,typed,listed]
    apply foldTerm start
    · intro i mem
      obtain ⟨ys,hit,len⟩ := closedLength listed (Γ.extend (c.temp "q") (.seq te))
      have h : i < ys.length := by rw [len]; exact List.mem_range.mp mem
      simp only [hit,List.getElem?_eq_getElem h,pure,Except.pure]
      exact ⟨_,rfl⟩
    · intro ne
      apply ih (by rintro rfl; exact ne rfl)
      apply BodyStmt.Guard.variableRead
      simp [TyEnv.extend,c.temp_ne_name c]

theorem SeqInputs.translate {te x f n bs c s} (inputs : SeqInputs Φ te x f n Γ c bs)
    (plain : c.wantAtRec c.unit s = none) (read : c.tyAt s = .ok (.seq te)) :
    ∃ t, tr (n+1) Φ Γ c (.mk (.seqOf x bs f) s) = .ok ⟨.seq te,t⟩ := by
  obtain ⟨r,ok⟩ := inputs.term (acc := fun _ => pure (Tm.seqEmpty te)) ⟨_,rfl⟩
  rw [tr,plain]
  simp only [read,ok,Bind.bind,Except.bind]
  exact ⟨_,rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
