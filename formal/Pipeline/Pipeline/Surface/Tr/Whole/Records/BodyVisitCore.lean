import Pipeline.Surface.Tr.Whole.Records.BodyActionChild

/-! F0019, #440. Invert a value visit or a statement prefix at any
recursion depth, both at a selected root and in nested calls. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (Problem ScanCx site stmtCost)
open BodyLimits.Failure (visit suffix charge)

variable {g : Graph} {m : String} {p : Problem} {c : ScanCx} {n d : Nat}
  {e : Expr} {tag : BodyLimits.Tag} {step : Bool}

inductive ValueLimit (a : Cx) (fuel : Nat) (x : Expr) : BodyLimits.Tag → Prop where
  | recorded (why : SiteLimit a x.sp 64 t) : ValueLimit a fuel x t
  | spent (le : fuel ≤ charge a x.sp) : ValueLimit a fuel x .bodyFuel
  | invalid (leaf : BodyLimits.Failure.Leaf x.k none)
      (bad : BodyLimits.validLiteral a x.sp x.k = false) : ValueLimit a fuel x .bitDigits
  | terminal (leaf : BodyLimits.Failure.Leaf x.k (some t)) : ValueLimit a fuel x t

theorem ValueLimit.rejects (why : ValueLimit c n e tag) :
    visit (d+1) c n (.value e) ≠ .ok () := by
  intro ok
  obtain ⟨clean,room⟩ := BodyLimits.Failure.valueSite ok
  cases why with
  | recorded bad => exact bad.rejects clean
  | spent le => exact Nat.not_le_of_lt room le
  | invalid leaf bad =>
    have run := BodyLimits.Failure.leafRun (d := d) leaf clean room
    change visit (d+1) c n (.value e) = BodyLimits.literalCheck c e.sp e.k at run
    rw [ok,BodyLimits.literalCheck,bad] at run
    contradiction
  | terminal leaf =>
    obtain ⟨_,bad⟩ := BodyLimits.Failure.leafRun (d := d) leaf clean room
    exact nomatch (ok.symm.trans bad)

structure ValueRest (a : Cx) (fuel : Nat) (x : Expr) : Prop where
  clean : site a x.sp = .ok ()
  room : charge a x.sp < fuel
  more : ∀ t, ¬ BodyLimits.Failure.Leaf x.k t

theorem valueFailure (hc : Check.checkModel g m true = .ok c.st)
    (bad : visit (d+1) c n (.value e) = .error p) :
    (Located c e.sp p ∧ ∃ t, p.kind = .limit t ∧ ValueLimit c n e t) ∨ ValueRest c n e := by
  rcases BodyLimits.Failure.valueStart bad with fail | ⟨clean,short | room⟩
  · obtain ⟨loc,t,eq,why⟩ := siteFailure hc fail
    exact .inl ⟨loc,t,eq,.recorded why⟩
  · obtain ⟨le,_,rfl⟩ := short
    exact .inl ⟨⟨rfl,rfl,rfl⟩,_,rfl,.spent le⟩
  by_cases simple : ∃ t, BodyLimits.Failure.Leaf e.k t
  · obtain ⟨t,leaf⟩ := simple
    have run := BodyLimits.Failure.leafRun (d := d) leaf clean room
    cases t with
    | none =>
      change visit (d+1) c n (.value e) = BodyLimits.literalCheck c e.sp e.k at run
      rw [run,BodyLimits.literalCheck] at bad
      cases h : BodyLimits.validLiteral c e.sp e.k <;> rw [h] at bad
      · cases bad
        exact .inl ⟨⟨rfl,rfl,rfl⟩,_,rfl,.invalid leaf h⟩
      contradiction
    | some t =>
      obtain ⟨_,run⟩ := run
      cases Except.error.inj (bad.symm.trans run)
      exact .inl ⟨⟨rfl,rfl,rfl⟩,t,rfl,.terminal leaf⟩
  exact .inr ⟨clean,room,fun t ht => simple ⟨t,ht⟩⟩

inductive ImmediateLimit (a : Cx) (x : Expr) : BodyLimits.Tag → Prop where
  | recorded (why : SiteLimit a x.sp 64 t) : ImmediateLimit a x t
  | invalid (bad : BodyLimits.validLiteral a x.sp x.k = false) : ImmediateLimit a x .bitDigits

theorem ImmediateLimit.rejects (why : ImmediateLimit c e tag) :
    BodyLimits.immediateCheck c e ≠ .ok () := by
  intro ok
  obtain ⟨_,clean,lit⟩ := BodyLimits.splitRun ok
  cases why with
  | recorded why => exact why.rejects clean
  | invalid h => rw [BodyLimits.literalCheck,h] at lit; contradiction

theorem immediateFailure (hc : Check.checkModel g m true = .ok c.st)
    (bad : BodyLimits.immediateCheck c e = .error p) :
    Located c e.sp p ∧ ∃ t, p.kind = .limit t ∧ ImmediateLimit c e t := by
  unfold BodyLimits.immediateCheck at bad
  cases h : site c e.sp <;> rw [h] at bad
  · cases bad
    obtain ⟨loc,_,eq,why⟩ := siteFailure hc h
    exact ⟨loc,_,eq,.recorded why⟩
  change BodyLimits.literalCheck c e.sp e.k = .error p at bad
  rw [BodyLimits.literalCheck] at bad
  cases test : BodyLimits.validLiteral c e.sp e.k <;> rw [test] at bad
  · cases bad
    exact ⟨⟨rfl,rfl,rfl⟩,_,rfl,.invalid test⟩
  contradiction

def IsCall (x : Expr) : Prop := ∃ pos recv args, BodyLimits.Failure.CallForm x pos recv args

/-- A cleared prefix can be removed before *any* continuation. -/
def Cleared (d : Nat) (c : ScanCx) (n : Nat) (step : Bool) (xs : List Stmt) : Prop :=
  ∀ ys tail, suffix d c n step (xs ++ ys) tail =
    suffix d c (n - (xs.map (stmtCost step)).sum) step ys tail

def Stops (d : Nat) (c : ScanCx) (n : Nat) (step : Bool) (x : Stmt) (p : Problem) : Prop :=
  ∀ ys tail, suffix d c n step (x :: ys) tail = .error p

variable {xs : List Stmt} {x : Stmt}

private theorem Cleared.cons
    (pass : ∀ ys tail, suffix d c n step (x :: ys) tail =
      suffix d c (n - stmtCost step x) step ys tail)
    (rest : Cleared d c (n - stmtCost step x) step xs) :
    Cleared d c n step (x :: xs) := by
  intro ys tail
  simp only [List.cons_append,List.map_cons,List.sum_cons,← Nat.sub_sub,pass]
  exact rest ys tail

theorem splitSuffix (bad : suffix d c n step xs e = .error p) :
    (∃ before x after, xs = before ++ x :: after ∧ Cleared d c n step before ∧
      Stops d c (n - (before.map (stmtCost step)).sum) step x p) ∨
    (Cleared d c n step xs ∧ visit d c (n - (xs.map (stmtCost step)).sum - 1)
      (if step then .action e else .value e) = .error p) := by
  induction xs generalizing n with
  | nil =>
    rw [BodyLimits.Failure.empty] at bad
    exact .inr ⟨fun _ _ => rfl,bad⟩
  | cons x xs ih =>
    rcases BodyLimits.Failure.head (d := d) (c := c) (n := n) (step := step) x with
        pass | ⟨q,stop⟩
    · rw [pass] at bad
      rcases ih bad with ⟨ys,y,zs,rfl,prior,fail⟩ | ⟨prior,fail⟩
      · refine .inl ⟨x :: ys,y,zs,rfl,.cons pass prior,?_⟩
        simpa only [List.map_cons,List.sum_cons,← Nat.sub_sub] using fail
      · refine .inr ⟨.cons pass prior,?_⟩
        simpa only [List.map_cons,List.sum_cons,← Nat.sub_sub] using fail
    cases Except.error.inj (bad.symm.trans (stop xs e))
    exact .inl ⟨[],x,xs,rfl,fun _ _ => rfl,stop⟩

theorem suffixAfter {ys : List Stmt} (ok : suffix d c n step (xs ++ ys) e = .ok ()) :
    suffix d c (n - (xs.map (stmtCost step)).sum) step ys e = .ok () := by
  induction xs generalizing n with
  | nil => exact ok
  | cons x xs ih =>
    rw [List.cons_append] at ok
    rcases BodyLimits.Failure.head (d := d) (c := c) (n := n) (step := step) x with
        pass | ⟨_,stop⟩
    · rw [pass] at ok
      simpa only [List.map_cons,List.sum_cons,← Nat.sub_sub] using ih ok
    exact nomatch (ok.symm.trans (stop (xs ++ ys) e))

theorem suffixTail (ok : suffix d c n step xs e = .ok ()) :
    visit d c (n - (xs.map (stmtCost step)).sum - 1)
      (if step then .action e else .value e) = .ok () := by
  rw [← List.append_nil xs] at ok
  have pass := suffixAfter ok
  rwa [BodyLimits.Failure.empty] at pass

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
