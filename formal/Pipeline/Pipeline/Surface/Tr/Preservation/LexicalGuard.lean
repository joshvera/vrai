import Pipeline.Surface.Tr.Preservation.RecursiveControl

/-! # Experimental #249, scope in integer guards

A pure operand returns to its caller before the comparison continues.
An action binding instead remains visible through the arm's return.
A later sibling always starts from the outer environment.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
open _root_.Surface TypedTLA ChoiceList
open Capture (at_int)

variable {s : Schema} {id d k : Nat} {cx : Cx} {Δ : TyEnv} {e : SExpr} {ρ : Locals} {η : ValEnv}

/-- Extend the numeric evidence locally. The initializer sees precisely the
old scope. Only the tail is checked under the new name. -/
inductive Operand (id : Nat) : Cx → (Δ : TyEnv) → Nat → Nat → SExpr →
    Tm .empty Δ .int → Prop where
  | base {cx Δ d k e t} (a : Number id cx "n" Δ d k e t) : Operand id cx Δ d k e t
  | bind {cx : Cx} {Δ d k v t tail} (x : Ident) {u} (p pat stmt body sp : Span)
      (name : one ⟨[x],p⟩ = some x.text) (src : x.text ≠ "self") (dst : cx.name x.text ≠ "self")
      (init : Operand id cx Δ d k v t)
      (rest : Operand id (cx.bind x.text) (Δ.extend (cx.name x.text) .int) d k tail u) :
      Operand id cx Δ (d+1) (k+3)
        (.mk (.block (.mk [.let_ (.mk (.path ⟨[x],p⟩) pat) none v stmt] tail body)) sp)
        (Tm.letIn (cx.name x.text) t u)
  | op {cx Δ d k l r a b} (sp : Span) (add : Bool)
      (left : Operand id cx Δ d k l a) (right : Operand id cx Δ d k r b)
      (lhs : bvAt cx l.sp = none) (rhs : bvAt cx r.sp = none) :
      Operand id cx Δ (d+1) (k+3) (.mk (.binary (if add then .add else .sub) l r) sp)
        (if add then Tm.add a b else Tm.sub a b)

theorem Operand.translate {t} (a : Operand id cx Δ d k e t) (layout : Layout s id cx "n")
    (extra : Nat) : tr (extra+k) .empty Δ cx e = .ok ⟨.int,t⟩ := by
  induction a generalizing extra with
  | base h => exact h.translate layout extra
  | @bind cx Δ d k v t e x u p pat stmt body sp _ _ _ _ _ init tail =>
    have ext : Layout s id (cx.bind x.text) "n" :=
      ⟨layout.fields,⟨layout.target.plain,layout.target.slot⟩,layout.self⟩
    rw [← Nat.add_assoc,tr,layout.target.plain.want,trBlock.eq_def]
    simp only [trLetValue,init layout extra,Bind.bind,Except.bind,trBlock.eq_def,tail ext extra]
    rfl
  | @op cx Δ d k l r a b sp add _ _ vl vr il ir =>
    rw [← Nat.add_assoc,tr,layout.target.plain.want]
    change trBinary (extra+k+2) .empty Δ cx _ l r = _
    have more := il layout (extra+1)
    rw [Nat.add_right_comm] at more
    cases add <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [trBinary] <;>
      simp only [vl,vr,more,at_int _ (il layout extra),at_int _ (ir layout extra)] <;> rfl

theorem Operand.evaluate {t} (a : Operand id cx Δ d k e t) (s : Schema)
    (env : RelatedEnv "n" cx ρ η) (want : Option SortTy) :
    IntegerResult (value s true d ρ want e) (evalM elabCfg .empty η t.e) := by
  induction a generalizing ρ η want with
  | base h => exact h.evaluate s env want
  | bind x p pat stmt body sp name src dst _ _ init tail =>
    rcases (init env none).casesOf with ⟨a,b⟩ | ⟨i,a,b⟩
    · simp [value,pureBlock,bindLocal,name,a,Tm.letIn,evalM,b]
      exact .error
    · simpa [value,pureBlock,bindLocal,name,a,Tm.letIn,evalM,b] using tail (env.extend src dst i) want
  | op sp add _ _ _ _ il ir =>
    cases add <;>
      simp only [value,Tm.add,Tm.sub,Bool.false_eq_true,↓reduceIte,evalM] <;>
      rcases (il env none).casesOf with ⟨h,u⟩ | ⟨_,h,u⟩ <;>
      rcases (ir env (some .int)).casesOf with ⟨j,v⟩ | ⟨_,j,v⟩ <;>
      simp +decide [h,u,j,v,Value.sort,applyBinary] <;> first | exact .error | exact checked_result _

/-- In particular a local introduced by the left operand cannot capture
a reference on the right. Both start in the original environment. -/
theorem comparison {l r a b} (sp : Span)
    (left : Operand id cx Δ d k l a) (right : Operand id cx Δ d k r b)
    (lhs : bvAt cx l.sp = none) (rhs : bvAt cx r.sp = none) (layout : Layout s id cx "n") :
    let test : SExpr := .mk (.binary .lt l r) sp
    trAt (k+4) .empty Δ cx .bool test = .ok (Tm.lt a b) ∧
      ∀ {ρ η}, RelatedEnv "n" cx ρ η →
        BooleanResult (value s true (d+1) ρ (some .bool) test)
          (evalM elabCfg .empty η (Tm.lt a b).e) := by
  intro test
  constructor
  · have ltr := left.translate layout 0
    have rtr := right.translate layout 0
    rw [Nat.zero_add] at ltr rtr
    rw [trAt.eq_def]
    change (do let v ← tr (k+3) .empty Δ cx test; v.at .bool "an expression") = _
    rw [tr,layout.target.plain.want]
    change (do let v ← trBinary (k+2) .empty Δ cx .lt l r; v.at .bool "an expression") = _
    rw [trBinary]
    simp only [lhs,rhs,at_int k ltr,at_int k rtr]
    rfl
  · intro ρ η env
    simp only [test,value,Tm.lt,evalM]
    rcases (left.evaluate s env none).casesOf with ⟨h,u⟩ | ⟨_,h,u⟩ <;>
      rcases (right.evaluate s env (some .int)).casesOf with ⟨j,v⟩ | ⟨_,j,v⟩ <;>
      simp +decide [h,u,j,v,Value.sort,applyBinary] <;> first | exact .error | exact .ok _

/-- The tail resolves to the new name even if the initializer reads a
different binding with identical spelling. No new lookup outside the tail. -/
theorem shadow {v t} (init : Operand id cx Δ (d+1) (k+2) v t)
    (x : Ident) (p pat stmt body sp path useSite : Span)
    (name : one ⟨[x],p⟩ = some x.text) (src : x.text ≠ "self") (dst : cx.name x.text ≠ "self")
    (y : Ident) (same : y.text = x.text)
    (hit : cx.resAtRec cx.unit path = some (.local_ x.text)) :
    ∃ u, Operand id cx Δ (d+2) (k+5)
      (.mk (.block (.mk [.let_ (.mk (.path ⟨[x],p⟩) pat) none v stmt]
        (.mk (.path ⟨[y],path⟩) useSite) body)) sp) u := by
  refine ⟨_,.bind x p pat stmt body sp name src dst init (.base (.read y ?_ ?_ ?_))⟩
  · rw [same]; exact hit
  · simp [same,Cx.bind,Cx.bindVar,Cx.name]
  · simp [same,Cx.bind,Cx.bindVar,Cx.name,TyEnv.extend]

/-- The continuation sees the incoming environment. A failing operand
aborts just this arm and a false comparison contributes no error. -/
theorem require_scope {l r a b ss tail} (sp stmt : Span)
    (left : Operand id cx Δ d k l a) (right : Operand id cx Δ d k r b)
    (lhs : bvAt cx l.sp = none) (rhs : bvAt cx r.sp = none) (layout : Layout s id cx "n")
    (rest : Body id "n" cx Δ (d+1) (k+4) ss tail) :
    Preserves s (d+1) (k+5) Δ cx "n" (.require (.mk (.binary .lt l r) sp) stmt :: ss) tail := by
  obtain ⟨trTest,agree⟩ := comparison sp left right lhs rhs layout
  obtain ⟨act,trRest,ok⟩ := rest.preserves layout
  refine ⟨Ta.req (Tm.lt a b) act,?_,fun {ρ η} env => ?_⟩
  · unfold blockTr at *
    rw [trBlockA.eq_def]
    simp only [trTest,trRest]
    rfl
  · have g := agree env
    unfold execute
    rw [statements,Ta.req,evalActionM]
    generalize value s true (d+1) ρ (some .bool) (.mk (.binary .lt l r) sp) = v at g ⊢
    generalize evalM elabCfg .empty η (Tm.lt a b).e = w at g ⊢
    cases g with
    | error => exact ⟨[],rfl,rfl,rfl⟩
    | ok b => cases b
              · exact ⟨[],rfl,rfl,rfl⟩
              · exact ok env

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
