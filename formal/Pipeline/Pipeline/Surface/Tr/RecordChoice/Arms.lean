import Pipeline.Surface.Tr.RecordChoice.Records

/-! #248. Positional calls with two computed integer arguments. As in
Calls.Bindings the second actual is checked in the extended environment
with the original caller's resolution. The function body is a Calls.Form. -/
namespace Pipeline.Surface.Tr.RecordChoice
open _root_.Surface TypedTLA Fragment.Calls

abbrev Act (Δ : TyEnv) := Ta .empty Δ S
abbrev run (cx : Cx) (Δ : TyEnv) (k : Nat) :=
  trA k .empty Δ cx _ (Alg.act .empty S) (Out.top S)
def invokeAt (p : Path) (fnSpan outer : Span) (l r : SExpr) :=
  callAt p fnSpan outer [.mk none l,.mk none r]

inductive Call (p : Pair) (cx : Cx) (Δ : TyEnv) : Nat → SExpr → T Δ .int → Prop where
  | pair {k path fnSpan outer key f u x y tx ty sx sy l r a b e s t}
      (site : Resolved cx path outer key f u [.int,.int] .int)
      (params : f.params = [.mk x tx sx,.mk y ty sy])
      (body : f.body = .mk [] e s)
      (freshX : ¬ CallerVar cx ((enter cx key u).name x.text))
      (freshY : ¬ CallerVar cx ((enter cx key u).name y.text))
      (left : Num p cx Δ (k+1) l a)
      (right : Num p cx (Δ.extend ((enter cx key u).name x.text) .int) k r b)
      (tail : Form (((enter cx key u).bind x.text).bind y.text)
        ((Δ.extend ((enter cx key u).name x.text) .int).extend ((enter cx key u).name y.text) .int)
        k e ⟨.int,t⟩) :
      Call p cx Δ (k+7) (invokeAt path fnSpan outer l r)
        (Tm.letIn ((enter cx key u).name x.text) a
          (Tm.letIn ((enter cx key u).name y.text) b t))

variable {p : Pair} {cx : Cx} {Δ : TyEnv} {k : Nat} {e : SExpr}

theorem Call.sound {v} (layout : Layout p cx.st) (h : Call p cx Δ k e v) :
    tr k .empty Δ cx e = .ok ⟨_,v⟩ ∧ calledAction cx e = none := by
  cases h with
  | @pair k path fnSpan outer key f u x y tx ty sx sy l r a b e s t site params body _ _ left right tail =>
    constructor
    · apply invoke site
      rw [params,body]
      apply bindNext (a := .int) (slots := [.int]) (own := enter cx key u) (x := x)
        (rest := ⟨.int,Tm.letIn ((enter cx key u).name y.text) b t⟩) (actual := left.sound layout)
      apply bindNext (a := .int) (slots := []) (own := (enter cx key u).bind x.text)
        (x := y) (rest := ⟨.int,t⟩) (actual := right.sound layout)
      simp only [List.map_nil,bindParams,trBlock]
      exact translate tail
    · simp only [invokeAt,callAt,calledAction,site.found,site.decl,site.pureFn]
      rfl

theorem Call.resolution {v path fs outer l r}
    (h : Call p cx Δ k (invokeAt path fs outer l r) v) :
    ∃ key, cx.resAtRec cx.unit path.span = some (.fn key) := by
  cases h with
  | pair site _ _ _ _ _ _ _ => exact ⟨_,site.found⟩

def bindAt (x : Ident) (site pat stmt inner outer : Span) (rhs tail : SExpr) : SExpr :=
  .mk (.block (.mk [.let_ (.mk (.path ⟨[x],site⟩) pat) none rhs stmt] tail inner)) outer

inductive Arm (p : Pair) : Cx → (Δ : TyEnv) → Nat → SExpr → Act Δ → Prop where
  | record {cx Δ k gs s src base x y} (owner : Path) (h : Writes p cx Δ k gs s src base x y) :
      Arm p cx Δ (k+5) (.mk (.struct owner [] gs src) s) (Ta.ret (Tm.pair x y))
  | bind {cx : Cx} {Δ : TyEnv} {k path fs call l r v e} (x : Ident) {t : Act (Δ.extend (cx.name x.text) .int)} (site pat stmt inner outer : Span)
      (value : Call p cx Δ k (invokeAt path fs call l r) v)
      (tail : Arm p (cx.bind x.text) (Δ.extend (cx.name x.text) .int) k e t) :
      Arm p cx Δ (k+4) (bindAt x site pat stmt inner outer (invokeAt path fs call l r) e)
        (Ta.letAct (cx.name x.text) v t)

theorem Arm.sound {t} (h : Arm p cx Δ k e t) (layout : Layout p cx.st) :
    run cx Δ k e = .ok t := by
  induction h with
  | record owner h =>
    unfold run
    rw [trA.eq_def]
    simp only [h.sound layout owner]
    rfl
  | @bind cx Δ k path fs call l r v e x t site pat stmt inner outer value _ ih =>
    obtain ⟨term,pureCall⟩ := value.sound layout
    have rest := ih layout
    unfold run at rest ⊢
    unfold bindAt
    unfold invokeAt callAt at pureCall term ⊢
    rw [trA.eq_def]
    simp only [trBlockA,trLet,pureCall,trLetValue,term,Bind.bind,Except.bind,rest]
    rfl

inductive Arms (p : Pair) (cx : Cx) (Δ : TyEnv) (k : Nat) : List SExpr → List (Act Δ) → Prop where
  | nil : Arms p cx Δ k [] []
  | cons {e t es ts} (head : Arm p cx Δ k e t) (rest : Arms p cx Δ k es ts) :
      Arms p cx Δ k (e :: es) (t :: ts)

/-- Every arm has its own derivation. The result keeps the list in order,
including duplicates and every nonliteral alternative. -/
theorem choices {es ts} (layout : Layout p cx.st) (s : Span)
    (arms : Arms p cx Δ k es ts) :
    run cx Δ (k+2) (.mk (.any [] (.arms es)) s) = .ok (Ta.any ts) := by
  have all : es.mapM (run cx Δ k) = .ok ts := by
    induction arms with
    | nil => rfl
    | cons head _ ih => rw [List.mapM_cons,head.sound layout,ih]; rfl
  unfold run at *
  rw [trA.eq_def]
  simp only [trAny,all]
  rfl

end Pipeline.Surface.Tr.RecordChoice
