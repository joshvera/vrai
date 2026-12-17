import Pipeline.Surface.Tr.Whole.Records.TemporalSyntax

/-! F0019 / #248. Output relations for the open body grammar. Only
individual bodies and domains need translation lemmas from that grammar.
The temporal connectives, binder steps and fair expansions are fixed. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Temporal
open _root_.Surface TypedTLA
open Whole2 (Ref)

abbrev Closed : TyEnv := fun _ => none
abbrev Goal (S : Ty) := String × TT S Closed
abbrev Fair (S : Ty) (Γ : TyEnv) := TFair .empty Γ S

def context (st : Check.St) (r : Ref) : Cx :=
  { st, unit := r.unit, key := r.key, fn := r.decl.name.text, stack := [r.decl.name.text] }

def fairCx (p : Input) : Cx :=
  { st := p.st, unit := p.unit, fn := "fair", self := some "self" }

def op (name : String) (id path use : Span) : SExpr :=
  .mk (.path ⟨[⟨name,id⟩],path⟩) use

/-- The body proof must work under the actual fresh name, including in
an empty domain. No pattern lets may disappear. -/
structure Bound (Γ : TyEnv) (cx : Cx) (pat : _root_.Surface.Pattern) (dom : _root_.Surface.Domain)
    {t : Ty} (d : Tm .empty Γ (.set t)) (v : Var) (inside : Cx) : Prop where
  fresh : Γ v = none
  domain : ∃ c flag, binderDom 1000 .empty Γ cx pat.sp dom = .ok (⟨.set t,d⟩,c,flag) ∧
    bindPat (Φ := .empty) 1000 (cx.quantScope pat) pat c t = .ok (v,[],inside)

theorem Bound.rejectsCapture {Γ : TyEnv} {cx pat dom t v inside} {d : Tm .empty Γ (.set t)}
    (taken : Γ v ≠ none) : ¬ Bound Γ cx pat dom d v inside := fun h => taken h.fresh

inductive FormulaTree (g : _root_.Surface.Graph) (p : Input) :
    Nat → (Γ : TyEnv) → Cx → SExpr → TT p.S Γ → Prop where
  | state {n Γ cx r a} (site : Site g p.st r .state false)
      (body : statePredFn p.st p.S Γ r.resolved = .ok a) :
      FormulaTree g p (n+1) Γ cx (expr r) ⟨.state a.e,.state a.ok⟩
  | step {n Γ cx r a} (site : Site g p.st r .step false)
      (body : stepPredFn p.st p.S Γ r.resolved = .ok a) :
      FormulaTree g p (n+1) Γ cx (expr r) ⟨.step a.e,.step a.ok⟩
  | one {n Γ cx x ty xp b sp a}
      (body : trAt 1000 .empty (Γ.extend "self" p.S)
        (({cx with self := none} : Cx).bindVar x.text "self") .bool b = .ok a) :
      FormulaTree g p (n+1) Γ cx (.mk (.closure [.mk x ty xp] b) sp) ⟨.state a.e,.state a.ok⟩
  | two {n Γ cx x ty xp y ty' yp b sp a}
      (body : trAt 1000 .empty ((Γ.extend "self" p.S).extend "next" p.S)
        ((({cx with self := none} : Cx).bindVar x.text "self").bindVar y.text "next") .bool b = .ok a) :
      FormulaTree g p (n+1) Γ cx (.mk (.closure [.mk x ty xp,.mk y ty' yp] b) sp)
        ⟨.step a.e,.step a.ok⟩
  | neg {n Γ cx a x sp} (child : FormulaTree g p n Γ cx a x) :
      FormulaTree g p (n+1) Γ cx (.mk (.unary .not a) sp) ⟨.not x.φ,.not x.ok⟩
  | block {n Γ cx a x sp bp} (child : FormulaTree g p n Γ cx a x) :
      FormulaTree g p (n+1) Γ cx (.mk (.block (.mk [] a bp)) sp) x
  | conj {n Γ cx a b x y sp} (l : FormulaTree g p n Γ cx a x) (r : FormulaTree g p n Γ cx b y) :
      FormulaTree g p (n+1) Γ cx (.mk (.binary .and a b) sp) ⟨.and x.φ y.φ,.and x.ok y.ok⟩
  | disj {n Γ cx a b x y sp} (l : FormulaTree g p n Γ cx a x) (r : FormulaTree g p n Γ cx b y) :
      FormulaTree g p (n+1) Γ cx (.mk (.binary .or a b) sp) ⟨.or x.φ y.φ,.or x.ok y.ok⟩
  | imp {n Γ cx a b x y sp} (l : FormulaTree g p n Γ cx a x) (r : FormulaTree g p n Γ cx b y) :
      FormulaTree g p (n+1) Γ cx (.mk (.binary .implies a b) sp) ⟨.imp x.φ y.φ,.imp x.ok y.ok⟩
  | always {n Γ cx a x sp i j k} (child : FormulaTree g p n Γ cx a x) :
      FormulaTree g p (n+1) Γ cx (.mk (.call (op "always" i j k) [.mk none a]) sp)
        ⟨.always x.φ,.always x.ok⟩
  | eventually {n Γ cx a x sp i j k} (child : FormulaTree g p n Γ cx a x) :
      FormulaTree g p (n+1) Γ cx (.mk (.call (op "eventually" i j k) [.mk none a]) sp)
        ⟨.eventually x.φ,.eventually x.ok⟩
  | leads {n Γ cx a b x y sp i j k} (l : FormulaTree g p n Γ cx a x) (r : FormulaTree g p n Γ cx b y) :
      FormulaTree g p (n+1) Γ cx (.mk (.call (op "leads_to" i j k) [.mk none a,.mk none b]) sp)
        ⟨.leadsTo x.φ y.φ,.leadsTo x.ok y.ok⟩
  | tail {n Γ cx a x sp bp q} (kind : q = _root_.Surface.Quant.all ∨ q = .exists_)
      (child : FormulaTree g p n Γ cx a x) :
      FormulaTree g p (n+1) Γ cx (.mk (.quant q [] (.mk [] a bp)) sp) x
  | quant {n Γ cx a sp bp pat dom bs loc t v inside q x} {d : Tm .empty Γ (.set t)}
      (kind : q = _root_.Surface.Quant.all ∨ q = .exists_) (bind : Bound Γ cx pat dom d v inside)
      (child : FormulaTree g p n (Γ.extend v t) inside (.mk (.quant q bs (.mk [] a bp)) sp) x) :
      FormulaTree g p (n+1) Γ cx (.mk (.quant q (.mk pat dom loc :: bs) (.mk [] a bp)) sp)
        (if q == .all then ⟨.all v d.e x.φ,.all d.ok x.ok⟩ else ⟨.any v d.e x.φ,.any d.ok x.ok⟩)

variable {g : _root_.Surface.Graph} {p : Input} {n : Nat} {Γ : TyEnv} {cx : Cx} {e : SExpr}

theorem FormulaTree.translate {x} (h : FormulaTree g p n Γ cx e x) :
    trTemp p.st p.S n Γ cx e = .ok x := by
  induction h with
  | @state _ _ _ r _ site body =>
    have params : r.decl.params = [] := by simpa [receiver] using
      (show r.decl.params.isEmpty = true from (Bool.and_eq_true_iff.mp site.header).2)
    have hit := site.resolve
    unfold expr at hit ⊢
    rw [trTemp.eq_def]
    simp only [hit,Ref.resolved,params,Bind.bind,Except.bind,statePredIn]
    unfold Ref.resolved at body
    rw [body]; rfl
  | @step _ _ _ r _ site body =>
    have len : r.decl.params.length = 1 := by
      exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp site.header).2
    obtain ⟨a,params⟩ := List.length_eq_one_iff.mp len
    have hit := site.resolve
    unfold expr at hit ⊢
    rw [trTemp.eq_def]
    simp only [hit,Ref.resolved,params,Bind.bind,Except.bind,stepPredIn]
    unfold Ref.resolved at body
    rw [body]; rfl
  | one body | two body => rw [trTemp.eq_def]; simp only [body]; rfl
  | neg _ ih | block _ ih => rw [trTemp.eq_def] <;> simp only [ih] <;> rfl
  | conj _ _ l r | disj _ _ l r | imp _ _ l r =>
    rw [trTemp.eq_def]; simp only [l,r]; rfl
  | always _ ih | eventually _ ih =>
    unfold op
    rw [trTemp.eq_def]; simp only [ih]; rfl
  | leads _ _ l r =>
    unfold op
    rw [trTemp.eq_def]; simp only [l,r]; rfl
  | tail kind _ ih =>
    rcases kind with rfl|rfl <;> rw [trTemp.eq_def] <;>
      simp only [Bind.bind,Except.bind,pure,Except.pure,ih]
  | quant kind bind _ ih =>
    obtain ⟨c,flag,dom,hit⟩ := bind.domain
    rcases kind with rfl|rfl <;> rw [trTemp.eq_def] <;>
      simp only [Bind.bind,Except.bind,pure,Except.pure,dom,setElem,hit,List.isEmpty_nil,
        Bool.not_true,Bool.false_eq_true,↓reduceIte,Tm.at?,Tm.cast,ih] <;> rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.Temporal
