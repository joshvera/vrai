import Pipeline.Surface.Tr.Whole.Records.TemporalTrees

/-! F0019 / #248. One output interval per clause and one typed result
per property reference. Soundness is required of the chosen open bodies
and domains, independently of model assembly. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records
open _root_.Surface TypedTLA
open Whole2 (Ref)
open Preservation.Extension (Edge)

namespace Temporal

def fairOp (strong : Bool) := if strong then "strongly_fair" else "weakly_fair"

def instances (d : Atoms.Binding) {S Γ} (v : Var)
    (fs : List (Fair S (TyEnv.extend Γ v .atom))) : List (Fair S Γ) :=
  ((List.range d.labels.length).map fun i => fs.map fun f =>
    (⟨f.strong,Ta.letAct v (Tm.atomLit i) f.act⟩ : Fair S Γ)).flatten

private theorem sortedAtoms (xs : List Nat) (h : xs.Pairwise (· < ·)) :
    sortVals (xs.map Val.atom) = xs.map Val.atom ∧
    dedupSorted (xs.map Val.atom) = xs.map Val.atom := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨first,more⟩ := List.pairwise_cons.mp h
    obtain ⟨sort,dedup⟩ := ih more
    cases xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons y ys =>
      have lt := first y (.head _)
      have less : Val.lt (.atom x) (.atom y) := by
        rw [Val.lt,Val.cmp]; exact Nat.compare_eq_lt.mpr lt
      have ne : Val.atom x ≠ Val.atom y := by simp [Nat.ne_of_lt lt]
      rw [List.map_cons,sortVals,sort,List.map_cons,insertSorted,ite_eq_left less,dedupSorted,ite_eq_right ne]
      rw [List.map_cons] at dedup
      exact ⟨rfl,congrArg _ dedup⟩

private theorem evalAtoms (Γ : TyEnv) (xs : List Nat) (h : xs.Pairwise (· < ·)) :
    evalM elabCfg .empty (fun _ => none)
      (setLit (Φ := .empty) (Γ := Γ) .atom (xs.map Tm.atomLit)).e = .ok (.set (xs.map Val.atom)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have prev := ih (List.pairwise_cons.mp h).2
    have ⟨sort,dedup⟩ := sortedAtoms (x::xs) h
    rw [List.map_cons,setLit,Tm.setInsert]
    simp only [Tm.atomLit,evalM,prev,canonSet,List.map_cons] at *
    rw [sort,dedup]

theorem enumeration (Γ : TyEnv) (d : Atoms.Binding) :
    closedElems (Φ := .empty) (Γ := Γ) "fairness" .atom
      (Atoms.domain (Φ := .empty) (Γ := Γ) d).e =
        .ok ((List.range d.labels.length).map Tm.atomLit) := by
  have quoteAtoms (xs : List Nat) : quoteAllAt (Φ := .empty) (Γ := Γ) .atom (xs.map Val.atom) =
      some (xs.map Tm.atomLit) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,quoteAllAt,ih,quoteAt]; rfl
  rw [closedElems,Atoms.domain,evalAtoms Γ _ List.pairwise_lt_range]
  simp only [quoteAtoms]; rfl

theorem rejectsSwap (Γ : TyEnv) (d : Atoms.Binding) (two : d.labels.length = 2) :
    closedElems (Φ := .empty) (Γ := Γ) "fairness" .atom
      (Atoms.domain (Φ := .empty) (Γ := Γ) d).e ≠ .ok [Tm.atomLit 1,Tm.atomLit 0] := by
  rw [enumeration,two]
  intro bad
  injection bad with order
  have first := congrArg (fun xs => xs.head?.map Tm.e) order
  change some (TypedTLA.Expr.atomLit 0) = some (TypedTLA.Expr.atomLit 1) at first
  contradiction

inductive Clause (g : _root_.Surface.Graph) (p : Input) :
    Nat → (Γ : TyEnv) → Cx → SExpr → List (Fair p.S Γ) → Prop where
  | path {n Γ cx sp r a strong i j k} (site : Site g p.st r .action true)
      (state : cx.st = p.st) (unit : cx.unit = 0)
      (call : inlineA 1000 .empty Γ cx _ (Alg.act .empty p.S) r.key
        (some (.mk .selfValue sp)) [] (Out.top p.S) = .ok a) :
      Clause g p (n+1) Γ cx (.mk (.call (op (fairOp strong) i j k) [.mk none (expr r)]) sp)
        [⟨strong,a⟩]
  | closure {n Γ cx sp x ty xp b loc a strong i j k}
      (body : trA 1000 .empty Γ (cx.bindVar x.text "self") _ (Alg.act .empty p.S)
        (Out.top p.S) b = .ok a) :
      Clause g p (n+1) Γ cx (.mk (.call (op (fairOp strong) i j k)
        [.mk none (.mk (.closure [.mk x ty xp] b) loc)]) sp) [⟨strong,a⟩]
  | tail {n Γ cx a sp bp fs} (inner : Clause g p n Γ cx a fs) :
      Clause g p (n+1) Γ cx (.mk (.quant .all [] (.mk [] a bp)) sp) fs
  | all {n Γ cx a sp bp pat ty loc bs v inside fs} {d : Atoms.Binding}
      (slot : Atoms.Slot p.st d)
      (recorded : cx.patTyRec cx.unit pat.sp = some (.def_ d.id))
      (bound : Bound Γ cx pat (.type ty) (Atoms.domain d) v inside)
      (inner : Clause g p n (Γ.extend v .atom) inside (.mk (.quant .all bs (.mk [] a bp)) sp) fs) :
      Clause g p (n+1) Γ cx
        (.mk (.quant .all (.mk pat (.type ty) loc :: bs) (.mk [] a bp)) sp) (instances d v fs)

variable {g : _root_.Surface.Graph} {p : Input} {n : Nat} {Γ : TyEnv} {cx : Cx} {e : SExpr}

theorem Clause.translate {fs} (h : Clause g p n Γ cx e fs) :
    trFairIn (Steps.act p.S) n Γ cx e = .ok fs := by
  induction h with
  | @path _ _ cx _ r _ strong _ _ _ site state unit call =>
    have key : pathKey cx.st cx.unit r.path = r.key := by rw [state,unit,site.key]
    cases strong <;> unfold op expr <;> rw [trFairIn.eq_def] <;>
      simp only [fairOp,Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind,pure,Except.pure,key] <;>
      erw [call] <;> rfl
  | @closure _ _ _ _ _ _ _ _ _ _ strong _ _ _ body =>
    cases strong <;> unfold op <;> rw [trFairIn.eq_def] <;>
      simp only [fairOp,Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind,pure,Except.pure] <;>
      erw [body] <;> rfl
  | tail _ ih => rw [trFairIn.eq_def]; exact ih
  | all _ _ bound _ ih =>
    obtain ⟨c,flag,dom,hit⟩ := bound.domain
    rw [trFairIn.eq_def]
    simp only [dom,setElem,Bind.bind,Except.bind,pure,Except.pure,hit,List.isEmpty_nil,
      Bool.not_true,Bool.false_eq_true,↓reduceIte,enumeration,ih,List.map_map,Function.comp_def]
    rfl

abbrev FairGroup (p : Input) := List (Fair p.S (Model.selfTy p.S))

inductive Intervals (g : _root_.Surface.Graph) (p : Input) :
    List SExpr → List (FairGroup p) → Prop where
  | nil : Intervals g p [] []
  | cons {e es fs rest} (one : Clause g p 999 (Model.selfTy p.S) (fairCx p) e fs)
      (more : Intervals g p es rest) : Intervals g p (e::es) (fs::rest)

theorem Intervals.translate {es groups} (h : Intervals g p es groups) :
    es.mapM (trFairIn (Steps.act p.S) 999 (Model.selfTy p.S) (fairCx p)) = .ok groups := by
  induction h with
  | nil => rfl
  | cons one _ ih => rw [List.mapM_cons,one.translate,ih]; rfl

inductive FairExpansion (g : _root_.Surface.Graph) (p : Input) :
    Option FairList → FairGroup p → Prop where
  | absent : FairExpansion g p none []
  | present {f : FairList} {groups} (all : Intervals g p f.clauses groups) :
      FairExpansion g p (some f) groups.flatten

theorem FairExpansion.translate {f fs} (h : FairExpansion g p f fs) :
    match f.map FairList.expr with
    | none => fs = []
    | some a => trFair p.S 1000 (Model.selfTy p.S) (fairCx p) a = .ok fs := by
  cases h with
  | absent => rfl
  | present all =>
    simp only [Option.map_some,FairList.expr,trFair]
    rw [trFairIn.eq_def]
    simp only [all.translate]
    rfl

structure Property (g : _root_.Surface.Graph) (p : Input) (r : Ref) (x : TT p.S Closed) : Prop where
  site : Site g p.st r .formula false
  tree : ∃ a sp, r.decl.body = .mk [] a sp ∧ FormulaTree g p 400 Closed (context p.st r) a x

theorem Property.translate {r x} (h : Property g p r x) :
    trProp p.st p.S (expr r) = .ok (r.decl.name.text,x) := by
  obtain ⟨a,sp,eq,tree⟩ := h.tree
  have shape := h.site.header
  simp [receiver] at shape
  rw [trProp,h.site.resolve]
  simp only [Ref.resolved,Bind.bind,Except.bind,shape.1.2,shape.2,Option.isSome_none,
    List.isEmpty_nil,Bool.not_true,Bool.or_self,Bool.false_eq_true,↓reduceIte,eq]
  erw [tree.translate]; rfl

end Temporal
open Temporal

/-- As with Records.Grammar, these are source judgements. A clause is
one root, including its full binder chain and all reachable body reads. -/
structure RequestGrammar where
  fair : _root_.Surface.Graph → Input → SExpr → Prop
  goal : _root_.Surface.Graph → Input → Ref → Prop
  step : _root_.Surface.Graph → Input → Ref → Prop

structure RequestCovered (rules : RequestGrammar) (g : _root_.Surface.Graph) (p : Input) (r : Requests) : Prop where
  fairness : ∀ f, r.fair = some f → ∀ e ∈ f.clauses,
    (clause p.st 999 e).isOk = true ∧ rules.fair g p e
  props : ∀ x ∈ items r.props, Site g p.st x .formula false ∧
    property p.st (expr x) = .ok () ∧ rules.goal g p x
  steps : ∀ x ∈ items r.steps, Site g p.st x .step true ∧
    edge p.st (expr x) = .ok () ∧ rules.step g p x

structure RequestSound (rules : RequestGrammar) : Prop where
  fair : ∀ {g m p ds r e}, Valid (FromTemporal ds r) g m p →
    (clause p.st 999 e).isOk = true → rules.fair g p e →
    ∃ fs, Clause g p 999 (Model.selfTy p.S) (fairCx p) e fs
  goal : ∀ {g m p ds r x}, Valid (FromTemporal ds r) g m p →
    Site g p.st x .formula false → property p.st (expr x) = .ok () →
    rules.goal g p x → ∃ t, Property g p x t
  step : ∀ {g m p ds r x}, Valid (FromTemporal ds r) g m p →
    Site g p.st x .step true → edge p.st (expr x) = .ok () → rules.step g p x →
    ∃ t, stepPredFn p.st p.S Temporal.Closed x.resolved = .ok t

end Pipeline.Surface.Tr.Fragment.Whole.Records
