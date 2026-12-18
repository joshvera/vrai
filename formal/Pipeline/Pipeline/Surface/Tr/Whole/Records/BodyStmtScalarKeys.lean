import Pipeline.Surface.Tr.Whole.Records.BodyStmtKeys

/-! F0019, #440. Scalar map keys across nested constant reads. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Picks
open _root_.Surface TypedTLA
open BodyLimits (observe enumeration typed)

variable {Γ : TyEnv} {c : Cx} {Φ : FnTyEnv} {κ : Ty}
  {key : String} {n : Nat} {s sp : Span} {k : ExprKind}

/-- Both path forms pass the resolution span and enclosing type span
separately to the path translator. -/
inductive ConstantPath : ExprKind → Span → Prop where
  | path (p : _root_.Surface.Path) : ConstantPath (.path p) p.span
  | member (p : _root_.Surface.Path) (ts : List TypeExpr) (m : Ident) :
      ConstantPath (.genericPath p ts (some m)) p.span

def constantCx (c : Cx) (key : String) (u : Nat) : Cx :=
  { c with unit := u, locals := [], self := none, consts := key :: c.consts }

theorem constantTerm {τ : Ty} {dom : Tm Φ Γ τ} (path : ConstantPath k sp)
    (plain : c.wantAtRec c.unit s = none) (read : c.resAtRec c.unit sp = some (.const key))
    (term : tr n Φ Γ c (.mk k s) = .ok ⟨τ,dom⟩) :
    ∃ defn value ty, c.st.consts.get? key = some defn ∧ defn.value = some value ∧
      c.consts.contains key = false ∧ c.checkTy s = .ok ty ∧ c.tyAt s = .ok τ ∧
      trDest (n-2) Φ Γ (constantCx c key defn.valueUnit) ty τ value = .ok dom := by
  cases n with
  | zero => rw [tr] at term; contradiction
  | succ n =>
    have call : trPath n Φ Γ c sp s = .ok ⟨τ,dom⟩ := by
      cases path <;> rw [tr,plain] at term <;> exact term
    cases n with
    | zero => rw [trPath] at call; contradiction
    | succ n =>
      rw [trPath,Cx.res,read] at call
      simp only [Bind.bind,Except.bind,pure,Except.pure] at call
      split at call <;> try contradiction
      rename_i defn found
      split at call <;> try contradiction
      rename_i value body
      split at call <;> try contradiction
      rename_i fresh
      cases layout : c.tyAt s with
      | error => rw [layout] at call; contradiction
      | ok layoutTy =>
        rw [layout] at call
        cases ty : c.checkTy s with
        | error => rw [ty] at call; contradiction
        | ok t =>
          rw [ty] at call
          cases dest : trDest n Φ Γ (constantCx c key defn.valueUnit) t layoutTy value with
          | error =>
            unfold constantCx at dest
            simp only [dest] at call
            contradiction
          | ok a =>
            unfold constantCx at dest
            simp only [dest] at call
            cases call
            exact ⟨defn,value,t,found,body,Bool.eq_false_iff.mpr fresh,rfl,rfl,dest⟩

theorem simpleDest {τ : Ty} {dom : Tm Φ Γ τ} {ty : Check.Ty} {e : SExpr}
    (direct : natNested ty = false) (ordinary : (ty == .nat) = false)
    (term : trDest n Φ Γ c ty τ e = .ok dom) :
    trAt (n-1) Φ Γ c τ e = .ok dom := by
  cases n with
  | zero => rw [trDest] at term; contradiction
  | succ n =>
    rw [trDest] at term
    simp only [direct,natDest,ordinary,Bool.false_eq_true,↓reduceIte,Bind.bind,
      Except.bind,pure,Except.pure,Bool.not_false] at term
    split at term <;> cases h : trAt n Φ Γ c τ e <;>
      rw [h] at term <;> cases term <;> exact h

/-- A scalar element may pass through several constant declarations.
Each read changes the recording unit to that of the initializer and
consumes one observation step. Both destination checks must be direct. -/
inductive ScalarKey : Cx → Nat → Ty → SExpr → Prop where
  | literal {a : Cx} {d : Nat} {τ : Ty} {e : SExpr} (leaf : PlainElement a τ e) :
      ScalarKey a d τ e
  | constant {a : Cx} {d : Nat} {τ : Ty} {k : ExprKind} {s sp : Span} {key : String}
      {defn : Check.ConstDef} {ty declared : Check.Ty} {value : SExpr}
      (path : ConstantPath k sp) (plain : a.wantAtRec a.unit s = none)
      (slot : (typed (scanCx a) s).any Check.isBv = false)
      (read : a.resAtRec a.unit sp = some (.const key))
      (found : a.st.consts.get? key = some defn) (body : defn.value = some value)
      (raw : a.checkTy s = .ok ty) (direct : natNested ty = false) (ordinary : (ty == .nat) = false)
      (decl : a.st.constTys.get? key = some declared)
      (simple : natNested declared = false) (scalar : (declared == .nat) = false)
      (child : ScalarKey (constantCx a key defn.valueUnit) d τ value) :
      ScalarKey a (d+1) τ (.mk k s)

private theorem typedPath {t : Tm Φ Γ κ}
    (path : ConstantPath k sp)
    (term : trAt n Φ Γ c κ (.mk k s) = .ok t) :
    tr (n-1) Φ Γ c (.mk k s) = .ok ⟨κ,t⟩ := by
  cases n with
  | zero => rw [trAt] at term; contradiction
  | succ n =>
    change tr n Φ Γ c (.mk k s) = _
    cases result : tr n Φ Γ c (.mk k s) with
    | error => cases path <;> simp only [trAt,result] at term <;> contradiction
    | ok val =>
      obtain ⟨τ,a⟩ := val
      have eq : a.at? κ "an expression" = .ok t := by
        cases path <;> simp only [trAt,result] at term <;> exact term
      unfold Tm.at? at eq
      split at eq <;> try contradiction
      rename_i same
      subst τ
      cases eq
      rfl

private theorem constantObservation {d : Nat} {stack : List String}
    {defn : Check.ConstDef} {declared : Check.Ty} {value : SExpr} {v : BodyLimits.Fact}
    (path : ConstantPath k sp) (plain : c.wantAtRec c.unit s = none)
    (slot : (typed (scanCx c) s).any Check.isBv = false)
    (read : c.resAtRec c.unit sp = some (.const key))
    (found : c.st.consts.get? key = some defn) (body : defn.value = some value)
    (decl : c.st.constTys.get? key = some declared)
    (simple : natNested declared = false) (scalar : (declared == .nat) = false)
    (child : observe (d+1) (scanCx {constantCx c key defn.valueUnit with consts := stack})
      [] none value = .ok v) :
    observe (d+2) (scanCx {c with consts := stack}) [] none (.mk k s) = .ok v := by
  let a := scanCx {c with consts := stack}
  have step : observe (d+2) a [] none (.mk k s) =
      (BodyLimits.Observation.read (observe (d+1)) a [] none sp >>=
        BodyLimits.Observation.finish a s) := by
    cases path <;> rw [BodyLimits.observe_mk,BodyLimits.Observation.step] <;> rfl
  have res : BodyLimits.resolved a sp = some (.const key) := read
  have item : a.st.consts.get? key = some defn := found
  have recorded : a.st.constTys.get? key = some declared := decl
  have seen : observe (d+1) {a with unit := defn.valueUnit} [] none value = .ok v := child
  have raw : a.wantAtRec a.unit s = none := plain
  have bv : (typed a s).any Check.isBv = false := slot
  change observe (d+2) a [] none (.mk k s) = _
  rw [step]
  simp only [BodyLimits.Observation.read,res,item,body,recorded,seen,Bind.bind,Except.bind,
    BodyLimits.Observation.declared,BodyLimits.Observation.convert,scalar,simple,Bool.false_and,
    Bool.false_eq_true,↓reduceIte,pure,Except.pure,BodyLimits.Observation.finish,raw,bv,ite_self]

theorem scalarKeyElement {d : Nat} {stack : List String} {e : SExpr} {t : Tm Φ Γ κ}
    (chain : ScalarKey c d κ e) (term : trAt n Φ Γ c κ e = .ok t) : Element c d stack e t := by
  induction chain generalizing n with
  | literal leaf => exact plainElement leaf term
  | constant path plain slot read found body raw direct ordinary decl simple scalar child ih =>
    obtain ⟨_,_,_,item,value,_,checked,_,dest⟩ := constantTerm path plain read (typedPath path term)
    rw [found] at item
    cases item
    rw [body] at value
    cases value
    rw [raw] at checked
    cases checked
    intro x hit quote
    obtain ⟨v,seen,encoded⟩ := ih (simpleDest direct ordinary dest) x hit quote
    exact ⟨v,constantObservation path plain slot read found body decl simple scalar seen,encoded⟩

variable {dom : Tm Φ Γ (.set κ)}

/-- Keep element agreement conditional on the successful closed read.
A strict failure in a sibling can select symbolic fallback instead. -/
def SetChildren (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (κ : Ty) (n : Nat) (es : List SExpr) : Prop :=
  ∀ ts xs, trListAt n Φ Γ c κ es = .ok ts →
    evalM elabCfg .empty (fun _ => none) (setLit κ ts).e = .ok (.set xs) →
    xs ≠ [] → (∀ x ∈ xs, ∃ a : Tm Φ Γ κ, quoteAt κ x = some a) →
    ∀ i e, es[i]? = some e → ∀ t : Tm Φ Γ κ,
      trAt (n-(i+1)) Φ Γ c κ e = .ok t → ¬ ScalarKey c 998 κ e → Element c 998 c.consts e t

theorem observedLiteral {es : List SExpr} {s : Span} {d b u v n j}
    {ts : List (Tm Φ Γ κ)}
    (input : Operand c Γ d b (.mk (.set es) s) none v u n κ)
    (terms : trListAt j Φ Γ c κ es = .ok ts)
    (elements : SetChildren Φ Γ c κ j es) :
    Observed c (.mk (.set es) s) (setLit κ ts) := by
  intro xs run many quotes strategy ok
  have all : Elements Φ Γ c 998 c.consts κ j es := by
    intro i e mem t term
    by_cases chain : ScalarKey c 998 κ e
    · exact scalarKeyElement chain term
    exact elements ts xs terms run many quotes i e mem t term chain
  rw [BodyLimits.enumeration_eq] at ok
  rcases literalCount (s := s) (setSlot input) terms run quotes
      all with fail | ⟨m,hit,size⟩
  · change observe 1000 (scanCx c) [] none (.mk (.set es) s) = .error .unknown at fail
    rw [fail] at ok; contradiction
  · change observe 1000 (scanCx c) [] none (.mk (.set es) s) = .ok (.count m) at hit
    rw [hit] at ok; cases ok
    exact size

theorem literalTranslation {es : List SExpr} {s : Span} {d b u v n}
    (input : Operand c Γ d b (.mk (.set es) s) none v u n κ)
    (plain : c.wantAtRec c.unit s = none) (layout : c.tyAt s = .ok (.set κ))
    (term : tr n Φ Γ c (.mk (.set es) s) = .ok ⟨.set κ,dom⟩)
    (children : SetChildren Φ Γ c κ (n-1) es) :
    Observed c (.mk (.set es) s) dom := by
  cases n with
  | zero => rw [tr] at term; contradiction
  | succ n =>
    rw [tr,plain,layout] at term
    simp only [Bind.bind,Except.bind] at term
    cases terms : trListAt n Φ Γ c κ es with
    | error => rw [terms] at term; contradiction
    | ok ts =>
      rw [terms] at term
      cases term
      exact observedLiteral input terms children

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Picks
