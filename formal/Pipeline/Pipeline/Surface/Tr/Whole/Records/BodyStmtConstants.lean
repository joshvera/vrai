import Pipeline.Surface.Tr.Whole.Records.BodyStmtKeys

/-! F0019, #440. A constant used as a map domain is evaluated in the
unit of its value. Only the translator extends the recursion stack. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Picks
open _root_.Surface TypedTLA
open BodyLimits (observe enumeration typed)

variable {Γ : TyEnv} {c : Cx} {Φ : FnTyEnv} {κ : Ty} {dom : Tm Φ Γ (.set κ)}
  {key : String} {n : Nat} {s sp : Span} {k : ExprKind}

/-- Both path forms pass the resolution span and enclosing type span
separately to the path translator. -/
inductive ConstantPath : ExprKind → Span → Prop where
  | path (p : _root_.Surface.Path) : ConstantPath (.path p) p.span
  | member (p : _root_.Surface.Path) (ts : List TypeExpr) (m : Ident) :
      ConstantPath (.genericPath p ts (some m)) p.span

def constantCx (c : Cx) (key : String) (u : Nat) : Cx :=
  { c with unit := u, locals := [], self := none, consts := key :: c.consts }

theorem constantTerm (path : ConstantPath k sp)
    (plain : c.wantAtRec c.unit s = none) (read : c.resAtRec c.unit sp = some (.const key))
    (term : tr n Φ Γ c (.mk k s) = .ok ⟨.set κ,dom⟩) :
    ∃ defn value ty, c.st.consts.get? key = some defn ∧ defn.value = some value ∧
      c.consts.contains key = false ∧ c.checkTy s = .ok ty ∧ c.tyAt s = .ok (.set κ) ∧
      trDest (n-2) Φ Γ (constantCx c key defn.valueUnit) ty (.set κ) value = .ok dom := by
  cases n with
  | zero => rw [tr] at term; contradiction
  | succ n =>
    have call : trPath n Φ Γ c sp s = .ok ⟨.set κ,dom⟩ := by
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
      | ok τ =>
        rw [layout] at call
        cases ty : c.checkTy s with
        | error => rw [ty] at call; contradiction
        | ok t =>
          rw [ty] at call
          cases dest : trDest n Φ Γ (constantCx c key defn.valueUnit) t τ value with
          | error =>
            unfold constantCx at dest
            simp only [dest] at call
            contradiction
          | ok a =>
            unfold constantCx at dest
            simp only [dest] at call
            cases call
            exact ⟨defn,value,t,found,body,Bool.eq_false_iff.mpr fresh,rfl,rfl,dest⟩

private theorem declaredCount {a : Cx} {v : SExpr} {ty : Check.Ty} {m : Nat} :
    BodyLimits.Observation.declared a v ty (.count m) = .ok (.count m) ∨
    BodyLimits.Observation.declared a v ty (.count m) = .error .unknown := by
  simp only [BodyLimits.Observation.declared,BodyLimits.Observation.convert]
  split
  · exact .inl rfl
  split
  · exact .inr rfl
  split <;> first | exact .inl rfl | exact .inr rfl

/-- Successful enumeration rules out a missing declaration type or
an unknown value. Declaring a set cannot decrease its known count. -/
theorem constantCount {defn : Check.ConstDef} {value : SExpr} {answer : BodyLimits.Enumeration}
    (path : ConstantPath k sp)
    (plain : c.wantAtRec c.unit s = none) (read : c.resAtRec c.unit sp = some (.const key))
    (slot : (typed (scanCx c) s).any Check.isBv = false)
    (found : c.st.consts.get? key = some defn) (body : defn.value = some value)
    (child : ∀ ty, c.st.constTys.get? key = some ty →
      let result := observe 999 {scanCx c with unit := defn.valueUnit} [] none value
      result = .error .unknown ∨ ∃ m, result = .ok (.count m) ∧ n ≤ m)
    (ok : enumeration (scanCx c) (.mk k s) = .ok answer) :
    ∃ m, answer = .closed m ∧ n ≤ m := by
  have raw : (scanCx c).wantAtRec (scanCx c).unit s = none := plain
  have res : BodyLimits.resolved (scanCx c) sp = some (.const key) := read
  have item : (scanCx c).st.consts.get? key = some defn := found
  have step : observe 1000 (scanCx c) [] none (.mk k s) =
      (BodyLimits.Observation.read (observe 999) (scanCx c) [] none sp >>=
        BodyLimits.Observation.finish (scanCx c) s) := by
    cases path <;> rw [BodyLimits.observe_mk,BodyLimits.Observation.step] <;> rfl
  rw [BodyLimits.enumeration_eq,step] at ok
  simp only [BodyLimits.Observation.read,res,item,body] at ok
  cases decl : (scanCx c).st.constTys.get? key with
  | none => rw [decl] at ok; contradiction
  | some ty =>
    rw [decl] at ok
    simp only [Bind.bind,Except.bind] at ok
    rcases child ty decl with unknown | ⟨m,seen,size⟩
    · rw [unknown] at ok; contradiction
    rw [seen] at ok
    rcases declaredCount (a := {scanCx c with unit := defn.valueUnit}) (v := value)
        (ty := ty) (m := m) with hit | fail
    · simp only [hit,BodyLimits.Observation.finish,raw,slot,Bool.false_eq_true,↓reduceIte,
        pure,Except.pure] at ok
      cases ok
      exact ⟨m,rfl,size⟩
    · simp only [fail] at ok
      contradiction

private theorem simpleDest {ty : Check.Ty} {e : SExpr}
    (direct : natNested ty = false) (ordinary : (ty == .nat) = false)
    (term : trDest n Φ Γ c ty (.set κ) e = .ok dom) :
    trAt (n-1) Φ Γ c (.set κ) e = .ok dom := by
  cases n with
  | zero => rw [trDest] at term; contradiction
  | succ n =>
    rw [trDest] at term
    simp only [direct,natDest,ordinary,Bool.false_eq_true,↓reduceIte,Bind.bind,
      Except.bind,pure,Except.pure,Bool.not_false] at term
    split at term <;> cases h : trAt n Φ Γ c (.set κ) e <;>
      rw [h] at term <;> cases term <;> exact h

private theorem typedSet {es : List SExpr}
    (shape : κ = .int ∨ κ = .bool ∨ κ = .atom)
    (plain : c.wantAtRec c.unit s = none) (layout : c.tyAt s = .ok (.set κ))
    (term : trAt n Φ Γ c (.set κ) (.mk (.set es) s) = .ok dom) :
    ∃ ts, trListAt (n-2) Φ Γ c κ es = .ok ts ∧ dom = setLit κ ts := by
  cases n with
  | zero => rw [trAt] at term; contradiction
  | succ n =>
    have raw : tr n Φ Γ c (.mk (.set es) s) = .ok ⟨.set κ,dom⟩ := by
      cases result : tr n Φ Γ c (.mk (.set es) s) with
      | error =>
        rcases shape with rfl | rfl | rfl <;> simp only [trAt,result] at term <;> contradiction
      | ok val =>
        obtain ⟨τ,t⟩ := val
        have eq : t.at? (.set κ) "an expression" = .ok dom := by
          rcases shape with rfl | rfl | rfl <;> simp only [trAt,result] at term <;> exact term
        unfold Tm.at? at eq
        split at eq <;> try contradiction
        rename_i same
        subst τ
        cases eq
        rfl
    cases n with
    | zero => rw [tr] at raw; contradiction
    | succ n =>
      rw [tr,plain,layout] at raw
      simp only [Bind.bind,Except.bind] at raw
      cases terms : trListAt n Φ Γ c κ es with
      | error => rw [terms] at raw; contradiction
      | ok ts =>
        rw [terms] at raw
        cases raw
        exact ⟨ts,terms,rfl⟩

/-- A closed literal initializer with no nested Nat conversion needs
no additional expression cases. -/
def ScalarInitializer (c : Cx) (ty : Check.Ty) (κ : Ty) (value : SExpr) : Prop :=
  natNested ty = false ∧ (ty == .nat) = false ∧ (κ = .int ∨ κ = .bool ∨ κ = .atom) ∧
  ∃ es s, value = .mk (.set es) s ∧ c.wantAtRec c.unit s = none ∧ c.tyAt s = .ok (.set κ) ∧
    (typed (scanCx c) s).any Check.isBv = false ∧ ∀ e ∈ es, PlainElement c κ e

theorem initializerCount {ty : Check.Ty} {value : SExpr} {u : Nat} {xs : List Val}
    (simple : ScalarInitializer (constantCx c key u) ty κ value)
    (dest : trDest n Φ Γ (constantCx c key u) ty (.set κ) value = .ok dom)
    (run : evalM elabCfg .empty (fun _ => none) dom.e = .ok (.set xs))
    (quotes : ∀ x ∈ xs, ∃ a : Tm Φ Γ κ, quoteAt κ x = some a) :
    let result := observe 999 {scanCx c with unit := u} [] none value
    result = .error .unknown ∨ ∃ m, result = .ok (.count m) ∧ xs.length ≤ m := by
  obtain ⟨direct,ordinary,shape,es,s,rfl,plain,layout,slot,all⟩ := simple
  obtain ⟨ts,terms,rfl⟩ := typedSet shape plain layout (simpleDest direct ordinary dest)
  refine literalCount (depth := 997) (stack := c.consts) (s := s) slot terms run quotes ?_
  intro i e mem t term other
  exact (other (all _ (List.mem_of_getElem? mem))).elim

/-- The hypothesis concerns only the initializer at its actual
destination, with the scanner in the value's unit and no lexical bindings.
The enclosing read supplies the declaration type and the recorded type
independently. -/
def ConstantValues (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (κ : Ty) (s : Span)
    (key : String) (n : Nat) : Prop :=
  ∀ defn value ty declared, c.st.consts.get? key = some defn → defn.value = some value →
    c.consts.contains key = false → c.checkTy s = .ok ty → c.tyAt s = .ok (.set κ) →
    c.st.constTys.get? key = some declared →
    ¬ ScalarInitializer (constantCx c key defn.valueUnit) ty κ value →
    ∀ dom : Tm Φ Γ (.set κ),
    trDest n Φ Γ (constantCx c key defn.valueUnit) ty (.set κ) value = .ok dom →
    ∀ xs, evalM elabCfg .empty (fun _ => none) dom.e = .ok (.set xs) →
    xs ≠ [] → (∀ x ∈ xs, ∃ a : Tm Φ Γ κ, quoteAt κ x = some a) →
      let result := observe 999 {scanCx c with unit := defn.valueUnit} [] none value
      result = .error .unknown ∨ ∃ m, result = .ok (.count m) ∧ xs.length ≤ m

theorem constantTranslation {d b v u}
    (input : Operand c Γ d b (.mk k s) none v u n κ)
    (path : ConstantPath k sp)
    (plain : c.wantAtRec c.unit s = none) (read : c.resAtRec c.unit sp = some (.const key))
    (term : tr n Φ Γ c (.mk k s) = .ok ⟨.set κ,dom⟩)
    (children : ConstantValues Φ Γ c κ s key (n-2)) :
    Observed c (.mk k s) dom := by
  obtain ⟨defn,value,ty,found,body,fresh,raw,layout,dest⟩ := constantTerm path plain read term
  intro xs run many quotes answer ok
  suffices bound : ∃ m, answer = .closed m ∧ xs.length ≤ m by
    obtain ⟨_,rfl,size⟩ := bound
    exact size
  refine constantCount path plain read (setSlot input) found body ?_ ok
  intro declared h
  by_cases simple : ScalarInitializer (constantCx c key defn.valueUnit) ty κ value
  · exact initializerCount simple dest run quotes
  exact children defn value ty declared found body fresh raw layout h simple dom dest xs run many quotes

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Picks
