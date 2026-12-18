import Pipeline.Surface.Tr.Calls.Helpers

/-! Experimental F0019 / #248. Finite source derivations for ordinary calls
and collection methods. A callee is checked at its definition, including
the actual tail and all formal positions. No translation is a premise. -/

namespace Pipeline.Surface.Tr.Fragment.Calls
open _root_.Surface TypedTLA Std.Do

def mapsAt (m p fnSpan outer : Span) (d r : SExpr) : SExpr :=
  callAt ⟨[⟨"maps",m⟩],p⟩ fnSpan outer [.mk none d,.mk none r]

/-- The inliner evaluates later actuals under earlier lets. A fresh call
key alone does not protect caller variables in a synthetic scope. -/
def CallerVar (cx : Cx) (v : Var) : Prop :=
  v ∈ cx.locals.map Prod.snd ∨ cx.self = some v

/-- Inlining obtains the disjointness premise from the actual scope. -/
theorem enter_avoids (cx : Cx) (key : String) (u : Nat) (x : String) :
    ¬ CallerVar cx ((enter cx key u).name x) := by
  intro hit
  apply cx.freshScope_avoids key x
  apply List.mem_append_left
  simpa [CallerVar, enter, Cx.name] using hit

mutual
inductive Form : Cx → (Δ : TyEnv) → Nat → SExpr → Term Δ → Prop where
  | int {cx : Cx} {Δ : TyEnv} {k s} (n : Int) (plain : cx.wantAtRec cx.unit s = none)
      (scalar : bvAt cx s = none) :
      Form cx Δ (k+1) (.mk (.int n) s) ⟨_,Tm.intLit n⟩
  | bool {cx : Cx} {Δ : TyEnv} {k s} (b : Bool) (plain : cx.wantAtRec cx.unit s = none) :
      Form cx Δ (k+1) (.mk (.bool b) s) ⟨_,Tm.boolLit b⟩
  | localVar {cx : Cx} {Δ : TyEnv} {k s τ v x} {p : _root_.Surface.Path}
      (plain : cx.wantAtRec cx.unit s = none) (resolved : cx.resAtRec cx.unit p.span = some (.local_ x))
      (visible : cx.locals.lookup x = some v) (typed : Δ v = some τ) :
      Form cx Δ (k+2) (.mk (.path p) s) ⟨τ,⟨.var v,.var typed⟩⟩
  | less {cx : Cx} {Δ : TyEnv} {k s} {l r : SExpr} {x y : Tm .empty Δ .int}
      (plain : cx.wantAtRec cx.unit s = none)
      (lhs : bvAt cx l.sp = none) (rhs : bvAt cx r.sp = none)
      (left : Form cx Δ k l ⟨_,x⟩) (right : Form cx Δ k r ⟨_,y⟩) :
      Form cx Δ (k+3) (.mk (.binary .lt l r) s) ⟨_,Tm.lt x y⟩
  | lessEq {cx : Cx} {Δ : TyEnv} {k s} {l r : SExpr} {x y : Tm .empty Δ .int}
      (plain : cx.wantAtRec cx.unit s = none) (read : cx.tyAtRec cx.unit l.sp = some .int)
      (rhs : bvAt cx r.sp = none)
      (left : Form cx Δ k l ⟨_,x⟩) (right : Form cx Δ k r ⟨_,y⟩) :
      Form cx Δ (k+3) (.mk (.binary .le l r) s) ⟨_,Tm.le x y⟩
  | chooseInt {cx : Cx} {Δ : TyEnv} {k s p q cond yes no}
      {b : Tm .empty Δ .bool} {x y : Tm .empty Δ .int}
      (plain : cx.wantAtRec cx.unit s = none) (read : cx.tyAtRec cx.unit s = some .int)
      (block : cx.wantAtRec cx.unit q = none)
      (test : Form cx Δ (k+2) cond ⟨_,b⟩)
      (thenArm : Form cx Δ (k+1) yes ⟨_,x⟩) (elseArm : Form cx Δ k no ⟨_,y⟩) :
      Form cx Δ (k+4) (.mk (.if_ cond (.mk [] yes p)
        (some (.mk (.block (.mk [] no q)) q))) s) ⟨_,Tm.ite b x y⟩
  | emptySeq {cx : Cx} {Δ : TyEnv} {k s} (plain : cx.wantAtRec cx.unit s = none)
      (read : cx.tyAtRec cx.unit s = some (.seq .int)) :
      Form cx Δ (k+2) (.mk (.seq []) s) ⟨_,Tm.seqEmpty .int⟩
  | emptyMap {cx : Cx} {Δ : TyEnv} {k s} (plain : cx.wantAtRec cx.unit s = none)
      (read : cx.tyAtRec cx.unit s = some (.map .int .int)) :
      Form cx Δ (k+2) (.mk (.map []) s) ⟨_,Tm.mapEmpty .int .int⟩
  | singleton {cx : Cx} {Δ : TyEnv} {k s e} {t : Tm .empty Δ .int}
      (plain : cx.wantAtRec cx.unit s = none) (read : cx.tyAtRec cx.unit s = some (.set .int))
      (elem : Form cx Δ k e ⟨_,t⟩) :
      Form cx Δ (k+3) (.mk (.set [e]) s) ⟨_,setLit .int [t]⟩
  | maps {cx : Cx} {Δ : TyEnv} {k m p fnSpan s d r} {x y : Tm .empty Δ (.set .int)}
      (plain : cx.wantAtRec cx.unit s = none) (builtin : cx.resAtRec cx.unit p = none)
      (domain : Form cx Δ k d ⟨_,x⟩) (range : Form cx Δ k r ⟨_,y⟩) :
      Form cx Δ (k+2) (mapsAt m p fnSpan s d r) ⟨_,Tm.setMaps x y⟩
  | method {cx : Cx} {Δ : TyEnv} {k e m s c r name xs out}
      (site : Site cx e m s c) (op : Method cx c r name xs out)
      (recv : Form cx Δ (k+1) e r) (args : ∀ a ∈ xs, Form cx Δ k a.1 ⟨_,a.2⟩) :
      Form cx Δ (k+3) (.mk (.method e ⟨name,m⟩ (positional xs)) s) out
  | helper {cx : Cx} {Δ : TyEnv} {k p fnSpan s key f u slots args} {a : Slot} {t : Tm .empty Δ a.target}
      (site : Resolved cx p s key f u slots a)
      (bind : Bindings cx (enter cx key u) Δ k f.params slots args f.body ⟨_,t⟩) :
      Form cx Δ (k+3) (callAt p fnSpan s args) ⟨_,t⟩

inductive Bindings : Cx → Cx → (Δ : TyEnv) → Nat → List Param → List Slot →
    List SArg → SBlock → Term Δ → Prop where
  | done {cx own : Cx} {Δ : TyEnv} {k e s out} (tail : Form own Δ k e out) :
      Bindings cx own Δ (k+2) [] [] [] (.mk [] e s) out
  | next {cx own : Cx} {Δ : TyEnv} {k e ps slots args body ty sp}
      {x : Ident} {a : Slot} {v : Tm .empty Δ a.target}
      {rest : Term (Δ.extend (own.name x.text) a.target)}
      (apart : ¬ CallerVar cx (own.name x.text))
      (actual : Form cx Δ k e ⟨_,v⟩)
      (tail : Bindings cx (own.bind x.text) (Δ.extend (own.name x.text) a.target)
        (k+2) ps slots args body rest) :
      Bindings cx own Δ (k+3) (.mk x ty sp :: ps) (a :: slots) (.mk none e :: args)
        body ⟨_,Tm.letIn (own.name x.text) v rest.tm⟩
end

/-- Each formal update leaves every caller lookup unchanged, including
when the formal and the caller local have the same type. -/
theorem Bindings.preserves {cx own : Cx} {Δ : TyEnv} {k ps slots args body out}
    (h : Bindings cx own Δ k ps slots args body out)
    {x : Ident} {ty sp} (param : Param.mk x ty sp ∈ ps)
    {v : Var} (visible : CallerVar cx v) (ρ : ValEnv) (value : Val) :
    (ρ.extend (own.name x.text) value) v = ρ v := by
  induction ps generalizing own Δ k slots args out with
  | nil => cases param
  | cons p ps ih =>
    cases h with
    | next apart _ tail =>
      rcases List.mem_cons.mp param with eq | later
      · cases eq
        have ne : v ≠ own.name x.text := fun e => apart (e ▸ visible)
        simp [ValEnv.extend, ne]
      · have keep := ih tail later
        exact keep

private theorem typeAt {cx : Cx} {s : Span} (a : Slot)
    (read : cx.tyAtRec cx.unit s = some a.source) : cx.tyAt s = .ok a.target := by
  simp only [Cx.tyAt,Cx.checkTy,read]
  exact a.layout cx

theorem translate {cx : Cx} {Δ : TyEnv} {k e out} (h : Form cx Δ k e out) :
    tr k .empty Δ cx e = .ok out := by
  induction h using Form.rec (motive_2 := fun caller own Δ k ps ss as_ body v _ =>
    bindParams k .empty Δ caller own ps (ss.map Slot.source) (ss.map Slot.target) as_ body =
      .ok v) with
  | int _ plain scalar => rw [tr,plain]; simp only [scalar]; rfl
  | bool _ plain => rw [tr,plain]; rfl
  | localVar plain resolved visible typed =>
    rw [tr,plain]
    simp only [trPath,Cx.res,resolved,pure,Except.pure,Bind.bind,Except.bind,visible]
    unfold Tm.var
    split
    · rename_i _ hit
      rw [typed] at hit
      cases hit
      rfl
    · rename_i hit
      rw [typed] at hit
      contradiction
  | less plain lhs rhs _ _ left right =>
    rw [tr,plain]
    simp only [trBinary,lhs,rhs,integerAt left,integerAt right]
    rfl
  | @lessEq cx _ _ _ l _ _ _ plain read rhs _ _ left right =>
    have lhs : bvAt cx l.sp = none := by simp only [bvAt,read]; rfl
    rw [tr,plain]
    simp only [trBinary,lhs,rhs,typeAt .int read,integerAt left,integerAt right]
    rfl
  | chooseInt plain read block _ _ _ cond yes no =>
    rw [tr,plain]
    simp only [typeAt .int read,Slot.target,Bind.bind,Except.bind,trAt.eq_def,
      trBlockAt,trBlock,cond,yes,tr,block,no]
    rfl
  | emptySeq plain read =>
    rw [tr,plain]
    simp only [typeAt .seq read,Slot.target,trListAt]
    rfl
  | emptyMap plain read =>
    rw [tr,plain]
    simp only [typeAt .map read,Slot.target,trEntries]
    rfl
  | singleton plain read _ ih =>
    rw [tr,plain]
    simp only [typeAt .set read,Slot.target,trListAt,Bind.bind,Except.bind,integerAt ih]
    rfl
  | maps plain builtin _ _ dom ran =>
    rw [mapsAt,callAt,tr,plain]
    simp only [trCall,pure,Except.pure,Bind.bind,Except.bind,builtin,List.map_cons,
      List.map_nil,dom,ran]
    rfl
  | method site op _ _ recv args => exact applyMethod site op recv args
  | helper site _ ih => exact invoke site _ ih
  | done _ ih => simp only [List.map_nil,bindParams,trBlock,ih] <;> rfl
  | next _ _ _ actual tail => exact bindNext actual tail

theorem translateWP {cx : Cx} {Δ : TyEnv} {k e out} (h : Form cx Δ k e out)
    (Q : PostCond (Term Δ) (.except String .pure)) :
    Triple (tr k .empty Δ cx e) (Q.1 out) Q := by
  rw [translate h]
  exact fun hp => hp

/-- Use a receiver proof in the format of Collections.Built.translate.
The same operator rule also applies to comprehensions outside Form. -/
theorem withReceiver {cx : Cx} {Δ : TyEnv} {k e m s c name xs} {r out : Term Δ}
    (site : Site cx e m s c) (op : Method cx c r name xs out)
    (recv : ∀ Q : PostCond (Term Δ) (.except String .pure),
      Triple (tr (k+1) .empty Δ cx e) (Q.1 r) Q)
    (args : ∀ a ∈ xs, Form cx Δ k a.1 ⟨_,a.2⟩) :
    tr (k+3) .empty Δ cx (.mk (.method e ⟨name,m⟩ (positional xs)) s) = .ok out :=
  applyMethod site op (ofSpec recv) (fun a ha => translate (args a ha))

end Pipeline.Surface.Tr.Fragment.Calls
