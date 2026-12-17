import Pipeline.Surface.Tr.Whole.Records.BodyQuant

/-! F0019, #440. Open induction cases for review only. No gate imports or
elaborates this file. Completed proofs belong in BodyQuant. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyStmt (ActionReached)

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {k d : Nat}
  {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
  {ss : List SStmt} {tail : SExpr} {bs : List SBinder}
  {st before after : St} {rs : BodyLimits.RequestRoots st}
  {state : Check.Ty} {sp : Span} {acc result : History}

/- Each example is a local step of the pending mutual induction. The
checked consumer, target type and suffix are fixed before generalizing
over the environment after each binder and the remaining list. Tuple
names that collide with constructors await round 16 lookup. -/
section
variable {start mid finish : St} {raw : V} {want : Option Check.Ty} {τ : Ty}
  {base : TyEnv}

example (all : Bool) (blockSpan : Span) (selected : BodyLimits.roots st = .ok rs)
    (outer : LocalValue rs (d+2) start
      (.mk (.quant (if all then .all else .exists_) bs (.mk ss tail blockSpan)) sp) want raw mid
      (k+2) Φ base cx .bool)
    (enter : Check.enter.run start = .ok ((),before))
    (run : (Check.bindersAt (d+1) bs false).run before = .ok (result,after))
    (checked : LocalBlock (d+1) after (.mk ss tail blockSpan) .bool .bool st)
    (body : ∀ bound n Δ c, LocalBinders rs d before bs k bound cx after result [] n Φ Δ c →
      LocalBlock (d+1) after (.mk ss tail blockSpan) .bool .bool st →
      ∃ p, trBlockAt n Φ Δ c .bool ss tail = .ok p) :
    ∀ n Δ c, LocalBinders rs d before bs k base cx before ([],[]) bs n Φ Δ c →
      ∃ p, trQuant (n+1) Φ Δ c all bs ss tail = .ok p := by
  refine bindersInduction selected run (fun s a xs => ∀ bound n Δ c,
    LocalBinders rs d before bs k bound cx s a xs n Φ Δ c →
    ∃ p, trQuant (n+1) Φ Δ c all xs ss tail = .ok p) ?_ ?_ ?_ base
  · intro bound n Δ c reached
    obtain ⟨p,h⟩ := body bound n Δ c reached checked
    exact ⟨p,quantNil all h⟩
  · intro s m a r p e pos rest head next spans ih bound n Δ c reached
    sorry -- expression domain: effective pattern type after notePat, then quantScope
  · intro s m a r p t pos rest head next spans decls ih bound n Δ c reached
    sorry -- type domain: same pattern law and substitution-stable type lookup

example (b : _root_.Surface.AnyBody) (selected : BodyLimits.roots st = .ok rs)
    (outer : ActionReached rs (d+2) state start [] (.mk (.any bs b) sp) finish (k+2)
      base cx alg out)
    (enter : Check.enter.run start = .ok ((),before))
    (run : (Check.bindersAt (d+1) bs false).run before = .ok (result,after))
    (checked : match b with
      | .block z => ∃ last, (Check.stepBlockAt (d+1) z state).run after = .ok ((),last)
      | .arms es => ∃ last, (branches (d+1) state es).run after = .ok ((),last))
    (block : ∀ stmts last pos bound n Δ c, b = .block (.mk stmts last pos) →
      LocalBinders rs d before bs k bound cx after result [] n Φ Δ c →
      ∀ τ, Front.lay st Front.layDepth state = some τ → BodyStmt.Handles Φ τ F alg out →
      ∀ z, (Check.stepBlockAt (d+1) (.mk stmts last pos) state).run after = .ok ((),z) →
      ∃ a, trBlockA n Φ Δ c F alg out stmts last = .ok a)
    (branch : ∀ es bound n Δ c, b = .arms es →
      LocalBinders rs d before bs k bound cx after result [] n Φ Δ c →
      ∀ τ, Front.lay st Front.layDepth state = some τ → BodyStmt.Handles Φ τ F alg out →
      ∀ s m e, e ∈ es → (Check.stepBranchAt (d+1) e state).run s = .ok ((),m) →
        BodyLimits.SpanInjective st → BodyLimits.Declaration.Distinct st →
        ∃ a, trA n Φ Δ c F alg out e = .ok a) :
    ∀ n Δ c, LocalBinders rs d before bs k base cx before ([],[]) bs n Φ Δ c →
      ∃ a, trAny (n+1) Φ Δ c F alg out bs b = .ok a := by
  refine bindersInduction selected run (fun s a xs => ∀ bound n Δ c,
    LocalBinders rs d before bs k bound cx s a xs n Φ Δ c →
    ∃ v, trAny (n+1) Φ Δ c F alg out xs b = .ok v) ?_ ?_ ?_ base
  · intro bound n Δ c reached
    obtain ⟨σ,layout,handles⟩ := outer.continuation
    cases b with
    | block z =>
      obtain ⟨stmts,last,pos⟩ := z
      obtain ⟨endState,hcheck⟩ := checked
      obtain ⟨v,h⟩ := block stmts last pos bound n Δ c rfl reached σ layout handles endState hcheck
      exact ⟨v,anyBlock pos h⟩
    | arms es =>
      obtain ⟨endState,hcheck⟩ := checked
      have eq := reached.sameState
      subst st
      obtain ⟨as,_,h⟩ := anyArms (cx := c) (alg := alg) (out := out) (Γ := Δ) (k := n)
        selected hcheck (branch es bound n Δ c rfl reached σ layout handles)
      exact ⟨alg.any as,h⟩
  · intro s m a r p e pos rest head next spans ih bound n Δ c reached
    cases mapsBinder (.mk p (.in_ e) pos) with
    | none => sorry -- effective pattern type and binding projections for oneOf
    | some args => sorry -- maps identity and closed keys, including repeated value reads
  · intro s m a r p t pos rest head next spans decls ih bound n Δ c reached
    sorry -- effective pattern type and finite type under the original substitution

example (selected : BodyLimits.roots st = .ok rs)
    (value : SExpr) (filter : Option SExpr)
    (outer : LocalValue rs (d+2) start (.mk (.setOf value bs filter) sp) want raw mid
      (k+2) Φ base cx (.set τ))
    (enter : Check.enter.run start = .ok ((),before))
    (run : (Check.bindersAt (d+1) bs false).run before = .ok (result,after))
    (projection : ∃ m v z,
      (match filter with
       | none => m = after
       | some f => ∃ p, (Check.exprAt (d+1) f (some .bool)).run after = .ok (p,m)) ∧
      (Check.exprAt (d+1) value (match want with
        | some (.set t) => some t | _ => none)).run m = .ok (v,z) ∧
      raw.ty = .set v.ty ∧ Front.lay st Front.layDepth v.ty = some τ) :
    ∀ n Δ c, LocalBinders rs d before bs k base cx before ([],[]) bs n Φ Δ c →
      bs = [] ∨ ∃ t, trUnion (n+1) Φ Δ c τ bs value filter = .ok t := by
  refine bindersInduction selected run (fun s a xs => ∀ bound n Δ c,
    LocalBinders rs d before bs k bound cx s a xs n Φ Δ c →
    xs = [] ∨ ∃ t, trUnion (n+1) Φ Δ c τ xs value filter = .ok t) ?_ ?_ ?_ base
  · exact fun _ _ _ _ _ => .inl rfl -- EmptySetOf
  · intro s m a r p e pos rest head next spans ih bound n Δ c reached
    right
    cases rest with
    | nil => sorry -- final pattern type, optional filter and projection
    | cons b bs => sorry -- effective pattern type and closedValues agreement or symbolic union
  · intro s m a r p t pos rest head next spans decls ih bound n Δ c reached
    right
    cases rest with
    | nil => sorry -- substituted type and final pattern type
    | cons b bs => sorry -- type enumeration agreement or symbolic fallback
end

section
variable {want : Option Check.Ty} {v : V} {τ : Ty} {z : St}

example (items : List SExpr)
    (reached : LocalValue rs (d+1) before (.mk (.set items) sp) want v after k Φ Γ cx τ) :
    ∃ t, tr k Φ Γ cx (.mk (.set items) sp) = .ok ⟨τ,t⟩ := by
  cases items with
  | nil => sorry -- EmptyLiteralType excluded, effective set or map layout
  | cons e es => sorry -- common element type after sibling inference and narrowing

example (items : List (SExpr × SExpr))
    (reached : LocalValue rs (d+1) before (.mk (.map items) sp) want v after k Φ Γ cx τ) :
    ∃ t, tr k Φ Γ cx (.mk (.map items) sp) = .ok ⟨τ,t⟩ := by
  cases items with
  | nil => sorry -- effective contextual map layout
  | cons e es => sorry -- independent key and value joins and ordered entry writes

example (keys vals : SExpr) (id path call : Span)
    (run : (Check.callExprAt (d+1) (.mk (.path ⟨[⟨"maps",id⟩],path⟩) call)
      [.mk none keys,.mk none vals] want sp).run before = .ok (v,after))
    (reached : LocalValue rs (d+2) before (.mk (.call (.mk (.path ⟨[⟨"maps",id⟩],path⟩) call)
      [.mk none keys,.mk none vals]) sp) want v after k Φ Γ cx τ) :
    ∃ t, tr k Φ Γ cx (.mk (.call (.mk (.path ⟨[⟨"maps",id⟩],path⟩) call)
      [.mk none keys,.mk none vals]) sp) = .ok ⟨τ,t⟩ := by
  sorry -- intrinsic absence of a declaration write, key and value set layouts

example (q : _root_.Surface.Quant) (b : SBlock)
    (reached : LocalValue rs (d+1) before (.mk (.quant q bs b) sp) want v after k Φ Γ cx τ) :
    ∃ t, tr k Φ Γ cx (.mk (.quant q bs b) sp) = .ok ⟨τ,t⟩ := by
  cases q with
  | all => sorry -- effective coercion at the Boolean wrapper and the scoped block IH
  | exists_ => sorry -- same wrapper law, existential branch
  | choose => sorry -- QuantifierBinder excluded, head pattern type equals result type
  | sum => sorry -- QuantifierBinder and SequenceSum excluded, summand layout and enumeration

example (value : SExpr) (filter : Option SExpr)
    (reached : LocalValue rs (d+1) before (.mk (.setOf value bs filter) sp) want v after k Φ Γ cx τ) :
    ∃ t, tr k Φ Γ cx (.mk (.setOf value bs filter) sp) = .ok ⟨τ,t⟩ := by
  sorry -- effective result layout and coercion for trUnion, EmptySetOf excluded

example (key value : SExpr)
    (run : (Check.mapOfAt (d+1) key value bs want sp).run before = .ok (v,after))
    (reached : LocalValue rs (d+2) before (.mk (.mapOf key value bs) sp) want v after k Φ Γ cx τ) :
    BodyLimits.keyMatches key bs = false ∨ ∃ t, tr k Φ Γ cx (.mk (.mapOf key value bs) sp) = .ok ⟨τ,t⟩ := by
  cases h : BodyLimits.keyMatches key bs with
  | false => exact .inl rfl -- MapKey
  | true =>
    right
    by_cases one : bs.length = 1
    · sorry -- domainWant and the effective binder and result types
    · sorry -- tuple key and projection types across the two checker scopes

example (l r : SExpr)
    (run : (Check.binaryAt (d+1) .in_ l r want sp).run before = .ok (v,after))
    (reached : LocalValue rs (d+2) before (.mk (.binary .in_ l r) sp) want v after k Φ Γ cx τ) :
    ∃ t, tr k Φ Γ cx (.mk (.binary .in_ l r) sp) = .ok ⟨τ,t⟩ := by
  by_cases literal : Check.literalSet r = true
  · sorry -- effective fixed width or Int after the expectedV probe
  · by_cases infer : ∃ m, (Check.needsContextAt d r).run before = .ok (true,m)
    · sorry -- left-driven set element and coercion writes
    · by_cases range : ∃ lo hi inc, r.k = .range lo hi inc
      · sorry -- direct endpoint reads and absence of a fixed-width override
      · sorry -- right-driven element type, including the Nat probe

example (recv : SExpr) (m : _root_.Surface.Ident) (args : List SArg)
    (name : m.text = "contains" ∨ m.text = "contains_key")
    (run : (Check.methodExprAt (d+1) recv m args sp).run before = .ok (v,after))
    (reached : LocalValue rs (d+2) before (.mk (.method recv m args) sp) want v after k Φ Γ cx τ) :
    ∃ t, tr k Φ Γ cx (.mk (.method recv m args) sp) = .ok ⟨τ,t⟩ := by
  cases name with
  | inl h => sorry -- contains requires declared or pure method resolution in the checker
  | inr h => sorry -- contains_key dispatch, receiver owner and effective probe type

example (lo hi : SExpr) (inc : Bool)
    (reached : LocalValue rs (d+1) before (.mk (.range lo hi inc) sp) want v after k Φ Γ cx τ) :
    ∃ t, tr k Φ Γ cx (.mk (.range lo hi inc) sp) = .ok ⟨τ,t⟩ := by
  sorry -- effective endpoint and outer coercions for rangeValue

example (lo hi : SExpr) (inc : Bool) (l h : String)
    {start source : St} {budget : Nat} {base bound : TyEnv} {parent : Cx}
    (pattern : _root_.Surface.Pattern) (pos : Span) (rest whole : List SBinder)
    (body : _root_.Surface.AnyBody) (site : Span)
    (outer : ActionReached rs (d+4) state source [] (.mk (.any whole body) site) z
      (budget+2) base parent alg out)
    (entered : Check.enter.run source = .ok ((),start))
    (reached : LocalBinders rs (d+2) start whole budget bound parent before acc
      (.mk pattern (.type (.mk (.range lo hi inc) sp)) pos :: rest) (k+1) Φ Γ cx)
    (run : (Check.tyAt (d+1) (.mk (.range lo hi inc) sp)).run before = .ok (.range l h,after))
    (bounds : ∃ m, (Check.boundConstAt d lo false).run before = .ok (l,m) ∧
      (Check.boundConstAt d hi (!inc)).run m = .ok (h,after)) :
    ∃ t, typeDom k Φ Γ cx (.range l h) = .ok ⟨.set .int,t⟩ := by
  sorry -- constant owner, normalized range equality and alias/const cache substitution

example (x : _root_.Surface.Ident) (set : SExpr) (b : SBlock)
    (run : (Check.stepAt (d+1) (.mk (.random x set b) sp) state).run before = .ok ((),after))
    (reached : ActionReached rs (d+1) state before [] (.mk (.random x set b) sp) after
      k Γ cx alg out) :
    ∃ a, trA k Φ Γ cx F alg out (.mk (.random x set b) sp) = .ok a := by
  sorry -- effective element type and block layout under the draw

example (pos : Span) (p : _root_.Surface.Pattern) (ann : Option _root_.Surface.TypeExpr)
    (path : _root_.Surface.Path) (callSite : Span) (arg : SExpr) (name : Check.pathText path = "one_of")
    (reached : ActionReached rs (d+1) state before (.let_ p ann
      (.mk (.call (.mk (.path path) callSite) [.mk none arg]) sp) pos :: ss) tail z (k+1)
      Γ cx alg out)
    (suffix : ∀ m Δ c, ActionReached rs (d+1) state m ss tail z k Δ c alg out →
      ∃ a, trBlockA (k+1) Φ Δ c F alg out ss tail = .ok a) :
    ∃ a, trBlockA (k+2) Φ Γ cx F alg out (.let_ p ann
      (.mk (.call (.mk (.path path) callSite) [.mk none arg]) sp) pos :: ss) tail = .ok a := by
  obtain ⟨m,run,rest⟩ := BodyStmt.stepsCons reached.run
  have head := BodyStmt.actionHead run
  have checked := BodyStmt.actionSuffixes rest
  by_cases maps : ∃ keys vals, BodyStmt.Maps arg keys vals
  · sorry -- annotation in original scope, closed-key agreement and continuation after each pick
  · sorry -- annotation in original scope, element layout and suffix under the chosen name
end

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
