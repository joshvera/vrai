import Pipeline.Surface.Tr.Whole.Records.BodyRecords
import Pipeline.Surface.Tr.Whole.Records.BodySlot

/-! F0019, #440. Unfinished records and match cases for checkpoint review.
Keep these examples outside the gates until their obligations are proved. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open Pipeline.Surface.Front (CTy)

variable {st : St} {rs : BodyLimits.RequestRoots st}
  {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {τ σ : Ty}
  {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
  {d k : Nat} {sp : Span} {before after : St} {want : Option CTy} {v : V}

open BodyStmt (Ready StmtReached)

variable {u : Open Φ σ} {t : CTy} {p : Pattern} {arms : Arms}

/- After arm expansion the two refused pattern forms are exactly the
scanner branches BitPattern and NestedAlternative. -/
set_option maxHeartbeats 1000000 in
example (selected : BodyLimits.roots st = .ok rs)
    (checked : ∃ g m, Check.checkModel g m true = .ok st)
    (clear : BodyLimits.scan st = .ok ())
    {result : Check.IPat} (path : PatternPath rs d before p t)
    (run : (Check.patternAt d p t none).run before = .ok (result,after))
    (owner : cx.st = st) (layout : Front.lay st Front.layDepth t = some σ)
    (allowed : BodyLimits.pattern cx false (k+1) t p = .ok ())
    (read : ∃ a, u Γ = .ok a) :
    Matched Γ cx (k+1) p t u := by
  refine patternInduction selected path run (fun _ _ q a _ _ =>
    ∀ (c : Cx) (n : Nat) (Δ : TyEnv) (ty : Ty) (x : Open Φ ty),
      c.st = st → Front.lay st Front.layDepth a = some ty →
      BodyLimits.pattern c false (n+1) a q = .ok () →
      (∃ v, x Δ = .ok v) → Matched Δ c (n+1) q a x)
    ?_ cx k Γ σ u owner layout allowed read
  intro depth b kind s a r z edge source spans ih c n Δ ty x final lay ok input
  cases kind with
  | wild => exact wildcard
  | bool value =>
    have eq : ty = .bool := by
      sorry -- invert expectTy and use the Boolean layout
    subst ty
    obtain ⟨v,h⟩ := input
    exact boolPattern h value
  | int i =>
    have shape : ty = .int ∨ ∃ sign width, ty = .bv sign width := by
      sorry -- invert bvWant or isInt, including range types
    rcases shape with rfl | ⟨sign,width,rfl⟩
    · obtain ⟨v,h⟩ := input
      exact intPattern h i
    · obtain ⟨v,h⟩ := input
      exact fixedPattern h i
  | bitVec lit =>
    rw [BodyLimits.pattern] at ok
    contradiction
  | path q =>
    cases h : ctorOf c a q with
    | error msg => sorry -- payload layout lookup
    | ok ctor =>
      cases ctor with
      | some info => sorry -- nullary constructor test
      | none =>
        refine namePattern h ?_ input
        sorry -- rule out an unresolved qualified path using patternAt
  | positional => sorry -- ordered payload projection under the temporary
  | named => sorry -- declaration indices, shorthand and omitted rest
  | tuple => sorry -- apply ih to each checked prefix, compose with subCons
  | or =>
    rw [BodyLimits.pattern] at ok
    contradiction

variable {e : SExpr} {value : V} {z : St}

set_option maxHeartbeats 1500000 in
example (selected : BodyLimits.roots st = .ok rs)
    (scan : ∃ j, BodyLimits.Scanned j cx (k+1) (.value e))
    (form : Form cx e.k)
    (visit : Visit rs d before e want v after value z (k+1) Γ cx τ) :
    ∃ a, tr (k+1) Φ Γ cx e = .ok ⟨τ,a⟩ := by
  refine bodyInduction selected visit.body (fun i b x w r m => ∀ y q n Δ c target,
    (∃ j, BodyLimits.Scanned j c (n+1) (.value x)) → Form c x.k → Visit rs i b x w r m y q (n+1) Δ c target →
    ∃ a, tr (n+1) Φ Δ c x = .ok ⟨target,a⟩) ?_ value z k Γ cx τ scan form visit
  intro depth b kind s w r m checked spans ih y q n Δ c target covered which reached
  by_cases direct : c.wantAtRec c.unit s = none ∧
      Front.lay st Front.layDepth r.ty = some target
  case neg => sorry -- conversion at the enclosing site, including Nat
  obtain ⟨plain,layout⟩ := direct
  change Form c kind at which
  cases which with
  | guarded =>
    obtain ⟨_,covered⟩ := covered
    exact False.elim covered.notGuarded
  | tuple xs =>
    cases xs with
    | nil =>
      cases n with
      | zero => sorry -- BodyFuel for the empty list
      | succ n =>
        obtain ⟨_,ty,a,hit⟩ := emptyTuple (Φ := Φ) (Γ := Δ) (k := n) checked plain
        rw [ty] at layout
        have empty : Front.lay st Front.layDepth (.tuple []) = some (Front.tupTy []) := by
          rw [Front.layDepth,Front.lay,Front.layAll] <;> rfl
        rw [empty] at layout
        cases layout
        exact ⟨a,hit⟩
    | cons x xs => sorry -- componentChecks, recorded children and tupleCons
  | component => sorry -- checked index and layout, then component
  | field x f =>
    cases h : c.resAtRec c.unit f.span with
    | none => sorry -- storedField and projection of the receiver
    | some res => sorry -- derived field receiver and selected callable
  | struct p args fs base =>
    cases base with
    | none =>
      by_cases variant : ∃ id name cs, r.ty = .def_ id ∧
          st.types[id]? = some ⟨name,.variant cs⟩
      · sorry -- named payload row and injection, excluding OptionStruct
      · sorry -- declaration-order row, explicit destinations and shorthands
    | some x =>
      by_cases variableBase : ∃ ts, ∃ u : Tm Φ Δ (Front.tupTy ts), ∃ name,
          trAt n Φ Δ c (Front.tupTy ts) x = .ok u ∧ u.e = .var name
      · sorry -- variable spread and inherited fields
      · sorry -- computed base under its generated let
  | path p t i ctor =>
    have data : ∃ j ts, n = j+1 ∧ c.res p.span = .ok (.ctor t i) ∧
        c.payloadTys t = .ok ts ∧ ts[i]? = some .bool ∧ target = Front.sumTy ts := by
      sorry -- recover payload slot and fuel from the checker and scan
    obtain ⟨j,ts,rfl,res,types,slot,rfl⟩ := data
    obtain ⟨a,hit⟩ := constructorPath (Φ := Φ) (Γ := Δ) (sp := s) (k := j) res types slot
    exact ⟨a,by rw [tr,plain]; exact hit⟩
  | generic => sorry -- specialized nullary path under the instance owner
  | call x args p callee ctor =>
    rcases ctor with recorded | inferred
    · sorry -- positional constructor, trArgs and injection
    · sorry -- inferred Some after declaration precedence
  | matchValue x xs =>
    cases w with
    | none => sorry -- inferred first arm, joinSiblings and source permutation
    | some t => sorry -- flat dispatch or ordered retry, expandAt for alternatives

/- A predicate let starts at the actual statement suffix. For a
destructuring let, recover the ordered reads from the very same plan. -/
example {ss : List SStmt} {tail : SExpr} {ann : Option TypeExpr}
    (selected : BodyLimits.roots st = .ok rs)
    (site : StmtReached rs false (d+1) before (.let_ p ann e sp :: ss) tail (k+2) Γ cx)
    (annotation : (ann.mapM (Check.tyAt (d+1))).run before = .ok (want,z))
    (rhs : (Check.exprAt (d+1) e want).run z = .ok (v,after))
    {post : St}
    (binding : (Check.letPatternAt (d+1) p v.ty v.plain).run after = .ok ((),post))
    (layout : Front.lay st Front.layDepth v.ty = some τ) :
    (∃ x s pos, p = .mk (.path ⟨[x],s⟩) pos) ∨
    ∃ r, matchBinding (Φ := Φ) (k+2) cx.deeper false (cx.temp "l") p v.ty τ = .ok r ∧
      r.isTrue = true ∧ Ready r.lets (Γ.extend (cx.temp "l") τ) ∧
      ∀ name, BodyBindings.SameRead after post cx.deeper r.cx (BodyBindings.origins p) name := by
  have plain := (BodyBindings.annotationPass annotation).structLets.trans (site.plain selected)
  have mode := (((BodyHistory.Pass.step (d+1)).exprAt _ _).run (b := true) rhs).structLets.trans plain
  cases p with
  | mk kind pos =>
    cases kind with
    | wild =>
      let r : PRes Φ := ⟨trueO,true,[⟨cx.deeper.name "_",τ,fun _ => varAt (cx.temp "l") τ⟩],
        cx.deeper.bind "_"⟩
      have plan : matchBinding (Φ := Φ) (k+2) cx.deeper false (cx.temp "l")
          (.mk .wild pos) v.ty τ = .ok r := by
        simp [matchBinding,bindingWrites,Bind.bind,Except.bind,pure,Except.pure] <;> rfl
      exact Or.inr ⟨r,plan,rfl,⟨freshRead (Φ := Φ) (Γ := Γ) (τ := τ) (cx.temp "l"),True.intro⟩,
        BodyBindings.valueReads mode binding plan⟩
    | path q =>
      obtain ⟨x,s,rfl⟩ : ∃ x s, q = ⟨[x],s⟩ := by
        sorry -- invert the singleton test in letPatternAt
      exact Or.inl ⟨x,s,pos,rfl⟩
    | tuple => sorry -- recursive bindingWrites and ordered checker writes
    | named =>
      rw [Check.letPatternAt.eq_def] at binding
      rw [StateT.run_bind,StateT.run_get,pure_bind] at binding
      simp only [mode,Bool.false_eq_true,↓reduceIte] at binding
      contradiction
    | int | bool | bitVec | or | positional =>
      rw [Check.letPatternAt.eq_def] at binding
      contradiction

/- Step matches use the continuation and budget of the same suffix. -/
example (selected : BodyLimits.roots st = .ok rs)
    (reached : BodyStmt.ActionReached rs (d+1) rs.state before []
      (.mk (.match_ e arms) sp) after (k+1) Γ cx alg out) :
    ∃ a, trA (k+1) Φ Γ cx F alg out (.mk (.match_ e arms) sp) = .ok a := by
  have suffix := BodyStmt.actionSuffixes (reached.site.plain selected) reached.run
  cases suffix with
  | action step =>
    obtain ⟨ty,layout,handles⟩ := reached.continuation
    rw [trA.eq_def]
    change ∃ a, trMatchA k Φ Γ cx F alg out e arms = .ok a
    by_cases flat : ∃ t cs, cx.checkTy e.sp = .ok t ∧ cx.ctorInfo t = .ok cs
    · sorry -- constructor dispatch, including retry if a branch fails
    · sorry -- ordered actionCons, actionEnd and expandAt

/- The generated invariant starts at 400. A direct field has 399 left,
and each bound restarts at 1000 in its own recording owner. -/
example {id : Nat} {name lo hi : String} {fs : List Check.Field} {f : Check.Field}
    {x : SOpen Φ} {a : Tm Φ Γ .int}
    (checked : ∃ g m, Check.checkModel g m true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (clear : BodyLimits.scan st = .ok ())
    (state : rs.state = .def_ id) (decl : st.types[id]? = some ⟨name,.struct fs⟩)
    (home : st.typeUnits[id]? = some rs.initial.unit)
    (visible : st.opaqueTys.contains id = false)
    (member : f ∈ fs) (range : f.ty = .range lo hi)
    (context : cx = { st, unit := rs.initial.unit, fn := "type_ok" })
    (field : x Γ = .ok ⟨.int,a⟩) :
    ∃ p, tyOk cx rs.initial.unit 399 f.ty x = .ok (some p) ∧ ∃ q, p Γ = .ok q := by
  have bounds : ∃ l h adjust, trBound 1000 Φ Γ cx lo = .ok (l,false) ∧
      trBound 1000 Φ Γ cx hi = .ok (h,adjust) := by
    sorry -- invert both boundConstAt visits and apply boundChild in each owner
  obtain ⟨l,h,adjust,lower,upper⟩ := bounds
  obtain ⟨p,build,run⟩ := rangeField (main := rs.initial.unit) (k := 398) lower upper field
  rw [range]
  exact ⟨p,build,_,run⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
