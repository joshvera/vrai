import Pipeline.Surface.Tr.Calls.Methods

/-! Experimental F0019 / #248. Nonrecursive, positional function calls.
Each actual is translated with the caller's names in a typing environment
extended by earlier lets. Only the body sees the formal names. -/

namespace Pipeline.Surface.Tr.Fragment.Calls
open _root_.Surface TypedTLA Std.Do
open Pipeline.Surface.Front (CTy)

/-- Slots with a direct checked layout and no Nat conversion. -/
inductive Slot where
  | int | bool | seq | set | map

def Slot.source : Slot → CTy
  | .int => .int
  | .bool => .bool
  | .seq => .seq .int
  | .set => .set .int
  | .map => .map .int .int

def Slot.target : Slot → Ty
  | .int => .int
  | .bool => .bool
  | .seq => .seq .int
  | .set => .set .int
  | .map => .map .int .int

def enter (cx : Cx) (key : String) (u : Nat) : Cx :=
  { st := cx.st, unit := u, key, fn := cx.freshScope key, stack := key :: cx.stack,
    recs := cx.recs, tempDepth := cx.tempDepth, consts := cx.consts }

structure Resolved (cx : Cx) (p : _root_.Surface.Path) (sp : Span) (key : String)
    (f : SFn) (u : Nat) (slots : List Slot) (ret : Slot) : Prop where
  plain : cx.wantAtRec cx.unit sp = none
  found : cx.resAtRec cx.unit p.span = some (.fn key)
  decl : cx.st.fnDefs.get? key = some (f,u)
  pureFn : f.kind = .fn
  free : f.selfParam = none
  signature : cx.st.callables.get? key = some (.fn (slots.map Slot.source) ret.source)
  fresh : cx.stack.contains key = false
  unbound : cx.recs.lookup key = none

variable {cx own : Cx} {Δ : TyEnv} {k u : Nat} {e : SExpr} {a : Slot}
  {key : String} {f : SFn} {p : _root_.Surface.Path} {sp : Span}
  {slots : List Slot} {ps : List Param} {args : List SArg} {body : SBlock}
  {out : Term Δ}

theorem Slot.layout (cx : Cx) (s : Slot) : cx.lay s.source = .ok s.target := by
  cases s <;> rfl

theorem Slot.layouts (cx : Cx) (ss : List Slot) :
    (ss.map Slot.source).mapM cx.lay = .ok (ss.map Slot.target) ∧
    (ss.map Slot.source).mapM natDest = .ok (ss.map (fun _ => false)) := by
  induction ss with
  | nil => exact ⟨rfl,rfl⟩
  | cons s ss ih =>
    have h : natDest s.source = .ok false := by cases s <;> rfl
    simp only [List.map_cons,List.mapM_cons,s.layout,ih.1,ih.2,h]
    exact ⟨rfl,rfl⟩

theorem destination {t : Tm .empty Δ a.target}
    (hit : tr k .empty Δ cx e = .ok ⟨_,t⟩) :
    trDest (k+2) .empty Δ cx a.source a.target e = .ok t := by
  have arg : trAt (k+1) .empty Δ cx a.target e = .ok t := by
    cases a <;> rw [trAt.eq_def] <;> simp only [Slot.target,hit] <;> rfl
  rw [trDest.eq_def]
  simp only [arg]
  split <;> cases a <;> rfl

private theorem asSpec {α : Type} {p : E α} {t : α} (hit : p = .ok t)
    (Q : PostCond α (.except String .pure)) : Triple p (Q.1 t) Q := by
  rw [hit]
  exact fun hp => hp

set_option linter.deprecated.syntax false in
theorem ofSpec {α : Type} {p : E α} {x : α}
    (h : ∀ Q : PostCond α (.except String .pure), Triple p (Q.1 x) Q) :
    p = .ok x := by
  have eq : ⦃⌜True⌝⦄ p ⦃⇓ y => ⌜y = x⌝⦄ := by
    mvcgen [h] <;> trivial
  cases p with
  | ok y =>
    change True → y = x at eq
    rw [eq trivial]
  | error _ =>
    change True → False at eq
    exact False.elim (eq trivial)

set_option linter.deprecated.syntax false in
theorem bindNext {x : Ident} {ty : TypeExpr} {v : Tm .empty Δ a.target}
    {rest : Term (Δ.extend (own.name x.text) a.target)}
    (actual : tr k .empty Δ cx e = .ok ⟨_,v⟩)
    (tail : bindParams (k+2) .empty (Δ.extend (own.name x.text) a.target) cx
      (own.bind x.text) ps (slots.map Slot.source) (slots.map Slot.target) args body =
        .ok rest) :
    bindParams (k+3) .empty Δ cx own (.mk x ty sp :: ps)
      ((a :: slots).map Slot.source) ((a :: slots).map Slot.target)
      (.mk none e :: args) body = .ok ⟨_,Tm.letIn (own.name x.text) v rest.tm⟩ := by
  rw [bindParams.eq_def]
  simp only [List.map_cons]
  have first := asSpec (destination (a := a) actual)
  have more := asSpec tail
  apply ofSpec
  intro Q
  mvcgen [first,more] <;> exact fun hp => hp

def callAt (p : _root_.Surface.Path) (fnSpan outer : Span) (args : List SArg) : SExpr :=
  .mk (.call (.mk (.path p) fnSpan) args) outer

theorem invoke (site : Resolved cx p sp key f u slots a) (fnSpan : Span)
    (built : bindParams k .empty Δ cx (enter cx key u) f.params (slots.map Slot.source)
      (slots.map Slot.target) args f.body = .ok out) :
    tr (k+3) .empty Δ cx (callAt p fnSpan sp args) = .ok out := by
  rw [callAt,tr,site.plain]
  change trCall (k+2) .empty Δ cx (.mk (.path p) fnSpan) args sp = _
  rw [trCall.eq_def]
  simp only [pure,Except.pure,Bind.bind,Except.bind,site.found]
  rw [inlineFn.eq_def]
  have kind : (f.kind == FnKind.action) = false := by rw [site.pureFn]; rfl
  have nested : natNested a.source = false := by cases a <;> rfl
  have dest : natDest a.source = .ok false := by cases a <;> rfl
  obtain ⟨layouts,ns⟩ := Slot.layouts cx slots
  unfold enter at built
  simp only [site.decl,kind,site.free,site.signature,site.unbound,site.fresh,layouts,
    a.layout,ns,nested,dest,Bool.false_eq_true,ite_false,Option.isSome_none,Bool.false_and,
    pure,Except.pure,Bind.bind,Except.bind,built,tryTranslation]
  cases f.body <;> simp only <;> split <;> rfl

end Pipeline.Surface.Tr.Fragment.Calls
