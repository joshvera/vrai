import Pipeline.Surface.Tr.Preservation.Guards
import Pipeline.SymEval

/-!
# Experimental #249, guarded steps and ordered alternatives

For a singleton integer field, both representations must contain the
same sequence of integers. This rules out even extra ill-shaped results.
No prerequisite that the expansion is error-free or nonempty.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation
open _root_.Surface TypedTLA

def Same (key : String) (raw : Raw) (out : List Val × Bool) : Prop :=
  ∃ ns : List Int, raw.1 = ns.map (row key) ∧ out.1 = ns.map Val.int ∧ raw.2 = out.2

variable {Δ : TyEnv} {s : Schema} {id d k : Nat} {cx : Cx} {key : String} {e : SExpr}

theorem Same.append {x y : Raw} {a b : List Val × Bool}
    (hx : Same key x a) (hy : Same key y b) :
    Same key (combine x y) (a.1 ++ b.1, a.2 || b.2) := by
  obtain ⟨xs, r, t, u⟩ := hx
  obtain ⟨ys, q, v, w⟩ := hy
  exact ⟨xs ++ ys, by simp [combine,r,q], by simp [t,v], by simp [combine,u,w]⟩

/-- A strict integer initializer is evaluated before extending either
environment. The continuation sees the nearest binding. Its entire raw
outcome survives, even when it includes both candidates and an error. -/
theorem strictLet {ρ η x p pat stmt ss tail init next} {ev : Eval}
    (env : RelatedEnv key cx ρ η) (name : one ⟨[x],p⟩ = some x.text)
    (src : x.text ≠ "self") (dst : cx.name x.text ≠ "self")
    (agreement : IntegerResult (ev ρ none e) (evalM elabCfg .empty η init))
    (rest : ∀ i : Int, RelatedEnv key (cx.bind x.text) ((x.text,.scalar (.int i)) :: ρ)
        (η.extend (cx.name x.text) (.int i)) →
      Same key (statements s true ev tail ((x.text,.scalar (.int i)) :: ρ) ss)
        (evalActionM elabCfg (η.extend (cx.name x.text) (.int i)) next)) :
    Same key (statements s true ev tail ρ (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt :: ss))
      (evalActionM elabCfg η (.letAct (cx.name x.text) init next)) := by
  rw [statements, Pipeline.SymEval.evalActionM_letAct]
  rcases agreement.casesOf with ⟨a,b⟩ | ⟨i,a,b⟩
  · simp [bindLocal,name,a,b,Pipeline.SymEval.bindA,Same]
  · simpa [bindLocal,name,a,b,Pipeline.SymEval.bindA] using rest i (env.extend src dst i)

/-- The indices are the remaining fuel at the block, not the size of
a branch list. Sibling alternatives use the same incoming environment. -/
inductive Body (id : Nat) (key : String) : Cx → TyEnv →
    Nat → Nat → List SStmt → SExpr → Prop
  | ret {cx : Cx} {Δ : TyEnv} {d k e t sp} (p : _root_.Surface.Path) (x : Ident) (label : x.text = key)
      (hit : cx.tyAtRec cx.unit sp = some (.def_ id)) (num : Number id cx key Δ d k e t) :
      Body id key cx Δ (d+1) (k+6) [] (.mk (.struct p [] [(x, some e)] none) sp)
  | require {cx : Cx} {Δ : TyEnv} {d k c t ss tail} (sp : Span) (test : Guard id cx key Δ d k c t)
      (rest : Body id key cx Δ d (k+1) ss tail) :
      Body id key cx Δ d (k+2) (.require c sp :: ss) tail
  /-- A strict, annotated Boolean local. Only its final read sees the
  new binding. Both the initializer and the suffix use the incoming context. -/
  | scopedGuard {cx : Cx} {Δ : TyEnv} {d k} {v : SExpr} {t ss tail} (sp : Span)
      {x y : Ident} {p pat stmt q useSp inner outer : Span} {ann : _root_.Surface.TypeExpr}
      (name : one ⟨[x],p⟩ = some x.text) (same : y.text = x.text)
      (label : typeName ann = some "Bool") (note : cx.letAnnotation ann v.sp = .ok .bool)
      (hit : cx.resAtRec cx.unit q = some (.local_ x.text))
      (init : Guard id cx key Δ (d+1) (k+2) v t)
      (rest : Body id key cx Δ (d+2) (k+6) ss tail) :
      Body id key cx Δ (d+2) (k+7) (.require (.mk (.block (.mk
          [.let_ (.mk (.path ⟨[x],p⟩) pat) (some ann) v stmt]
          (.mk (.path ⟨[y],q⟩) useSp) inner)) outer) sp :: ss) tail
  | bind {cx : Cx} {Δ : TyEnv} {d k v t ss tail} (x : Ident) (p pat stmt : Span)
      (name : one ⟨[x],p⟩ = some x.text) (src : x.text ≠ "self") (dst : cx.name x.text ≠ "self")
      (init : Number id cx key Δ d k v t)
      (rest : Body id key (cx.bind x.text) (Δ.extend (cx.name x.text) .int) d (k+1) ss tail) :
      Body id key cx Δ d (k+3) (.let_ (.mk (.path ⟨[x],p⟩) pat) none v stmt :: ss) tail
  | block {cx : Cx} {Δ : TyEnv} {d k ss tail} (sp outer : Span) (body : Body id key cx Δ d k ss tail) :
      Body id key cx Δ (d+1) (k+2) [] (.mk (.block (.mk ss tail sp)) outer)
  | any {cx : Cx} {Δ : TyEnv} {d k : Nat} (sp : Span) (alts : List SExpr)
      (arms : ∀ a ∈ alts, Body id key cx Δ d (k+1) [] a) :
      Body id key cx Δ (d+1) (k+3) [] (.mk (.any [] (.arms alts)) sp)

def execute (s : Schema) (d : Nat) (ρ : Locals) (ss : List SStmt) (e : SExpr) :=
  statements s true (value s true d) (fun ρ => action s true d ρ e) ρ ss

abbrev blockTr (Δ : TyEnv) (cx : Cx) (k : Nat) :=
  trBlockA k .empty Δ cx _ (Alg.act .empty .int) (Out.top .int)

abbrev stepTr (Δ : TyEnv) (cx : Cx) (k : Nat) :=
  trA k .empty Δ cx _ (Alg.act .empty .int) (Out.top .int)

def Preserves (s : Schema) (srcFuel trFuel : Nat) (Δ : TyEnv) (cx : Cx) (key : String)
    (ss : List SStmt) (e : SExpr) : Prop :=
  ∃ t : Ta .empty Δ .int, blockTr Δ cx trFuel ss e = .ok t ∧ ∀ {ρ η}, RelatedEnv key cx ρ η →
    Same key (execute s srcFuel ρ ss e) (evalActionM elabCfg η t.a)

theorem alternatives (alts : List SExpr)
    (arms : ∀ a ∈ alts, Preserves s d (k+1) Δ cx key [] a) :
    ∃ ts : List (Ta .empty Δ .int), alts.mapM (stepTr Δ cx k) = .ok ts ∧
      ∀ {ρ η}, RelatedEnv key cx ρ η →
      Same key (alts.foldr (fun a r => combine (action s true d ρ a) r) ([], false))
        (evalActionsM elabCfg η (Ta.branches ts).val) := by
  induction alts with
  | nil => exact ⟨[], rfl, fun _ => ⟨[],rfl,rfl,rfl⟩⟩
  | cons a rest ih =>
    obtain ⟨t, first, h⟩ := arms a (.head _)
    obtain ⟨ts, later, hs⟩ := ih (fun b mem => arms b (.tail _ mem))
    have front : stepTr Δ cx k a = .ok t := by
      unfold blockTr at first
      rw [trBlockA.eq_def] at first
      exact first
    refine ⟨t :: ts, ?_, fun {ρ η} env => ?_⟩
    · rw [List.mapM_cons, front, later]; rfl
    · exact (h env).append (hs env)

private def flagTerm (x : String) (t : Tm .empty Δ .bool) : Tm .empty Δ .bool :=
  Tm.letIn x t ⟨.var x,.var (by simp [TyEnv.extend])⟩

private theorem flagRead {q useSp} (x : String) (y : Ident)
    (hit : cx.resAtRec cx.unit q = some (.local_ x)) (plain : NamedLt.Plain cx.st) :
    tr (k+2) .empty (Δ.extend (cx.name x) .bool) (cx.bind x) (.mk (.path ⟨[y],q⟩) useSp) =
      .ok ⟨.bool,⟨.var (cx.name x),.var (by simp [TyEnv.extend])⟩⟩ := by
  have no : NamedLt.Plain (cx.bind x).st := plain
  have res : (cx.bind x).res q = .ok (.local_ x) := by
    change cx.res q = _
    rw [Cx.res,hit]; rfl
  have bound : (cx.bind x).locals.lookup x = some (cx.name x) := by
    simp [Cx.bind,Cx.bindVar]
  rw [tr,no.want]
  simp only [trPath,Bind.bind,Except.bind,res,bound]
  have found : Δ.extend (cx.name x) .bool (cx.name x) = some .bool := by simp [TyEnv.extend]
  unfold Tm.var
  split <;> rename_i he <;> rw [found] at he
  · cases he; rfl
  · contradiction

private theorem flagTr {x y : Ident} {p pat stmt q useSp inner outer : Span} {ann t} {v : SExpr}
    (note : cx.letAnnotation ann v.sp = .ok .bool)
    (hit : cx.resAtRec cx.unit q = some (.local_ x.text))
    (init : Guard id cx key Δ (d+1) (k+2) v t) (layout : Layout s id cx key) :
    trAt (k+6) .empty Δ cx .bool (.mk (.block (.mk
          [.let_ (.mk (.path ⟨[x],p⟩) pat) (some ann) v stmt]
          (.mk (.path ⟨[y],q⟩) useSp) inner)) outer) =
      .ok (flagTerm (cx.name x.text) t) := by
  have arg : trLetValue (k+3) .empty Δ cx (some ann) v = .ok ⟨.bool,t⟩ := by
    rw [trLetValue]
    simp [note,init.term layout] <;> rfl
  have tail : trBlock (k+3) .empty (Δ.extend (cx.name x.text) .bool) (cx.bind x.text)
      [] (.mk (.path ⟨[y],q⟩) useSp) =
      .ok ⟨.bool,⟨.var (cx.name x.text),.var (by simp [TyEnv.extend])⟩⟩ := by
    rw [trBlock.eq_def]
    exact flagRead x.text y hit layout.target.plain
  have body : tr (k+5) .empty Δ cx (.mk (.block (.mk
          [.let_ (.mk (.path ⟨[x],p⟩) pat) (some ann) v stmt]
          (.mk (.path ⟨[y],q⟩) useSp) inner)) outer) =
      .ok ⟨.bool,flagTerm (cx.name x.text) t⟩ := by
    rw [tr,layout.target.plain.want]
    change trBlock (k+4) .empty Δ cx _ _ = _
    rw [trBlock.eq_def]
    simp only [arg,Bind.bind,Except.bind,tail]
    rfl
  rw [trAt.eq_def]
  simp only [body] <;> rfl

private theorem flagEval {x y : Ident} {p pat stmt q useSp inner outer : Span}
    {ann : _root_.Surface.TypeExpr} {v : SExpr} {ρ : Locals}
    (name : one ⟨[x],p⟩ = some x.text) (same : y.text = x.text)
    (label : typeName ann = some "Bool") :
    value s true (d+2) ρ (some .bool) (.mk (.block (.mk
          [.let_ (.mk (.path ⟨[x],p⟩) pat) (some ann) v stmt]
          (.mk (.path ⟨[y],q⟩) useSp) inner)) outer) =
      value s true (d+1) ρ (some .bool) v := by
  have resolve : s.resolve true ann = some .bool := by rw [Schema.resolve,label]; rfl
  have declared : (some ann).mapM (s.resolve true) = some (some .bool) := by
    simp [Option.mapM,resolve]
  rw [value]
  simp only [pureBlock,List.foldlM_cons,List.foldlM_nil,bindLocal,name,declared,
    Option.bind_eq_bind,Option.bind_some,pure]
  cases value s true (d+1) ρ (some .bool) v <;> simp [value,lookup,same]

private theorem flagTarget (x : String) (t : Tm .empty Δ .bool) (η : ValEnv) :
    evalM elabCfg .empty η (flagTerm x t).e = evalM elabCfg .empty η t.e := by
  change evalM elabCfg .empty η (.letIn x t.e (.var x)) = _
  rw [Pipeline.SymEval.evalM_letIn]
  cases evalM elabCfg .empty η t.e <;>
    simp [Pipeline.SymEval.bindR,Pipeline.SymEval.evalM_var,ValEnv.extend,Pipeline.SymEval.ofOpt]

theorem Body.preserves {ss} (h : Body id key cx Δ d k ss e) (layout : Layout s id cx key) :
    Preserves s d k Δ cx key ss e := by
  induction h with
  | @ret cx Δ d k e t sp p x label hit num =>
    refine ⟨Ta.ret t, Witness.Action.return_field k p layout.target label hit
      (num.term layout), fun {ρ η} env => ?_⟩
    rcases (num.evaluate s env (some .int)).casesOf with ⟨v,w⟩ | ⟨i,v,w⟩
    · refine ⟨[], ?_⟩
      simp [execute, statements, action, value, buildRecord, layout.fields, List.lookup,
        label, v, Ta.ret, evalActionM, w]
    · refine ⟨[i], ?_⟩
      simp [execute, statements, action, value, buildRecord, layout.fields, List.lookup,
        label, v, Ta.ret, evalActionM, w, row]
  | @require cx Δ d k c t ss tail sp test _ ih =>
    obtain ⟨a, trRest, rest⟩ := ih layout
    refine ⟨Ta.req t a, ?_, fun {ρ η} env => ?_⟩
    · unfold blockTr at *
      rw [trBlockA.eq_def]
      simp only [test.translate layout, trRest]
      rfl
    · have g := test.evaluate s env
      unfold execute
      rw [statements, Ta.req, evalActionM]
      generalize value s true d ρ (some .bool) c = v at g ⊢
      generalize evalM elabCfg .empty η t.e = w at g ⊢
      cases g with
      | error => exact ⟨[],rfl,rfl,rfl⟩
      | ok b => cases b
                · exact ⟨[],rfl,rfl,rfl⟩
                · exact rest env
  | @scopedGuard cx Δ d k v t ss tail sp x y p pat stmt q useSp inner outer ann
      name same label note hit init _ ih =>
    obtain ⟨a,trRest,rest⟩ := ih layout
    refine ⟨Ta.req (flagTerm (cx.name x.text) t) a,?_,fun {ρ η} env => ?_⟩
    · unfold blockTr at *
      rw [trBlockA.eq_def]
      simp only [flagTr (x := x) (y := y) (p := p) (pat := pat) (stmt := stmt)
        (inner := inner) (outer := outer) (useSp := useSp) note hit init layout,trRest]
      rfl
    · have g := init.evaluate s env
      unfold execute
      rw [statements,Ta.req,evalActionM,flagEval name same label,flagTarget]
      generalize value s true (d+1) ρ (some .bool) v = u at g ⊢
      generalize evalM elabCfg .empty η t.e = w at g ⊢
      cases g with
      | error => exact ⟨[],rfl,rfl,rfl⟩
      | ok b => cases b
                · exact ⟨[],rfl,rfl,rfl⟩
                · exact rest env
  | @bind cx Δ d k v t ss tail x p pat stmt name src dst init _ ih =>
    have extended : Layout s id (cx.bind x.text) key :=
      ⟨layout.fields,⟨layout.target.plain,layout.target.slot⟩,layout.self⟩
    obtain ⟨a,built,rest⟩ := ih extended
    refine ⟨Ta.letAct (cx.name x.text) t a, ?_, fun {ρ η} env =>
      strictLet env name src dst (init.evaluate s env none) (fun _ ext => rest ext)⟩
    have value : trLetValue (k+1) .empty Δ cx none v = .ok ⟨.int,t⟩ := by
      rw [trLetValue.eq_def]; exact init.term layout
    unfold blockTr at *
    rw [trBlockA.eq_def]
    have ordinary : calledAction cx v = none := by cases init <;> rfl
    have run : trLet (k+2) .empty Δ cx _ (Alg.act .empty .int) (Out.top .int)
        (.let_ (.mk (.path ⟨[x],p⟩) pat) none v stmt :: ss) tail =
        .ok (Ta.letAct (cx.name x.text) t a) := by
      rw [trLet.eq_def]
      simp only [ordinary, value, Bind.bind, Except.bind]
      erw [built]
      rfl
    cases init <;> exact run
  | block _ _ _ ih =>
    obtain ⟨a, trBody, body⟩ := ih layout
    refine ⟨a, ?_, body⟩
    unfold blockTr
    rw [trBlockA.eq_def]
    simp only [trA.eq_def]
    exact trBody
  | any sp alts _ ih =>
    obtain ⟨ts, trArms, results⟩ := alternatives alts (fun a mem => ih a mem layout)
    refine ⟨Ta.any ts, ?_, results⟩
    unfold blockTr
    rw [trBlockA.eq_def]
    simp only [trA.eq_def, trAny.eq_def]
    unfold stepTr at trArms
    rw [trArms]
    rfl

end Pipeline.Surface.Tr.Fragment.Preservation
