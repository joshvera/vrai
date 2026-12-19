import Pipeline.Surface.Tr.Preservation.ParamReturn
import Pipeline.Surface.Tr.Preservation.PrefixSelection
import Pipeline.Surface.Tr.Preservation.BodyBuilder
import Pipeline.Surface.Tr.Preservation.BodyBudget

/-! Experimental F0019, #249. Source calls at resolved sites.

The current fragment evaluator has no call case. Supply the source declaration
at each call site independently of the translator. Actuals read the caller,
and a fresh activation runs the existing statement and action evaluator.
The correspondence premise checks resolution and the actual declaration.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Composition
open _root_.Surface TypedTLA InlineResolution MixedActuals

abbrev Definitions := Span → Option SFn

/-- The caller stays fixed while positional parameters accumulate. -/
def bindArgs (s : Schema) (caller : Locals) :
    List _root_.Surface.Param → List SArg → Locals → Option Locals
  | [], [], ρ => some ρ
  | .mk x _ _ :: ps, .mk _ e :: es, ρ => do
    let .scalar (.int i) ← value s true 16 caller (some .int) e | none
    bindArgs s caller ps es ((x.text,.scalar (.int i)) :: ρ)
  | _, _, _ => none

def invoke (s : Schema) (defs : Definitions) (n : Int) (method : Bool)
    (site : Span) (args : List SArg) : Raw :=
  let caller := receiver "n" n
  match defs site with
  | none => ([],true)
  | some f =>
    let .mk ss tail _ := f.body
    match bindArgs s caller f.params args (if method then caller else []) with
    | none => ([],true)
    | some ρ => statements s method (value s method 16) (fun σ => action s method 16 σ tail) ρ ss

/-- Depth bounds choice descent. A helper starts its own source block at depth 16. -/
def expand (s : Schema) (defs : Definitions) (n : Int) : Nat → SExpr → Raw
  | 0, _ => ([],true)
  | d+1, .mk (.any [] (.arms es)) _ =>
    es.foldr (fun e rest => combine (expand s defs n d e) rest) ([],false)
  | _+1, .mk (.method (.mk .selfValue _) name args) _ => invoke s defs n true name.span args
  | _+1, .mk (.call (.mk (.path path) _) args) _ => invoke s defs n false path.span args
  | _+1, e => action s true 16 (receiver "n" n) e

variable {s : Schema} {defs : Definitions} {cx : Cx} {id : Nat}

theorem actual (v : MixedActuals.Value) (s : Schema) (n : Int) :
    value s true 16 (receiver "n" n) (some .int) v.source =
      (v.read n).map (fun i => .scalar (.int i)) := by
  cases v with
  | literal i =>
    change Preservation.checked i = (MixedActuals.checked i).map _
    unfold Preservation.checked MixedActuals.checked
    rw [show inI64b i = i64 i from rfl]
    cases i64 i <;> rfl
  | shift lo q p a =>
    change (do
      let .scalar b ← value s true 15 (receiver "n" n) none (Witness.field lo) | none
      let .scalar c ← value s true 15 (receiver "n" n) (some (Value.scalar b).sort) (ChoiceBridge.lit q p) | none
      applyBinary .add b c) = _
    have flag : inI64b q = i64 q := rfl
    have sum : inI64b (n+q) = i64 (n+q) := rfl
    simp only [Witness.field,Witness.ident,ChoiceBridge.lit,value,receiver,row,List.lookup_cons,beq_self_eq_true,
      Option.bind_eq_bind,Option.bind_some,pure,applyBinary,Preservation.checked,
      MixedActuals.Value.read,MixedActuals.checked,flag,sum]
    cases i64 q <;> simp

def scopeAfter (start : Scope) (xs : List MixedActuals.Arg) :=
  xs.foldl Scope.push start

theorem static_scope (start : Scope) (xs : List MixedActuals.Arg) (n : Int) (state) :
    (advance start n state xs).1 = scopeAfter start xs := by
  induction xs generalizing start state with
  | nil => rfl
  | cons a xs ih => rw [advance]; exact ih _ _

/-- Even an unused argument failure stops entry into the helper. -/
theorem bindings (s : Schema) (n : Int) (xs : List MixedActuals.Arg)
    (start : Scope) {ρ η} (env : RelatedEnv "n" start.callee ρ η)
    (names : ∀ a ∈ xs, a.formal.text ≠ "self") :
    match bindArgs s (receiver "n" n) (xs.map Arg.param) (xs.map Arg.actual) ρ,
        (advance start n (some η) xs).2 with
    | none, none => True
    | some σ, some ζ => RelatedEnv "n" (scopeAfter start xs).callee σ ζ
    | _, _ => False := by
  induction xs generalizing start ρ η with
  | nil => exact env
  | cons a xs ih =>
    simp only [List.map_cons,Arg.param,Arg.actual,bindArgs,actual,advance,pushValue,
      Option.bind_eq_bind,Option.bind_some]
    cases read : a.value.read n with
    | none => simp [failure_sticks]
    | some i =>
      exact ih (start.push a) (env.extend (names a (.head _)) (name_separate _ _).symm i)
        (fun b mem => names b (.tail _ mem))

def initialScope (cx : Cx) (d : Target) : Scope :=
  ⟨Γ,{ d.context cx with self := some "self" }⟩

theorem scope_layout (d : Target) (xs : List MixedActuals.Arg)
    (layout : ChoiceBridge.Layout cx id) (fields : s.fields = [("n",.int)]) (owner : s.state = "S") :
    Layout s id (scopeAfter (initialScope cx d) xs).callee "n" := by
  have keep (start : Scope) (ok : Layout s id start.callee "n") :
      Layout s id (scopeAfter start xs).callee "n" := by
    induction xs generalizing start with
    | nil => exact ok
    | cons a xs ih => exact ih (start.push a) ⟨ok.fields,⟨ok.target.plain,ok.target.slot⟩,ok.self⟩
  refine keep _ ⟨fields,⟨layout.plain,?_⟩,rfl⟩
  rw [owner]
  exact layout.slot

/-- All lookup and arity facts refer to the same declaration as the source call. -/
structure Resolved (cx : Cx) (id : Nat) (defs : Definitions) (site : Span)
    (d : Target) (xs : List MixedActuals.Arg) : Prop where
  source : defs site = some d.decl
  decl : Definition cx d
  found : Found cx site d.key
  ordinary : (cx.st.fxOps.lookup d.key).isSome = false
  fresh : cx.active.contains d.key = false
  params : d.decl.params = xs.map Arg.param
  slots : ∀ a ∈ xs, a.value.slots cx id
  names : ∀ a ∈ xs, a.formal.text ≠ "self"

/-- The same translated step must work at every input, including overflowing ones. -/
def Agrees (s : Schema) (defs : Definitions) (cx : Cx) (depth fuel : Nat) (e : SExpr) :=
  ∃ t, stepTr Γ cx fuel e = .ok t ∧ ∀ n,
    Same "n" (expand s defs n depth e) (evalActionM elabCfg (targetEnv n) t.a)

def Leaf (s : Schema) (defs : Definitions) (cx : Cx) (b : Nat) (e : SExpr) : Prop :=
  ∀ d k, b ≤ k → Agrees s defs cx (d+1) k e

theorem uniform {e : SExpr} {depth fuel}
    (all : ∀ n, ∃ out,
      outcome elabCfg (some (targetEnv n)) (stepTr Γ cx fuel e) = .ok out ∧
      Same "n" (expand s defs n depth e) out) :
    Agrees s defs cx depth fuel e := by
  obtain ⟨_,ok,_⟩ := all 0
  obtain ⟨a,built,_⟩ := ParamReturn.realized _ ok
  refine ⟨a,built,fun n => ?_⟩
  obtain ⟨out,hit,eq⟩ := all n
  rw [built] at hit
  rw [← Except.ok.inj hit] at eq
  exact eq

variable {d : Target} {xs : List MixedActuals.Arg} {ss : List SStmt} {tail : SExpr} {outer : Span}

def methodAt (name : Ident) (selfSpan sp : Span) (xs : List MixedActuals.Arg) : SExpr :=
  .mk (.method (.mk .selfValue selfSpan) name (xs.map Arg.actual)) sp

/-- One composition handles every body certified by the builder, including
guards, shadowing, computed returns and choices. Argument failure is strict. -/
theorem method (name : Ident) (selfSpan sp : Span) {k b : Nat} {param}
    (layout : ChoiceBridge.Layout cx id) (fields : s.fields = [("n",.int)]) (owner : s.state = "S")
    (site : Resolved cx id defs name.span d xs)
    (sig : cx.st.callables.get? d.key =
      some (.action (.def_ id :: xs.map fun _ => .int) (.def_ id)))
    (self : d.decl.selfParam = some param) (block : d.decl.body = .mk ss tail outer)
    (built : let z := scopeAfter (initialScope cx d) xs
             (Builder.build id "n" z.callee z.env 16 (k+7) ss tail).isSome = true)
    (budget : k+xs.length+7+3 ≤ b) :
    Leaf s defs cx b (methodAt name selfSpan sp xs) := by
  intro depth fuel enough
  obtain ⟨pad,rfl⟩ : ∃ i, fuel = i+k+xs.length+7+3 :=
    ⟨fuel-(k+xs.length+7+3),by omega⟩
  have cert := Builder.sound built
  have padded := Builder.complete (cert.recombine 0 pad cert)
  rw [← Nat.add_assoc pad k 7] at padded
  let start := initialScope cx d
  obtain ⟨t,hit,same⟩ := Builder.preserves padded (scope_layout d xs layout fields owner)
  apply uniform
  intro n
  have env : RelatedEnv "n" start.callee (receiver "n" n) (targetEnv n) :=
    ⟨⟨n,rfl,rfl⟩,fun _ hit => by cases hit⟩
  have args := bindings s n xs start env site.names
  have route := mixed_method (cfg := elabCfg) (pad+k) n xs name sp selfSpan layout rfl
    site.slots site.decl site.found sig site.ordinary site.fresh self site.params block
  change outcome elabCfg (some (targetEnv n))
      (stepTr Γ cx _ (methodAt name selfSpan sp xs)) =
    outcome elabCfg (advance start n (some (targetEnv n)) xs).2
      (body (pad+k) (advance start n (some (targetEnv n)) xs).1 ss tail) at route
  rw [static_scope] at route
  unfold body at route
  unfold blockTr at hit
  rw [hit] at route
  rw [route]
  simp only [methodAt,expand,invoke,site.source,block,site.params,↓reduceIte]
  cases src : bindArgs s (receiver "n" n) (xs.map Arg.param) (xs.map Arg.actual) (receiver "n" n) <;>
    cases dst : (advance start n (some (targetEnv n)) xs).2 <;>
    rw [src,dst] at args
  · exact ⟨_,rfl,[],rfl,rfl,rfl⟩
  · contradiction
  · contradiction
  · exact ⟨_,rfl,same args⟩

/-- A source parameter lookup after strict evaluation of all positional arguments. -/
theorem picked (s : Schema) (n : Int) (x : String) (xs : List MixedActuals.Arg)
    (ρ : Locals) (prior : Option Val)
    (seen : ParamReturn.mentions x xs ∨
      ∃ i, ρ.lookup x = some (.scalar (.int i)) ∧ prior = some (.int i)) :
    match bindArgs s (receiver "n" n) (xs.map Arg.param) (xs.map Arg.actual) ρ with
    | none => ParamReturn.pick n x xs prior = none
    | some σ => ∃ i, σ.lookup x = some (.scalar (.int i)) ∧
        ParamReturn.pick n x xs prior = some (.int i) := by
  induction xs generalizing ρ prior with
  | nil => exact seen.resolve_left (by simp [ParamReturn.mentions])
  | cons a xs ih =>
    simp only [List.map_cons,Arg.param,Arg.actual,bindArgs,actual,ParamReturn.pick]
    cases a.value.read n with
    | none => rfl
    | some i =>
      apply ih
      by_cases eq : x = a.formal.text
      · exact .inr ⟨i,by simp [eq],by simp [eq]⟩
      rcases seen with m | ⟨j,h,rfl⟩
      · exact .inl (List.mem_cons.mp m |>.resolve_left eq)
      · exact .inr ⟨j,by simp [List.lookup_cons,beq_eq_false_iff_ne.mpr eq,h],by simp [eq]⟩

def freeAt (path : _root_.Surface.Path) (atFn sp : Span) (xs : List MixedActuals.Arg) : SExpr :=
  .mk (.call (.mk (.path path) atFn) (xs.map Arg.actual)) sp

private theorem source_return (s : Schema) (fields : s.fields = [("n",.int)])
    (ρ : Locals) (x : String) (i : Int) (lo hi pos : Nat)
    (hit : ρ.lookup x = some (.scalar (.int i))) :
    action s false 16 ρ (Witness.ret lo hi (Witness.ref x pos)) = ([row "n" i],false) := by
  have get : value s false 15 ρ (some .int) (Witness.ref x pos) = some (.scalar (.int i)) := by
    simp [value,Witness.ref,Witness.path,Witness.ident,lookup,hit]
  have recd : value s false 16 ρ (some .state) (Witness.ret lo hi (Witness.ref x pos)) =
      some (.state (row "n" i)) := by
    rw [Witness.ret,value]
    simp [buildRecord,fields,Witness.ident,get,row]
  change (match value s false 16 ρ (some .state) (Witness.ret lo hi (Witness.ref x pos)) with
    | some (.state r) => ([r], false)
    | _ => ([],true)) = _
  rw [recd]

/-- A free action returning a parameter. Only the actuals may read the receiver. -/
theorem free (path : _root_.Surface.Path) (atFn sp : Span) {b : Nat}
    {lo hi pos : Nat} {x : String}
    (layout : ChoiceBridge.Layout cx id) (fields : s.fields = [("n",.int)])
    (site : Resolved cx id defs path.span d xs)
    (sig : cx.st.callables.get? d.key = some (.action (xs.map fun _ => .int) (.def_ id)))
    (noSelf : d.decl.selfParam = none)
    (block : d.decl.body = .mk [] (Witness.ret lo hi (Witness.ref x pos)) outer)
    (mem : ParamReturn.mentions x xs)
    (localHit : (d.context cx).resAtRec d.unit (Witness.ident x pos).span = some (.local_ x))
    (recordTy : (d.context cx).tyAtRec d.unit ⟨lo,hi⟩ = some (.def_ id))
    (budget : xs.length + 11 ≤ b) :
    Leaf s defs cx b (freeAt path atFn sp xs) := by
  intro depth fuel enough
  obtain ⟨k,rfl⟩ : ∃ i, fuel = i+1+xs.length+8+2 := ⟨fuel-(xs.length+11),by omega⟩
  let start : Scope := ⟨Γ,d.context cx⟩
  have ready : Ready cx d (xs.map fun _ => .int) (xs.map fun _ => .int) (.def_ id) .int :=
    ⟨site.decl,sig,site.ordinary,site.fresh,int_layouts cx xs,
      Witness.Action.lay_field layout.plain.clear layout.slot (Front.layDepth - 3),rfl⟩
  have route := free_call (site := .direct path atFn) (k+1+xs.length+8) Γ (Alg.act .empty .int)
    (Out.top .int) (xs.map Arg.actual) sp ready site.found rfl noSelf block
  rw [site.params] at route
  have reads : ParamReturn.Reads start.callee id x pos lo hi :=
    ⟨⟨layout.plain,layout.slot⟩,localHit,recordTy⟩
  apply uniform
  intro n
  have keep : Keeps n (some (targetEnv n)) := by rintro _ h; cases h; rfl
  have bind := bind_mixed (cfg := elabCfg) (k+1) start _ xs [] (Witness.ret lo hi (Witness.ref x pos))
    layout rfl rfl keep site.slots
  refine ⟨ParamReturn.result (ParamReturn.pick n x xs none),?_,?_⟩
  · exact (congrArg (outcome elabCfg (some (targetEnv n))) route).trans
      (bind.trans (ParamReturn.after_args elabCfg start n (targetEnv n) xs k reads mem))
  · have args := picked s n x xs [] none (.inl mem)
    simp only [freeAt,expand,invoke,site.source,site.params,block,Bool.false_eq_true,↓reduceIte]
    cases h : bindArgs s (receiver "n" n) (xs.map Arg.param) (xs.map Arg.actual) [] <;>
      rw [h] at args
    · rw [show ParamReturn.pick n x xs none = none from args]
      exact ⟨[],rfl,rfl,rfl⟩
    · obtain ⟨i,hit,out⟩ := args
      rw [out]
      change Same "n" (action s false 16 _ (Witness.ret lo hi (Witness.ref x pos))) _
      rw [source_return s fields _ _ i _ _ _ hit]
      exact ⟨[i],rfl,rfl,rfl⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Composition
