import Pipeline.Surface.Tr.Preservation.MixedActuals

/-! # F0019 / #249, returning a helper parameter

A self method returns S { n: x }. The parameter may occur anywhere.
The source scan needs only formal names and checked actual values.
An error in an unused argument still aborts the entire call.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.ParamReturn
open _root_.Surface TypedTLA
open Pipeline.Surface.Tr.Fragment.Preservation.InlineResolution
open Pipeline.Surface.Tr.Fragment.Preservation.MixedActuals

/-- No target variable names or evaluation environment enter this scan.
When names repeat, a later binding replaces an earlier one. -/
def pick (n : Int) (x : String) : List MixedActuals.Arg → Option Val → Option Val
  | [], old => old
  | a :: xs, old =>
    match a.value.read n with
    | none => none
    | some i => pick n x xs (if x = a.formal.text then some (.int i) else old)

def result : Option Val → List Val × Bool
  | none => ([],true)
  | some v => ([v],false)

def mentions (x : String) (xs : List MixedActuals.Arg) : Prop :=
  x ∈ xs.map fun a => a.formal.text

theorem pick_independent (n : Int) (x : String) (xs : List MixedActuals.Arg)
    (mem : mentions x xs) (u v : Option Val) : pick n x xs u = pick n x xs v := by
  induction xs generalizing u v with
  | nil => simp [mentions] at mem
  | cons a xs ih =>
    rw [pick,pick]
    cases a.value.read n with
    | none => rfl
    | some i =>
      change pick n x xs (if x = a.formal.text then some (.int i) else u) =
        pick n x xs (if x = a.formal.text then some (.int i) else v)
      by_cases eq : x = a.formal.text
      · rw [ite_eq_left eq,ite_eq_left eq]
      · have found : x = a.formal.text ∨ mentions x xs := List.mem_cons.mp mem
        exact ih (found.resolve_left eq) _ _

def visible (s : MixedActuals.Scope) (x : String) : Prop :=
  s.callee.locals.lookup x = some (s.callee.name x) ∧
    s.env (s.callee.name x) = some .int

theorem visible_push (s : MixedActuals.Scope) (x : String) (a : MixedActuals.Arg)
    (prior : visible s x ∨ x = a.formal.text) : visible (s.push a) x := by
  change ((a.formal.text,s.callee.name a.formal.text) :: s.callee.locals).lookup x =
    some (s.callee.name x) ∧
    s.env.extend (s.callee.name a.formal.text) .int (s.callee.name x) = some .int
  by_cases eq : x = a.formal.text
  · simp [eq,TyEnv.extend]
  · obtain ⟨loc,ty⟩ := prior.resolve_right eq
    have apart : s.callee.name x ≠ s.callee.name a.formal.text :=
      fun h => eq ((String.append_right_inj (s.callee.fn ++ ".")).mp h)
    simp [List.lookup_cons,beq_eq_false_iff_ne.mpr eq,loc,TyEnv.extend,apart,ty]

theorem visible_after (s : MixedActuals.Scope) (n : Int) (state : Option ValEnv)
    (x : String) (xs : List MixedActuals.Arg) (seen : visible s x ∨ mentions x xs) :
    visible (advance s n state xs).1 x := by
  induction xs generalizing s state with
  | nil =>
    have no : ¬ mentions x [] := by simp [mentions]
    exact seen.resolve_right no
  | cons a xs ih =>
    rw [advance]
    apply ih (s.push a) (pushValue (s.key a) a.value n state)
    rcases seen with prior | mem
    · exact .inl (visible_push s x a (.inl prior))
    · have found : x = a.formal.text ∨ mentions x xs := List.mem_cons.mp mem
      rcases found with eq | later
      · exact .inl (visible_push s x a (.inr eq))
      · exact .inr later

def lookup (x : String) (pair : MixedActuals.Scope × Option ValEnv) : Option Val :=
  pair.2.bind fun ρ => ρ (pair.1.callee.name x)

theorem lookup_after (s : MixedActuals.Scope) (n : Int) (ρ : ValEnv)
    (x : String) (xs : List MixedActuals.Arg) :
    lookup x (advance s n (some ρ) xs) = pick n x xs (ρ (s.callee.name x)) := by
  induction xs generalizing s ρ with
  | nil => rfl
  | cons a xs ih =>
    rw [advance,pick]
    cases read : a.value.read n with
    | none =>
      have failed : pushValue (s.key a) a.value n (some ρ) = none := by
        simp [pushValue,read]
      rw [failed,lookup,failure_sticks] <;> rfl
    | some i =>
      have ok : pushValue (s.key a) a.value n (some ρ) =
          some (ρ.extend (s.key a) (.int i)) := by simp [pushValue,read]
      rw [ok,ih]
      change pick n x xs (ρ.extend (s.callee.name a.formal.text) (.int i) (s.callee.name x)) =
        pick n x xs (if x = a.formal.text then some (.int i) else ρ (s.callee.name x))
      by_cases eq : x = a.formal.text
      · simp [eq,ValEnv.extend]
      · have apart : s.callee.name x ≠ s.callee.name a.formal.text :=
          fun h => eq ((String.append_right_inj (s.callee.fn ++ ".")).mp h)
        rw [ValEnv.extend,ite_eq_right apart,ite_eq_right eq]

/-- Reads at the callee's instance and unit, before extending its locals. -/
structure Reads (cx : Cx) (id : Nat) (x : String) (pos lo hi : Nat) : Prop where
  layout : Witness.Action.Layout id cx
  localHit : cx.resAtRec cx.unit (Witness.ident x pos).span = some (.local_ x)
  recordTy : cx.tyAtRec cx.unit ⟨lo,hi⟩ = some (.def_ id)

variable {id pos lo hi : Nat} {x : String} {cfg : Cfg}

theorem reads_after (s : MixedActuals.Scope) (n : Int) (state : Option ValEnv)
    (xs : List MixedActuals.Arg) (reads : Reads s.callee id x pos lo hi) :
    Reads (advance s n state xs).1.callee id x pos lo hi := by
  induction xs generalizing s state with
  | nil => exact reads
  | cons a xs ih =>
    exact ih (s.push a) (pushValue (s.key a) a.value n state)
      ⟨⟨reads.layout.plain,reads.layout.slot⟩,reads.localHit,reads.recordTy⟩

/-- Use the actual path resolver and construct a typed local read at the
final scope. The variable name matters to evaluation. -/
theorem param_term (s : MixedActuals.Scope) (k : Nat) (reads : Reads s.callee id x pos lo hi)
    (found : visible s x) :
    ∃ t : Tm .empty s.env .int,
      tr (k+2) .empty s.env s.callee (Witness.ref x pos) = .ok ⟨.int,t⟩ ∧
      t.e = .var (s.callee.name x) := by
  let t : Tm .empty s.env .int := ⟨.var (s.callee.name x),.var found.2⟩
  have get : Tm.var (Φ := .empty) (Γ := s.env) (s.callee.name x) = .ok ⟨.int,t⟩ := by
    unfold Tm.var
    split <;> rename_i he <;> rw [found.2] at he
    · cases he
      rfl
    · contradiction
  have resolved : s.callee.res (Witness.ident x pos).span = .ok (.local_ x) := by
    rw [Cx.res,reads.localHit]
    rfl
  refine ⟨t,?_,rfl⟩
  rw [Witness.ref,tr,reads.layout.plain.want]
  simp only [Witness.path,trPath,Bind.bind,Except.bind,resolved,found.1]
  exact get

theorem body_result (cfg : Cfg) (s : MixedActuals.Scope) (state : Option ValEnv)
    (k : Nat) (reads : Reads s.callee id x pos lo hi) (found : visible s x) :
    outcome cfg state (body (k+1) s [] (Witness.ret lo hi (Witness.ref x pos))) =
      .ok (result (lookup x (s,state))) := by
  obtain ⟨t,hit,code⟩ := param_term s k reads found
  have ok : body (k+1) s [] (Witness.ret lo hi (Witness.ref x pos)) = .ok (Ta.ret t) :=
    Witness.Action.return_struct (k+2) (Witness.path "S" lo)
      (field := Witness.ident "n" (lo+4)) reads.layout rfl reads.recordTy hit
  rw [ok]
  cases state with
  | none => rfl
  | some ρ =>
    change (Except.ok (evalActionM cfg ρ (.ret t.e)) : E (List Val × Bool)) =
      .ok (result (ρ (s.callee.name x)))
    rw [code,evalActionM,evalM]
    cases ρ (s.callee.name x) <;> rfl

/-- Eliminate the body computation and any initial value at the qualified
key. The choice of return parameter is solely a source name. -/
theorem after_args (cfg : Cfg) (s : MixedActuals.Scope) (n : Int) (ρ : ValEnv)
    (xs : List MixedActuals.Arg) (k : Nat) (reads : Reads s.callee id x pos lo hi)
    (mem : mentions x xs) :
    let pair := advance s n (some ρ) xs
    outcome cfg pair.2 (body (k+1) pair.1 [] (Witness.ret lo hi (Witness.ref x pos))) =
      .ok (result (pick n x xs none)) := by
  intro pair
  have hit : lookup x (pair.1,pair.2) = pick n x xs none :=
    (lookup_after s n ρ x xs).trans (pick_independent n x xs mem _ none)
  rw [body_result cfg pair.1 pair.2 k (reads_after s n (some ρ) xs reads)
    (visible_after s n (some ρ) x xs (.inr mem)),hit]

theorem realized {Γ : TyEnv} {ρ : ValEnv} {r : List Val × Bool}
    (callResult : E (Ta .empty Γ .int)) (ok : outcome cfg (some ρ) callResult = .ok r) :
    ∃ a, callResult = .ok a ∧ evalActionM cfg ρ a.a = r := by
  cases callResult with
  | error msg => cases ok
  | ok a =>
    change (Except.ok (evalActionM cfg ρ a.a) : E (List Val × Bool)) = .ok r at ok
    exact ⟨a,rfl,Except.ok.inj ok⟩

/-- A method with no statements returning S { n: x } translates successfully.
The exact checked outcome uses only a scan of the source argument list.
No hypothesis about translating or running the method body is required. -/
theorem return_method (k : Nat) (n : Int) (xs : List MixedActuals.Arg) (name : Ident)
    (sp selfSpan : Span) {cx : Cx} {d : Target} {param outer}
    (layout : ChoiceBridge.Layout cx id) (mode : cfg.ints = .checked64)
    (slots : ∀ a ∈ xs, a.value.slots cx id)
    (decl : Definition cx d) (found : Found cx name.span d.key)
    (sig : cx.st.callables.get? d.key =
      some (.action (.def_ id :: (xs.map fun _ => .int)) (.def_ id)))
    (ordinary : (cx.st.fxOps.lookup d.key).isSome = false)
    (fresh : cx.active.contains d.key = false)
    (method : d.decl.selfParam = some param)
    (params : d.decl.params = xs.map MixedActuals.Arg.param)
    (block : d.decl.body = .mk [] (Witness.ret lo hi (Witness.ref x pos)) outer)
    (mem : mentions x xs)
    (localHit : (d.context cx).resAtRec d.unit (Witness.ident x pos).span = some (.local_ x))
    (recordTy : (d.context cx).tyAtRec d.unit ⟨lo,hi⟩ = some (.def_ id)) :
    ∃ a : ChoiceBridge.Step,
      trA (k+1+xs.length+7+3) .empty ChoiceBridge.env cx _ (Alg.act .empty .int) (Out.top .int)
        (.mk (.method (.mk .selfValue selfSpan) name (xs.map MixedActuals.Arg.actual)) sp) = .ok a ∧
      evalActionM cfg (Model.env (.int n)) a.a = result (pick n x xs none) := by
  let s : MixedActuals.Scope := ⟨ChoiceBridge.env,{ d.context cx with self := some "self" }⟩
  have reads : Reads s.callee id x pos lo hi :=
    ⟨⟨layout.plain,layout.slot⟩,localHit,recordTy⟩
  have route := mixed_method (k+1) n xs name sp selfSpan layout mode slots decl found sig
    ordinary fresh method params block
  exact realized _ (route.trans (after_args cfg s n (Model.env (.int n)) xs k reads mem))

private def arg (name : String) (v : MixedActuals.Value) : MixedActuals.Arg :=
  ⟨Witness.ident name 0,3,⟨0,6⟩,none,v⟩

/-- A later write to x changes the result. A later write to y cannot
change x, but an overflow in y still prevents any return. -/
theorem parameter_control :
    let a := arg "x" (.literal 2 ⟨10,11⟩)
    let b := arg "y" (.shift 20 1 ⟨29,30⟩ ⟨20,30⟩)
    let c := arg "x" (.literal 7 ⟨32,33⟩)
    result (pick 8 "x" [a,b] none) = ([.int 2],false) ∧
    result (pick 8 "y" [a,b] none) = ([.int 9],false) ∧
    result (pick 8 "x" [a,b,c] none) = ([.int 7],false) ∧
    result (pick 9223372036854775807 "x" [a,b] none) = ([],true) ∧
    result (pick 9223372036854775807 "x" [a] none) = ([.int 2],false) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Pipeline.Surface.Tr.Fragment.Preservation.ParamReturn
