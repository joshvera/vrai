import Pipeline.Surface.Tr.Preservation.InlineResolution

/-! # Experimental F0019 / #249, mixed helper arguments under earlier bindings

Every literal and offset reads its caller's slots. Every shift reads the
original receiver even after an arbitrary prefix of ordinary parameters.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.MixedActuals
open _root_.Surface TypedTLA
open Pipeline.Surface.Tr.Fragment.Preservation.InlineResolution

/-- Every key-qualified parameter has a dot, even with an empty key. -/
theorem name_separate (cx : Cx) (x : String) : "self" ≠ cx.name x := by
  intro eq
  have dot : '.' ∈ (cx.name x).toList := by
    simp [Cx.name,String.toList_append,show ".".toList = ['.'] by rfl]
  rw [← eq] at dot
  exact (by decide : '.' ∉ "self".toList) dot

inductive Value where
  | literal (i : Int) (p : Span)
  | shift (lo : Nat) (q : Int) (p a : Span)

def Value.source : Value → SExpr
  | .literal i p => ChoiceBridge.lit i p
  | .shift lo q p a => ChoiceBridge.plus lo q p a

def Value.slots (cx : Cx) (id : Nat) : Value → Prop
  | .literal _ p => ChoiceBridge.NumberAt cx p
  | .shift lo _ p _ => ChoiceBridge.AddSlots cx id lo p

def Value.term : Value → TypedTLA.Expr
  | .literal i _ => .intLit i
  | .shift _ q _ _ => .add (.var "self") (.intLit q)

def checked (i : Int) : Option Int := if inI64b i then some i else none

def Value.read (n : Int) : Value → Option Int
  | .literal i _ => checked i
  | .shift _ q _ _ => if inI64b q then checked (n+q) else none

variable {cx : Cx} {id : Nat} {Γ : TyEnv} {n : Int} {cfg : Cfg}

private theorem noBV {p} (hit : ChoiceBridge.NumberAt cx p) : bvAt cx p = none := by
  unfold ChoiceBridge.NumberAt at hit
  rw [bvAt,hit]
  rfl

/-- The projection proof works in any environment retaining the state slot.
Earlier parameters need no freshness or distinctness hypothesis. -/
theorem translate_value (v : Value) (k : Nat) (layout : ChoiceBridge.Layout cx id)
    (bound : Γ "self" = some .int) (slots : v.slots cx id) :
    ∃ t : Tm .empty Γ .int, trDest (k+8) .empty Γ cx .int .int v.source = .ok t ∧
      t.e = v.term := by
  cases v with
  | literal i p =>
    change ChoiceBridge.NumberAt cx p at slots
    change ∃ t : Tm .empty Γ .int, trDest (k+8) .empty Γ cx .int .int (ChoiceBridge.lit i p) = .ok t ∧
      t.e = .intLit i
    exact ⟨Tm.intLit i,Capture.field_value (k+6)
      (Witness.Action.literal (k+5) i layout.plain slots),rfl⟩
  | shift lo q p a =>
    change ChoiceBridge.AddSlots cx id lo p at slots
    let self : Tm .empty Γ .int := ⟨.var "self",.var bound⟩
    have lookup : Tm.var (Φ := .empty) (Γ := Γ) "self" = .ok ⟨.int,self⟩ := by
      unfold Tm.var
      split <;> rename_i he <;> rw [bound] at he
      · cases he
        rfl
      · contradiction
    have get : tr (k+1) .empty Γ cx (.mk .selfValue ⟨lo,lo+4⟩) = .ok ⟨.int,self⟩ := by
      rw [tr,layout.plain.want]
      simp only [layout.receiver]
      exact lookup
    have field : tr (k+3) .empty Γ cx (Witness.field lo) = .ok ⟨.int,self⟩ :=
      Witness.Action.projection (k+1) _ (field := Witness.ident "n" (lo+5))
        layout.toLayout rfl slots.base get
    have l : bvAt cx (Witness.field lo).sp = none := noBV slots.proj
    have r : bvAt cx (ChoiceBridge.lit q p).sp = none := noBV slots.rhs
    have left : trAt (k+4) .empty Γ cx .int (Witness.field lo) = .ok self := Capture.at_int (k+3) field
    have right : trAt (k+4) .empty Γ cx .int (ChoiceBridge.lit q p) = .ok (Tm.intLit q) :=
      Capture.at_int (k+3) (Witness.Action.literal (k+2) q layout.plain slots.rhs)
    refine ⟨Tm.add self (Tm.intLit q),Capture.field_value (k+6) ?_,rfl⟩
    change tr (k+6) .empty Γ cx (ChoiceBridge.plus lo q p a) = _
    rw [ChoiceBridge.plus,tr,layout.plain.want]
    change trBinary (k+5) .empty Γ cx .add (Witness.field lo) (ChoiceBridge.lit q p) = _
    rw [trBinary]
    simp only [l,r,left,right]
    rfl

theorem evaluate_value (v : Value) (mode : cfg.ints = .checked64) {ρ : ValEnv}
    (bound : ρ "self" = some (.int n)) :
    evalM cfg .empty ρ v.term =
      match v.read n with
      | none => .err
      | some i => .ok (.int i) := by
  cases v with
  | literal i p =>
    cases fit : inI64b i <;> simp [Value.term,Value.read,checked,evalM,mode,IntMode.chk,fit]
  | shift lo q p a =>
    cases fit : inI64b q
    · simp [Value.term,Value.read,evalM,mode,IntMode.chk,bound,fit]
    · cases sum : inI64b (n+q) <;>
        simp [Value.term,Value.read,checked,evalM,mode,IntMode.chk,bound,fit,sum]

structure Arg where
  formal : Ident
  typePos : Nat
  span : Span
  label : Option Ident
  value : Value

def Arg.param (a : Arg) : _root_.Surface.Param :=
  .mk a.formal (Witness.ty "Int" a.typePos) a.span

def Arg.actual (a : Arg) : SArg := .mk a.label a.value.source

structure Scope where
  env : TyEnv
  callee : Cx

def Scope.key (s : Scope) (a : Arg) := s.callee.name a.formal.text

def Scope.push (s : Scope) (a : Arg) : Scope :=
  ⟨s.env.extend (s.key a) .int,s.callee.bind a.formal.text⟩

theorem Scope.retains (s : Scope) (a : Arg) (bound : s.env "self" = some .int) :
    (s.push a).env "self" = some .int := by
  change (if "self" = s.callee.name a.formal.text then some TypedTLA.Ty.int else s.env "self") = some .int
  rw [ite_eq_right (name_separate _ _)]
  exact bound

/-- none means a runtime argument error. Translation still has to check
the rest of the helper, so a static error can never be hidden by none. -/
def pushValue (x : String) (v : Value) (n : Int) (state : Option ValEnv) : Option ValEnv :=
  state.bind fun ρ => (v.read n).map fun i => ρ.extend x (.int i)

def Keeps (n : Int) (state : Option ValEnv) : Prop :=
  ∀ ρ, state = some ρ → ρ "self" = some (.int n)

theorem keeps_push (s : Scope) (a : Arg) {state : Option ValEnv} (h : Keeps n state) :
    Keeps n (pushValue (s.key a) a.value n state) := by
  intro ρ eq
  cases state with
  | none => cases eq
  | some prior =>
    have keep := h prior rfl
    unfold pushValue at eq
    cases read : a.value.read n with
    | none => simp [read] at eq
    | some i =>
      have same : prior.extend (s.key a) (.int i) = ρ := by simpa [read] using eq
      rw [← same,ValEnv.extend,Scope.key,ite_eq_right (name_separate _ _)]
      exact keep

def advance (s : Scope) (n : Int) (state : Option ValEnv) : List Arg → Scope × Option ValEnv
  | [] => (s,state)
  | a :: xs => advance (s.push a) n (pushValue (s.key a) a.value n state) xs

theorem failure_sticks (s : Scope) (n : Int) (xs : List Arg) :
    (advance s n none xs).2 = none := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => exact ih (s.push a)

def outcome (cfg : Cfg) (state : Option ValEnv) {Γ : TyEnv} :
    E (Ta .empty Γ .int) → E (List Val × Bool)
  | .error msg => .error msg
  | .ok a => .ok (match state with
      | none => ([],true)
      | some ρ => evalActionM cfg ρ a.a)

private theorem prepend (mode : cfg.ints = .checked64) (x : String) (v : Value)
    (t : Tm .empty Γ .int) (code : t.e = v.term) {state : Option ValEnv} (ok : Keeps n state)
    (rest : E (Ta .empty (Γ.extend x .int) .int)) :
    outcome cfg state (Γ := Γ) (do return Ta.letAct x t (← rest)) =
      outcome cfg (pushValue x v n state) rest := by
  cases rest with
  | error => rfl
  | ok a =>
    cases state with
    | none => rfl
    | some ρ =>
      change (Except.ok (evalActionM cfg ρ (.letAct x t.e a.a)) : E (List Val × Bool)) = _
      rw [evalActionM,code,evaluate_value v mode (ok ρ rfl)]
      unfold pushValue
      cases v.read n <;> rfl

def call (k : Nat) (caller : Cx) (s : Scope) (xs : List Arg) (ss : List SStmt)
    (tail : SExpr) : E (Ta .empty s.env .int) :=
  bindParamsA (k + xs.length + 8) .empty s.env caller s.callee _ (Alg.act .empty .int)
    (xs.map Arg.param) (xs.map fun _ => .int) (xs.map fun _ => .int)
    (xs.map Arg.actual) (Out.top .int) ss tail

def body (k : Nat) (s : Scope) (ss : List SStmt) (tail : SExpr) : E (Ta .empty s.env .int) :=
  trBlockA (k+7) .empty s.env s.callee _ (Alg.act .empty .int) (Out.top .int) ss tail

/-- Positional binding under an arbitrary caller environment that retains self.
Each argument uses the caller's type reads. The callee receives each binding
in turn. The result keeps both translation errors and the ordered observation. -/
theorem bind_mixed (k : Nat) (s : Scope) (state : Option ValEnv) (xs : List Arg)
    (ss : List SStmt) (tail : SExpr) (layout : ChoiceBridge.Layout cx id)
    (mode : cfg.ints = .checked64) (bound : s.env "self" = some .int) (ok : Keeps n state)
    (slots : ∀ a ∈ xs, a.value.slots cx id) :
    outcome cfg state (call k cx s xs ss tail) =
      outcome cfg (advance s n state xs).2 (body k (advance s n state xs).1 ss tail) := by
  induction xs generalizing s state with
  | nil =>
    change outcome cfg state (bindParamsA (k+7+1) .empty s.env cx s.callee _
      (Alg.act .empty .int) [] [] [] [] (Out.top .int) ss tail) = _
    rw [bindParamsA.eq_def] <;> rfl
  | cons a xs ih =>
    obtain ⟨t,hit,code⟩ := translate_value a.value (k+xs.length) layout bound (slots a (.head _))
    change outcome cfg state (bindParamsA (k+xs.length+8+1) .empty s.env cx s.callee _
      (Alg.act .empty .int) (a.param :: xs.map Arg.param) (.int :: (xs.map fun _ => .int))
      (.int :: (xs.map fun _ => .int)) (a.actual :: xs.map Arg.actual) (Out.top .int) ss tail) = _
    rw [bindParamsA.eq_def]
    change outcome cfg state (Γ := s.env) (do
      let v ← trDest (k+xs.length+8) .empty s.env cx .int .int a.value.source
      return Ta.letAct (s.key a) v (← call k cx (s.push a) xs ss tail)) = _
    rw [hit]
    exact (prepend mode (s.key a) a.value t code ok (call k cx (s.push a) xs ss tail)).trans
      (ih (s.push a) _ (s.retains a bound) (keeps_push s a ok) (fun b h => slots b (.tail _ h)))

theorem int_layouts (cx : Cx) (xs : List Arg) :
    Layouts cx (xs.map fun _ => .int) (xs.map fun _ => .int) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih => exact .cons rfl ih

/-- From the actual method expression to the body at the realized argument
environment. The declaration, spans and signature constrain the inputs.
Neither successful body translation nor agreement of outputs is a premise. -/
theorem mixed_method (k : Nat) (n : Int) (xs : List Arg) (name : Ident)
    (sp selfSpan : Span) {d : Target} {param ss tail outer}
    (layout : ChoiceBridge.Layout cx id) (mode : cfg.ints = .checked64)
    (slots : ∀ a ∈ xs, a.value.slots cx id)
    (decl : Definition cx d) (found : Found cx name.span d.key)
    (sig : cx.st.callables.get? d.key =
      some (.action (.def_ id :: (xs.map fun _ => .int)) (.def_ id)))
    (ordinary : (cx.st.fxOps.lookup d.key).isSome = false)
    (fresh : cx.active.contains d.key = false)
    (method : d.decl.selfParam = some param) (params : d.decl.params = xs.map Arg.param)
    (block : d.decl.body = .mk ss tail outer) :
    let s : Scope := ⟨ChoiceBridge.env,{ d.context cx with self := some "self" }⟩
    let state := some (Model.env (.int n))
    let pair := advance s n state xs
    outcome cfg state (trA (k+xs.length+7+3) .empty ChoiceBridge.env cx _
      (Alg.act .empty .int) (Out.top .int)
      (.mk (.method (.mk .selfValue selfSpan) name (xs.map Arg.actual)) sp)) =
        outcome cfg pair.2 (body k pair.1 ss tail) := by
  intro s state pair
  have owner : Front.lay cx.st Front.layDepth (.def_ id) = some .int :=
    Witness.Action.lay_field layout.plain.clear layout.slot (Front.layDepth - 3)
  have ready : Ready cx d (.def_ id :: (xs.map fun _ => .int))
      (.int :: (xs.map fun _ => .int)) (.def_ id) .int :=
    ⟨decl,sig,ordinary,fresh,.cons owner (int_layouts cx xs),owner,rfl⟩
  have keep : Keeps n state := by
    intro ρ eq
    change some (Model.env (.int n)) = some ρ at eq
    cases eq
    rfl
  have route := self_call (k+xs.length+7) ChoiceBridge.env (Alg.act .empty .int)
    (Out.top .int) (xs.map Arg.actual) name sp selfSpan ready found method block
      (layout.plain.want selfSpan) layout.receiver rfl
  rw [params] at route
  rw [route]
  exact bind_mixed k s state xs ss tail layout mode rfl keep slots

/-- Reading self after a literal argument must use n, not that literal.
Swapping the reads changes the observation, and the second read can fail. -/
theorem order_control :
    let run := fun (n : Int) (a b : Value) => evalActionM elabCfg (Model.env (.int n))
      (.letAct "h.x" a.term (.letAct "h.y" b.term
        (.any [.ret (.var "h.x"),.ret (.var "h.y"),.ret (.var "h.x")])))
    let x := Value.literal 2 ⟨1,2⟩
    let y := Value.shift 4 1 ⟨13,14⟩ ⟨4,14⟩
    run 8 x y = ([.int 2,.int 9,.int 2],false) ∧
    run 8 y x = ([.int 9,.int 2,.int 9],false) ∧
    run 9223372036854775807 x y = ([],true) := by
  exact ⟨rfl,rfl,rfl⟩

end Pipeline.Surface.Tr.Fragment.Preservation.MixedActuals
