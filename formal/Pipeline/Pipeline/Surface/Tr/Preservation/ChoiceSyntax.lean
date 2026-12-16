import Pipeline.Surface.Tr.Preservation.PrefixSyntax

/-!
# Experimental #249, recognizing bounded choice trees

Reconstruct Supported evidence from the parsed expressions. The scan
checks canonical return shapes and records room obligations. Validity
still supplies placement, source inference and size bounds.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
open _root_.Surface LocalTail

local instance : DecidableEq Span
  | ⟨a,b⟩, ⟨c,d⟩ => decidable_of_iff (a = c ∧ b = d) (by simp)

local instance : DecidableEq Ident
  | ⟨a,b⟩, ⟨c,d⟩ => decidable_of_iff (a = c ∧ b = d) (by simp)

local instance : DecidableEq _root_.Surface.Path
  | ⟨a,b⟩, ⟨c,d⟩ => decidable_of_iff (a = c ∧ b = d) (by simp)

local instance (z : String) : Decidable (LocalName z) := by
  unfold LocalName
  infer_instance

private inductive ReturnForm (e : SExpr) where
  | read (z : String) (pos : Nat) (ok : LocalName z) (eq : e = readName z pos)
  | literal (pos : Nat) (n : Int) (eq : e = result pos n)

private def returnForm : (e : SExpr) → Option (ReturnForm e)
  | .mk (.struct p [] [(i,some (.mk (.path ⟨[⟨z,idSpan⟩],pathSpan⟩) sp))] none) ⟨lo,hi⟩ =>
    if ok : LocalName z then
      if h : p = Witness.path "S" lo ∧ i = Witness.ident "n" (lo+4) ∧ hi = nameEnd z lo ∧
          idSpan = nameSpan z lo ∧ pathSpan = nameSpan z lo ∧ sp = nameSpan z lo then
        some (.read z lo ok (by rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩; rfl))
      else none
    else none
  | .mk (.struct p [] [(i,some (.mk (.int n) sp))] none) ⟨lo,hi⟩ =>
    if h : p = Witness.path "S" lo ∧ i = Witness.ident "n" (lo+4) ∧ hi = lo+10 ∧
        sp = ⟨lo+7,lo+8⟩ then
      some (.literal lo n (by rcases h with ⟨rfl,rfl,rfl,rfl⟩; rfl))
    else none
  | _ => none

private structure ChoicePlan (legacy : Bool) (env : Env) (d : Nat) (es : List SExpr) where
  writes : Writes
  room : Prop
  sound : ∀ s, Supported s legacy env d es writes room

private def directReturn {legacy env d e es} (head : ReturnForm e)
    (rest : ChoicePlan legacy env d es) : Option (ChoicePlan legacy env d (e::es)) :=
  match head, legacy with
  | .read z pos _ eq, true =>
    if hx : z = "x" then
      some ⟨(localResult pos).thenWrite rest.writes,rest.room,
        fun s => by subst z e; exact .read pos (rest.sound s)⟩
    else none
  | .read z pos ok eq, false =>
    some ⟨(nameResult z pos).thenWrite rest.writes,rest.room,
      fun s => by subst e; exact .leaf (.localRead z pos ok) (rest.sound s)⟩
  | .literal pos n eq, false =>
    some ⟨(Writes.mk (returned pos) []).thenWrite rest.writes,rest.room,
      fun s => by subst e; exact .leaf (.literal pos n) (rest.sound s)⟩
  | .literal .., true => none

/-- All siblings use the same incoming environment and depth. Prepend
each head to the plan for the remaining siblings in source order. -/
private def siblings {legacy env d}
    (step : (e : SExpr) → {es : List SExpr} → ChoicePlan legacy env d es →
      Option (ChoicePlan legacy env d (e::es))) :
    (es : List SExpr) → Option (ChoicePlan legacy env d es)
  | [] => some ⟨⟨[],[]⟩,True,fun _ => .nil⟩
  | e::es => do step e (← siblings step es)

private abbrev ChildScan (d : Nat) :=
  (env : Env) → (es : List SExpr) → Option (ChoicePlan false env d es)

private def prepend {legacy env} (k : Nat) (fork : ChildScan k) (after : ChildScan (k-1))
    (e : SExpr) {es} (rest : ChoicePlan legacy env (k+1) es) :
    Option (ChoicePlan legacy env (k+1) (e::es)) :=
  match e with
  | .mk (.any [] (.arms (a::as))) p => do
    let inner ← fork env (a::as)
    return ⟨_,_,fun s => .fork p (inner.sound s) (rest.sound s)⟩
  | .mk (.block (.mk ss tail bp)) p =>
    if same : bp = p then
      match ok : prefixTrace env ss with
      | none => none
      | some (out,f) =>
        match k, legacy, tail with
        | j+1, false, .mk (.any [] (.arms (a::as))) sp => do
          let inner ← after out (a::as)
          return ⟨(f inner.writes).thenWrite rest.writes,sp.hi < p.hi ∧ inner.room ∧ rest.room,
            fun s => by
              subst bp
              exact .after sp (.ofSyntax ok) (inner.sound s) (rest.sound s)⟩
        | _, _, tail => do
          let .read z pos name eq ← returnForm tail | none
          return ⟨(f (nameResult z pos)).thenWrite rest.writes,nameEnd z pos < p.hi ∧ rest.room,
            fun s => by
              subst bp tail
              exact .named z name (.ofSyntax ok) (rest.sound s)⟩
    else none
  | e => do directReturn (← returnForm e) rest

/-- A fork consumes one level. A block followed by a fork needs two,
so prepend can use its second descent only when k is positive. -/
private def choices (d : Nat) (legacy : Bool) (env : Env) :
    (es : List SExpr) → Option (ChoicePlan legacy env d es) :=
  match d with
  | 0 => siblings fun e {_} rest => do directReturn (← returnForm e) rest
  | 1 => siblings (prepend 0 (choices 0 false) (choices 0 false))
  | k+2 => siblings (prepend (k+1) (choices (k+1) false) (choices k false))
termination_by structural d

/-- Recognize canonical returns and compute writes and endpoint obligations.
A nested read or block tail can name a local. Validity and the integer
field expectation establish visibility separately. Legacy roots allow
only x as a direct read and exclude direct literals and prefixed choices. -/
def choiceTrace (legacy : Bool) (env : Env) (d : Nat) (es : List SExpr) : Option (Writes × Prop) :=
  (choices d legacy env es).map fun a => (a.writes,a.room)

theorem Supported.ofSyntax {legacy env d es w room s}
    (ok : choiceTrace legacy env d es = some (w,room)) :
    Supported s legacy env d es w room := by
  obtain ⟨a,_,eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  exact a.sound s

/-- A literal belongs under a fork, and even a valid return of x may
use a different closing span from the one certified by Supported.read. -/
theorem choice_form_control (req : InputFile := .demo) :
    let env : Env := [("x",.int),("self",.state)]
    let p : Span := ⟨143,160⟩
    let wide := Witness.ret 143 154 (Witness.ref "x" 150)
    (choiceTrace true env 15 [readX 143]).isSome = true ∧
    observed (name := req.key) (modelFor req [wide]) 7 ([row "n" 9],false) ∧
    choiceTrace true env 15 [wide] = none ∧
    choiceTrace true env 15 [Witness.ret 143 153 (Witness.ref "x" 149)] = none ∧
    choiceTrace true env 15 [readName "A" 143] = none ∧
    choiceTrace true env 15 [result 144 5] = none ∧
    choiceTrace true env 15 [anyAt p []] = none ∧
    choiceTrace true env 0 [anyAt p [result 144 5]] = none ∧
    (choiceTrace true env 1 [anyAt p [result 144 5]]).isSome = true := by
  refine ⟨rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [observed_iff, modelFor, bounded_at]; decide +kernel

/-- The two UTF-8 bytes of this spelling must occur in all three spans.
Visibility is a separate source obligation, even for a canonical read. -/
theorem choice_name_control :
    let env : Env := [("é",.int),("x",.int),("self",.state)]
    let nested := choiceTrace false env 0
    let full : Span := ⟨150,152⟩
    let short : Span := ⟨150,151⟩
    let ret := fun i p sp => Witness.ret 143 154 (.mk (.path ⟨[⟨"é",i⟩],p⟩) sp)
    (nested [readName "é" 143]).map (fun t => t.1.names) = some [(full,"é")] ∧
    nested [ret short full full] = none ∧
    nested [ret full short full] = none ∧
    nested [ret full full short] = none ∧
    nested [Witness.ret 143 153 (Witness.ref "é" 150)] = none ∧
    nested [readName "" 143] = none ∧
    nested [readName "self" 143] = none ∧
    choiceTrace true env 15 [readName "é" 143] = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Only the child can copy A. The sibling must start with the incoming
scope, even though it uses the same kind of initializer. -/
theorem choice_scope_control (req : InputFile := .demo) :
    let env : Env := [("x",.int),("self",.state)]
    let decl : SStmt := .let_ (.mk (.path (Witness.path "A" 144)) ⟨144,145⟩) none
      (.mk (.int 4) ⟨145,146⟩) ⟨144,146⟩
    let child := blockAt ⟨144,165⟩ ([decl],anyAt ⟨146,164⟩ [compute 147 149 (Witness.ref "A" 148)])
    let sibling := fun z => compute 165 167 (Witness.ref z 166)
    let es := [child,sibling "x"]
    let root := [anyAt ⟨143,180⟩ es]
    choiceTrace true env 15 es = none ∧
    choiceTrace false env 2 es = none ∧
    (choiceTrace false env 3 es).isSome = true ∧
    choiceTrace false env 3 [child,sibling "A"] = none ∧
    Fragment.read (modelFor req [anyAt ⟨143,180⟩ [child,sibling "A"]]) req.key = none ∧
    observed (name := req.key) (modelFor req root) 7 ([4,9].map (row "n"),false) ∧
    (∀ src, Valid (modelFor req root) req.key src → ∃ w, Arms 143 root w ∧
      Resolved (name := req.key) (modelFor req root) src (w.types ++ sumWrites) w.names) := by
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · rw [modelFor,graphAt,read_methods_at]; decide +kernel
  · rw [observed_iff, modelFor, bounded_at]; decide +kernel
  · intro src v
    obtain ⟨_,arms,_,_,res⟩ := Supported.accepted (.ofSyntax rfl) v
    exact ⟨_,arms,res⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
