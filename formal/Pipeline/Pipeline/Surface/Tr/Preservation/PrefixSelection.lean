import Pipeline.Surface.Tr.FragmentChoicePrefix
import Pipeline.Surface.Tr.Preservation.StateEntry

/-! # Experimental F0019 / #249, selecting a choice after action statements

Keep the statement list and the entire ordered arm list from the same
selected body. A require can disable the choice before any arm runs.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.ForestSelection
open _root_.Surface

/-- The outer spans are unconstrained. Only the selected syntax matters. -/
def Selected (src : Source) (es : List _root_.Surface.Expr) : Prop :=
  ∃ sp outer, src.next.decl.body = .mk [] (.mk (.any [] (.arms es)) sp) outer

private def readArms : _root_.Surface.Block → Option (List _root_.Surface.Expr)
  | .mk [] (.mk (.any [] (.arms es)) _) _ => some es
  | _ => none

theorem unique {src : Source} {xs ys} (left : Selected src xs) (right : Selected src ys) :
    xs = ys := by
  obtain ⟨_,_,a⟩ := left
  obtain ⟨_,_,b⟩ := right
  have same : some xs = some ys := congrArg readArms (a.symm.trans b)
  exact Option.some.inj same

/-- The index relates the actual prefix and alternatives. An invalid
statement cannot acquire a Prefix derivation merely from this syntax. -/
inductive AtBody (P : List SStmt → List SExpr → Prop) : _root_.Surface.Block → Prop where
  | choice {ss es sp outer} (arms : P ss es) :
      AtBody P (.mk ss (.mk (.any [] (.arms es)) sp) outer)

def AtNext (g : Graph) (m : String) (P : List SStmt → List SExpr → Prop) : Prop :=
  match Fragment.read g m with
  | none => False
  | some src => AtBody P src.next.decl.body

variable {g : Graph} {m : String} {src : Source} {P : List SStmt → List SExpr → Prop}

theorem body_iff (b : _root_.Surface.Block) :
    AtBody P b ↔ ∃ ss es sp outer, b = .mk ss (.mk (.any [] (.arms es)) sp) outer ∧ P ss es := by
  constructor
  · intro hit
    cases hit with
    | choice arms => exact ⟨_,_,_,_,rfl,arms⟩
  · rintro ⟨ss,es,sp,outer,rfl,arms⟩
    exact .choice arms

theorem atNext_iff (valid : Valid g m src) :
    AtNext g m P ↔ ∃ ss es sp outer,
      src.next.decl.body = .mk ss (.mk (.any [] (.arms es)) sp) outer ∧ P ss es := by
  unfold AtNext
  rw [valid.1]
  exact body_iff (P := P) src.next.decl.body

/-- Keep the existing bare-choice translation theorem at its proven scope. -/
def OnNext (g : Graph) (m : String) (Q : List SExpr → Prop) : Prop :=
  AtNext g m fun ss es => ss = [] ∧ Q es

variable {Q : List SExpr → Prop}

theorem onNext_iff (valid : Valid g m src) :
    OnNext g m Q ↔ ∃ es, Selected src es ∧ Q es := by
  unfold OnNext
  rw [atNext_iff valid]
  constructor
  · rintro ⟨ss,es,sp,outer,shape,rfl,arms⟩
    exact ⟨es,⟨sp,outer,shape⟩,arms⟩
  · rintro ⟨es,⟨sp,outer,shape⟩,arms⟩
    exact ⟨[],es,sp,outer,shape,rfl,arms⟩

theorem selected_iff {es} (valid : Valid g m src) (sel : Selected src es) :
    OnNext g m Q ↔ Q es := by
  rw [onNext_iff valid]
  constructor
  · rintro ⟨xs,selected,ok⟩
    rw [← unique selected sel]
    exact ok
  · exact fun ok => ⟨es,sel,ok⟩

theorem duplicate_control (e : SExpr) (sp outer : Span) :
    AtBody (fun _ es => es = [e,e]) (.mk [] (.mk (.any [] (.arms [e,e])) sp) outer) ∧
    ¬ AtBody (fun _ es => es = [e]) (.mk [] (.mk (.any [] (.arms [e,e])) sp) outer) := by
  refine ⟨.choice rfl,?_⟩
  intro hit
  cases hit with
  | choice eq => cases eq

open Reuse.LiteralChoice

inductive Arrival where
  | ready (locals : Locals)
  | disabled
  | failed

def Arrival.finish (tail : Locals → Raw) : Arrival → Raw
  | .ready η => tail η
  | .disabled => ([],false)
  | .failed => ([],true)

/-- Preserve the entire name stack, including shadowed occurrences.
No equality of runtime values and static types is assumed or asserted. -/
def Arrival.names (σ : Env) : Arrival → Prop
  | .ready η => η.map Prod.fst = σ.map Prod.fst
  | _ => True

variable {s : Schema} {method : Bool} {ρ σ : Env} {ss : List SStmt} {cost : Nat}

/-- The decision to reach, disable or fail is independent of the continuation.
The proof follows the actual reader derivation, including annotated lets. -/
theorem prefix_exit (line : Prefix s method ρ ss σ cost) (η : Locals)
    (same : η.map Prod.fst = ρ.map Prod.fst) :
    ∃ stop : Arrival, stop.names σ ∧ ∀ tail : Locals → Raw,
      statements s method (value s method 16) tail η ss = stop.finish tail := by
  induction line generalizing η with
  | done => exact ⟨.ready η,same,fun _ => rfl⟩
  | @bind ρ σ ss p pat e pos x cost ann expected v name annOk _ _ _ ih =>
    cases hit : value s method 16 η expected e with
    | none =>
      refine ⟨.failed,True.intro,?_⟩
      intro tail
      simp [statements,bindLocal,name,annOk,hit,Arrival.finish]
    | some u =>
      have names : ((x,u) :: η).map Prod.fst = ((x,v.ty) :: ρ).map Prod.fst :=
        congrArg (List.cons x) same
      obtain ⟨stop,scope,run⟩ := ih _ names
      refine ⟨stop,scope,?_⟩
      intro tail
      simpa [statements,bindLocal,name,annOk,hit] using run tail
  | @require ρ σ ss c q cost v _ _ _ ih =>
    obtain ⟨stop,scope,run⟩ := ih η same
    cases test : value s method 16 η (some .bool) c with
    | none =>
      exact ⟨.failed,True.intro,fun tail => by rw [statements,test] <;> rfl⟩
    | some u =>
      cases u with
      | state => exact ⟨.failed,True.intro,fun tail => by rw [statements,test] <;> rfl⟩
      | scalar w =>
        cases w with
        | int => exact ⟨.failed,True.intro,fun tail => by rw [statements,test] <;> rfl⟩
        | tag => exact ⟨.failed,True.intro,fun tail => by rw [statements,test] <;> rfl⟩
        | bool b =>
          cases b with
          | false => exact ⟨.disabled,True.intro,fun tail => by rw [statements,test] <;> rfl⟩
          | true =>
            refine ⟨stop,scope,?_⟩
            intro tail
            rw [statements,test]
            exact run tail

def ordered (s : Schema) (method : Bool) (es : List SExpr) (η : Locals) : Raw :=
  es.foldr (fun e rest => combine (action s method 15 η e) rest) ([],false)

/-- All reached arms use the very same runtime scope. The first failing
or disabling statement suppresses the entire choice. -/
theorem prefix_run {sp outer : Span} {es : List SExpr} {x : String}
    (shape : src.next.decl.body = .mk ss (.mk (.any [] (.arms es)) sp) outer)
    (line : Prefix src.layout method [(x,.state)] ss σ cost)
    (mode : (src.next.path.length == 2) = method)
    (r : Record) (start : successors src r = run src.layout src.next [(x,.state r)]) :
    ∃ stop : Arrival, stop.names σ ∧
      (∀ tail : Locals → Raw, statements src.layout method (value src.layout method 16)
        tail [(x,.state r)] ss = stop.finish tail) ∧
      successors src r = stop.finish (ordered src.layout method es) := by
  obtain ⟨stop,scope,resume⟩ := prefix_exit line [(x,.state r)] rfl
  refine ⟨stop,scope,resume,?_⟩
  rw [start,run,shape,mode]
  have suffix : (fun η => action src.layout method 16 η (.mk (.any [] (.arms es)) sp)) =
      ordered src.layout method es := by
    funext η
    rw [action] <;> rfl
  exact (resume _).trans (congrArg (fun f => stop.finish f) suffix)

/-- Both the raw evaluator and the production translator start with the
selected state input. The translator equation keeps its possible errors. -/
def Prepared (src : Source) (ss : List SStmt) (es : List SExpr) : Prop :=
  ∃ (sp outer : Span) (o : Option Ident) (x : String) (bind : Cx → Cx)
      (σ : Env) (cost : Nat) (t : Typed),
    src.next.decl.body = .mk ss (.mk (.any [] (.arms es)) sp) outer ∧
    headerPath (o,src.next.decl) = src.next.path ∧
    StateEntry.Input src.layout o.isSome src.next.decl x bind ∧
    es ≠ [] ∧ es.length ≤ 8 ∧
    Prefix src.layout o.isSome [(x,.state)] ss σ cost ∧
    ss.length ≤ cost ∧ 1 + t.size.nodes + cost ≤ 256 ∧
    expr src.layout o.isSome 16 σ true (some .state) (.mk (.any [] (.arms es)) sp) = some t ∧
    (∀ e ∈ es, ∃ a, expr src.layout o.isSome 15 σ true (some .state) e = some a ∧ a.ty = .state) ∧
    (∀ r : Record, ∃ stop : Arrival, stop.names σ ∧
      (∀ tail : Locals → Raw, statements src.layout o.isSome (value src.layout o.isSome 16)
        tail [(x,.state r)] ss = stop.finish tail) ∧
      successors src r = stop.finish (ordered src.layout o.isSome es)) ∧
    ∀ (st : Check.St), st.effects = [] → ∀ (S : TypedTLA.Ty) (Γ : TypedTLA.TyEnv),
      stepActOf st S src.next.resolved Γ true =
        trBlockA 1000 .empty Γ (bind (StateEntry.base src.next st)) _ (Alg.act .empty S)
          (Out.top S) ss (.mk (.any [] (.arms es)) sp)

private theorem method_path {o : Option Ident} (path : headerPath (o,src.next.decl) = src.next.path) :
    (src.next.path.length == 2) = o.isSome := by
  rw [← path]
  cases o <;> rfl

/-- Start with an arbitrary binder list. Validity rules out nonempty
binders and supplies the prefix, its scope and every arm input. -/
theorem prepare {bs : List _root_.Surface.Binder} {es : List SExpr} {sp outer : Span}
    (valid : Valid g m src)
    (shape : src.next.decl.body = .mk ss (.mk (.any bs (.arms es)) sp) outer) :
    bs = [] ∧ Prepared src ss es := by
  obtain ⟨rfl,nonempty,width,n,σ,cost,t,path,line,last,cap,arms⟩ := prefix_of_valid valid shape
  obtain ⟨o,x,bind,owner,input,names,source,translate⟩ := StateEntry.selected_state_entry valid
  have mode := method_path owner
  have same : n.isSome = o.isSome := (method_path path).symm.trans mode
  rw [same] at line last arms
  have initial : Sequential.locals (n,src.next.decl) [] = [(x,.state)] := by
    simp [Sequential.locals,names]
  rw [initial] at line
  refine ⟨rfl,sp,outer,o,x,bind,σ,cost,t,shape,owner,input,nonempty,width,line,
    line.length_le,cap,last,arms,?_,?_⟩
  · intro r
    exact prefix_run shape line mode r (source r).2
  · intro st clear S Γ
    exact translate st clear S Γ ss _ outer shape

theorem prepared_iff (valid : Valid g m src) :
    AtNext g m P ↔ ∃ ss es, Prepared src ss es ∧ P ss es := by
  rw [atNext_iff valid]
  constructor
  · rintro ⟨ss,es,sp,outer,shape,ok⟩
    exact ⟨ss,es,(prepare valid shape).2,ok⟩
  · rintro ⟨ss,es,⟨sp,outer,_,_,_,_,_,_,shape,_⟩,ok⟩
    exact ⟨ss,es,sp,outer,shape,ok⟩

theorem prefix_control (e : SExpr) (sp outer : Span) :
    let ss : List SStmt := [.let_ (.mk (.path (Witness.path "x" 1)) sp) none e sp,
      .require e sp]
    let b : _root_.Surface.Block := .mk ss (.mk (.any [] (.arms [e,e])) sp) outer
    AtBody (fun qs es => qs = ss ∧ es = [e,e]) b ∧
    ¬ AtBody (fun qs _ => qs = []) b ∧
    ¬ AtBody (fun _ es => es = [e]) b := by
  dsimp only
  refine ⟨.choice ⟨rfl,rfl⟩,?_,?_⟩
  · intro hit
    cases hit with
    | choice eq => cases eq
  · intro hit
    cases hit with
    | choice eq => cases eq

end Pipeline.Surface.Tr.Fragment.Preservation.ForestSelection
