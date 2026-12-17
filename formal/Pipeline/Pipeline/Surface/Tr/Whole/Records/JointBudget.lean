import Pipeline.Surface.Tr.Whole.Records.JointSites
import Pipeline.Surface.Tr.Props

/-! F0019 / #449. Restrict the source walk to routes without strategy
retries or repeated evaluation. Only after the entire walk succeeds may
a cutoff comparison veto a proposed budget. It never chooses a budget.
This is a conservative screen, not instrumentation of trFull. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Joint
open _root_.Surface

/-- trFields iterates over the declared fields and looks each one up
by name. Require a bijection with explicit values in the source. -/
private def directFields (cx : Cx) (sp : Span) (fs : List (Ident × Option SExpr)) : Bool :=
  match cx.tyAtRec cx.unit sp with
  | none => false
  | some ty => match cx.structFields ty with
    | .error _ => false
    | .ok fields =>
      let names := fields.map (·.name)
      let given := fs.map (·.1.text)
      names.eraseDups == names && given.length == names.length &&
        names.all given.contains && fs.all (·.2.isSome)

/-- Positive list of expression routes with one descent per source
child. In particular no match dispatch, expansion of a domain or
ordinary call can enter through the general expression case. -/
private def directExpr (st : Check.St) (w : Work) (e : SExpr) : Bool :=
  let .mk k sp := e
  let cx := w.cx st
  match k with
  | .int _ | .bool _ => true
  | _ =>
    if (cx.wantAtRec w.unit sp).isSome then false else
    match k with
    | .path p =>
      match w.mode, resolve st w with
      | .tr, some (.fn _) => false
      | .tr, _ => true
      | _, some (.fn key) => w.unit == 0 && pathKey st 0 p == key
      | _, _ => false
    | .call (.mk (.path ⟨[op],_⟩) _) args =>
      match w.mode,args with
      | .choice,[.mk _ (.mk (.set _) _)] => op.text == "one_of"
      | .trTemp,[.mk none _] => op.text == "always" || op.text == "eventually"
      | .trTemp,[.mk none _,.mk none _] => op.text == "leads_to"
      | .trFairIn,[.mk none _] => op.text == "weakly_fair" || op.text == "strongly_fair"
      | _,_ => false
    | .closure .. => w.mode == .trTemp || w.mode == .trFairIn
    | .method _ m [_] =>
      (m.text == "contains" || m.text == "contains_key") &&
        (match cx.resAtRec w.unit m.span with
        | some (.fn _) => false
        | _ => true)
    | .struct _ [] fs none => directFields cx sp fs
    | .binary _ a b => (bvAt cx a.sp).isNone && (bvAt cx b.sp).isNone
    | .selfValue | .tuple .. | .seq .. | .set .. | .map .. | .unary ..
    | .range .. | .field .. | .component .. | .index .. | .if_ .. | .block .. => true
    | _ => false

/-- Check every pending node, including silent nodes and the bodies
reached through constants and derived fields. Re-entering a pure
function can retry inlining. Other active edges are cycle errors.
An action-valued let could invoke its continuation several times.
Generated bounds can be shared by multiple fields. -/
def singleVisit (st : Check.St) (w : Work) : Bool :=
  let retry := (target st w).any fun t => t.pureFn && w.active.contains t.name
  if w.pos.group.startsWith "bound:" || retry then false else
  match w.part with
  | .entry (.const ..) | .entry (.atoms ..) => true
  | .clause (.mk (.call ..) _) => true
  | .pat (.mk (.path ⟨[_],_⟩) _) | .ty (.mk (.path ..) _) => true
  | .block (.mk [] _ _) | .block (.mk (.require _ _ :: _) _ _) => true
  | .block (.mk (.let_ (.mk (.path ⟨[_],_⟩) _) none e _ :: _) _ _) =>
    (calledAction (w.cx st) e).isNone
  | .expr e => directExpr st w e
  | _ => false

namespace Budget

private def marker := "$joint.read"
def stop := "translator: self outside a method"

/-- A constant has no self. Each preceding Boolean costs exactly one
step of trList. Use a fresh unit so there are no source coercions. -/
def padding (n : Nat) : List SExpr :=
  List.replicate n (.mk (.bool true) default) ++ [.mk .selfValue default]

theorem padding_cut (cx : Cx) (Φ : TypedTLA.FnTyEnv) (Γ : TypedTLA.TyEnv)
    (closed : cx.self = none) (plain : cx.wantAtRec cx.unit default = none)
    (n : Nat) :
    trList (n+2) Φ Γ cx (padding n) = .error stop ∧
    trList (n+1) Φ Γ cx (padding n) = fuelErr := by
  have head (k : Nat) : tr (k+1) Φ Γ cx (.mk (.bool true) default) =
      .ok ⟨.bool,Tm.boolLit true⟩ := by
    rw [tr.eq_def]; simp only [plain] <;> rfl
  induction n with
  | zero =>
    have last : tr 1 Φ Γ cx (.mk .selfValue default) = .error stop := by
      rw [tr.eq_def]; simp only [plain,closed] <;> rfl
    constructor
    · rw [show padding 0 = [.mk .selfValue default] from rfl,trList.eq_def]
      simp only [last,Bind.bind,Except.bind] <;> rfl
    · rw [show padding 0 = [.mk .selfValue default] from rfl,trList.eq_def]
      simp only [tr.eq_1,Bind.bind,Except.bind] <;> rfl
  | succ n ih =>
    have more : padding (n+1) = .mk (.bool true) default :: padding n := by
      simp only [padding,List.replicate_succ,List.cons_append]
    constructor
    · rw [more,trList.eq_def]
      simp only [head,ih.1,Bind.bind,Except.bind] <;> rfl
    · rw [more,trList.eq_def]
      simp only [head,ih.2,Bind.bind,Except.bind] <;> rfl

private def redirect (st : Check.St) : Key → Check.St
  | (none,u,l,h) =>
    { st with resAt := st.resAt.insert (u,l,h) (.const marker) }
  | (some k,u,l,h) =>
    { st with monoRes := st.monoRes.insert (k,u,l,h) (.const marker) }

/-- Restrict each replay to its own indexed request, even in a model
with another malformed request. A closed binding starts at Source 1000. -/
private def run (st : Check.St) (p : Position) : E Unit := do
  let some entry := st.model.entries[p.entry]? | throw "missing entry"
  if let .const n v _ := entry then
    let cx : Cx := { st, unit := 0, fn := "", consts := [n.text] }
    discard (tr 1000 .empty (fun _ => none) cx v)
    return
  let .set k v _ := entry | throw "missing request"
  let some ref := (listOf v)[p.item]? | throw "missing item"
  if k.text == "assumptions" then
    discard (assumption st ref)
    return
  let (_,S) ← stateOf st
  match k.text with
  | "init" => discard (stepActOf st S (← refFn st ref) (fun _ => none) false)
  | "next" => discard (stepActOf st S (← refFn st ref) (Model.selfTy S) true)
  | "constraints" | "invariants" | "terminal" => discard (statePred st S ref)
  | "step_constraints" | "step_properties" => discard (stepPred st S ref)
  | "properties" => discard (trProp st S ref)
  | "fairness" =>
    let cx : Cx := { st, unit := 0, fn := "fair", self := some "self" }
    discard (trFair S 999 (Model.selfTy S) cx ref)
  | _ => throw "unexpected read root"

/-- Only the selected resolution reads the probe. Keep the caller's
real declared type and layout. The tuple never returns a value. -/
private def withProbe (st : Check.St) (q : Key) (n : Nat) (f : Check.St → E Unit) : E Unit := do
  if st.consts.contains marker then throw "reserved observation key"
  let some (.const k) := recorded st q | throw "missing constant resolution"
  let some d := st.consts.get? k | throw "missing constant declaration"
  let probe := { d with
    valueUnit := st.units.size
    value := some (.mk (.tuple (padding n)) default) }
  f { (redirect st q) with consts := st.consts.insert marker probe }

def replay (st : Check.St) (p : Position) (q : Key) (n : Nat) : E Unit :=
  withProbe st q n (fun changed => run changed p)

/-- Re-run just the path with the same recording and instance. Ordinary
resolution can still have instance-specific type or coercion information. -/
def isolated (st : Check.St) (caller : String) (q : Key) (k n : Nat) : E Unit :=
  withProbe st q n fun changed => do
    let (_,u,lo,hi) := q
    let sp : Span := ⟨lo,hi⟩
    let cx : Cx := { st := changed, unit := u, key := caller, fn := "" }
    discard (tr k .empty (fun _ => none) cx (.mk (.path ⟨[],sp⟩) sp))

private def reply : E Unit → Option String
  | .ok _ => none
  | .error msg => some msg

private theorem replied {x : E Unit} {s : String} (h : reply x = some s) :
    x = .error s := by
  cases x <;> simp_all [reply]

/-- Check the candidate from Work without searching for a replacement.
From tr on a path, trPath, trDest, trAt and tr on the tuple lead to
trList with k - 5. The adjacent cases of padding_cut require n + 2 there.
The five outcomes concern modified requests only. They cannot establish
that the original request took the same route. -/
def confirms (st : Check.St) (p : Position) (caller : String) (q : Key) (k : Nat) : Bool :=
  let attempt := replay st p q
  let path := isolated st caller q
  let n := k - 7
  if reply (attempt n) = some stop ∧ reply (attempt (n+1)) = some exhausted ∧
      reply (path k n) = some stop ∧ reply (path k (n+1)) = some exhausted ∧
      reply (path (k-1) n) = some exhausted then true
  else false

def Witness (st : Check.St) (p : Position) (caller : String) (q : Key) (k : Nat) : Prop :=
  ∃ n, replay st p q n = .error stop ∧ replay st p q (n+1) = .error exhausted ∧
    isolated st caller q k n = .error stop ∧ isolated st caller q k (n+1) = .error exhausted ∧
    isolated st caller q (k-1) n = .error exhausted

theorem confirmed {st p caller q k} (hit : confirms st p caller q k = true) :
    Witness st p caller q k := by
  simp only [confirms] at hit
  split at hit
  · rename_i ok
    exact ⟨_,replied ok.1,replied ok.2.1,replied ok.2.2.1,
      replied ok.2.2.2.1,replied ok.2.2.2.2⟩
  · contradiction

end Budget
end Pipeline.Surface.Tr.Fragment.Whole.Records.Joint
