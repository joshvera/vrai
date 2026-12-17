import Pipeline.Surface.Tr.Whole.Records.TemporalFrame

/-! #248. Source checks shared by the request grammar and census. These
inspect the recording state and syntax only. They never invoke a translator. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Temporal
open _root_.Surface
open Whole2 (Ref)

inductive Role | action | formula | state | step
  deriving Repr, BEq

def receiver (role : Role) (f : SFn) : Bool :=
  match role with
  | .formula => f.kind == .fn && f.selfParam.isNone && f.params.isEmpty
  | .action => f.kind == .action && f.selfParam.isSome && f.params.isEmpty
  | .state => f.kind == .fn && f.selfParam.isSome && f.params.isEmpty
  | .step => f.kind == .fn && f.selfParam.isSome && f.params.length == 1

def signature (role : Role) (state : Check.Ty) : Check.Callable → Bool
  | .action ps result => role == .action && ps == [state] && result == state
  | .fn ps result => result == .bool &&
    ((role == .state && ps == [state]) || (role == .step && ps == [state,state]))
  | .formula _ fair u => role == .formula && !fair && u == 0

theorem needsSelf {role f} (h : role ≠ Role.formula) (missing : f.selfParam = none) :
    receiver role f = false := by
  cases role <;> simp_all [receiver]

theorem needsBool {role s ps t} (h : t ≠ Check.Ty.bool) :
    signature role s (.fn ps t) = false := by simp [signature,h]

theorem needsOne {f : SFn} (h : f.params.length ≠ 1) : receiver .step f = false := by
  simp [receiver,h]

/-- For predicates inside a formula, dispatch by the checked signature,
before looking at the explicit parameters that trTemp dispatches on. -/
def inspect (st : Check.St) (p : _root_.Surface.Path) (expected : Option Role)
    (recorded : Bool) : Except String (Role × SFn) := do
  let [owner,member] := p.segments | throw "expected Owner::member"
  let .ok (key,_) := (Check.qualify p).run { st with cur := 0 } | throw "unresolved path"
  let site := s!"{key}@{p.span.lo}"
  match st.resAt.get? (0,p.span.lo,p.span.hi) with
  | some (.fn hit) => unless hit == key do throw s!"{site} conflicting resolution"
  | none => unless !recorded && owner.text ++ "::" ++ member.text == key do
      throw s!"{site} missing resolution"
  | _ => throw s!"{site} wrong resolution kind"
  let some (f,u) := st.fnDefs.get? key | throw s!"{site} missing definition"
  let some decl := st.callables.get? key | throw s!"{site} missing callable"
  let some state := st.stateTy | throw "missing state"
  let role := expected.getD (if signature .step state decl then .step else .state)
  unless u == 0 && f.name.text == member.text do throw s!"{site} stale declaration"
  unless signature role state decl do throw s!"{site} wrong arguments or result for {repr role}"
  unless receiver role f do
    throw s!"{site} signature {repr role} at {f.span.lo}, receiver={f.selfParam.isSome}, explicit={f.params.length}"
  return (role,f)

/-- Exact source and table identities, including the formula item (which
has no recorded reference at some sites). The setting writes the path. -/
structure Site (g : Graph) (st : Check.St) (r : Ref) (role : Role) (recorded : Bool) : Prop where
  source : ∃ f, ∃ o : Ident, g.files[r.unit]? = some f ∧
    (some o,r.decl) ∈ f.ast.items.flatMap headers ∧ o.text = r.owner.text ∧
    r.decl.name.text = r.member.text
  unit : r.unit = 0
  qualified : ∃ after, (Check.qualify r.path).run { st with cur := 0 } = .ok (r.key,after)
  resolution : st.resAt.get? (0,r.pathSpan.lo,r.pathSpan.hi) = some (.fn r.key) ∨
    (recorded = false ∧ st.resAt.get? (0,r.pathSpan.lo,r.pathSpan.hi) = none ∧
      "::".intercalate (r.path.segments.map (·.text)) = r.key)
  table : st.fnDefs.get? r.key = some (r.decl,r.unit)
  header : receiver role r.decl = true
  callable : ∃ s, st.stateTy = some s ∧ st.callables.get? r.key = some (match role with
    | .action => .action [s] s
    | .formula => .formula r.decl false 0
    | .state => .fn [s] .bool
    | .step => .fn [s,s] .bool)

variable {g : Graph} {st : Check.St} {r : Ref} {role : Role} {recorded : Bool}

theorem Site.key (h : Site g st r role recorded) : pathKey st 0 r.path = r.key := by
  unfold pathKey
  rcases h.resolution with hit|⟨_,miss,lit⟩
  · erw [hit]
  · erw [miss]; exact lit

theorem Site.resolve (h : Site g st r role recorded) : refFn st (expr r) = .ok r.resolved := by
  simp only [refFn,expr,refPath,pure,Except.pure,Bind.bind,Except.bind,h.key,h.table]
  rfl

theorem Site.rejectsStale (bad : st.fnDefs.get? r.key ≠ some (r.decl,r.unit)) :
    ¬ Site g st r role recorded := fun h => bad h.table

theorem Site.rejectsSibling {other} (bad : other ≠ r.key)
    (hit : st.resAt.get? (0,r.pathSpan.lo,r.pathSpan.hi) = some (.fn other)) :
    ¬ Site g st r role recorded := by
  intro h
  rcases h.resolution with same|⟨_,miss,_⟩
  · rw [hit] at same; exact bad (by injection same with e; injection e)
  · rw [hit] at miss; contradiction

/-- Require a simple recorded atom domain or a literal finite range.
Only the former can be expanded into a list of fairness clauses. -/
def domainSize (st : Check.St) (fair : Bool) (b : SBinder) : Except String Nat := do
  let .mk (.mk (.path ⟨[_],_⟩) sp) d _ := b | throw "binder pattern"
  let some ty := st.patTy.get? (0,sp.lo,sp.hi) | throw "binder type"
  match d, ty with
  | .type (.mk (.path ⟨[n],_⟩ []) _), .def_ id =>
    let some ⟨name,.atoms labels⟩ := st.types[id]? | throw "non-atom type"
    let some (.def_ found) := st.names.get? name | throw "binder name"
    unless name == n.text && found == id do throw "binder name"
    return labels.length
  | .in_ (.mk (.range (.mk (.int _) _) (.mk (.int _) _) _) _), .int =>
    if fair then throw "non-atom fairness" else return 1
  | _, _ => throw "domain"

def formula (st : Check.St) : Nat → Bool → SExpr → Except String Unit
  | 0, _, _ => throw "formula budget"
  | n+1, around, .mk k sp => do
    let sub := formula st n around
    match k with
    | .path p =>
      let (role,_) ← inspect st p none false
      if role == .step && !around then throw "unscoped step"
    | .closure [_] _ => pure ()
    | .closure [_,_] _ => unless around do throw "unscoped step"
    | .block (.mk [] a _) | .unary .not a => sub a
    | .binary .and a b | .binary .or a b | .binary .implies a b => sub a; sub b
    | .call (.mk (.path ⟨[op],_⟩) _) args =>
      match op.text,args with
      | "always",[.mk none a] | "eventually",[.mk none a] => formula st n true a
      | "leads_to",[.mk none a,.mk none b] => formula st n true a; formula st n true b
      | _,_ => throw s!"unsupported operator {op.text}"
    | .quant q bs (.mk [] a body) =>
      unless q == .all || q == .exists_ do throw "quantifier"
      match bs with
      | [] => sub a
      | b::rest =>
        let _ ← domainSize st false b
        sub (.mk (.quant q rest (.mk [] a body)) sp)
    | _ => throw s!"unsupported formula at {sp.lo}"

def property (st : Check.St) (e : SExpr) : Except String Unit := do
  let .mk (.path p) _ := e | throw "inline property"
  let (_,f) ← inspect st p (some .formula) false
  let .mk [] a _ := f.body | throw "property statements"
  formula st 400 false a

def edge (st : Check.St) (e : SExpr) : Except String Unit := do
  let .mk (.path p) _ := e | throw "inline step"
  let _ ← inspect st p (some .step) true

/-- Report the interval length and strength for each source clause, even
when a binder has no elements. Always inspect the inner clause. -/
def clause (st : Check.St) : Nat → SExpr → Except String (Nat × Bool)
  | 0, _ => throw "fairness budget"
  | n+1, .mk k sp => do
    match k with
    | .call (.mk (.path ⟨[op],_⟩) _) [.mk none a] =>
      unless op.text == "weakly_fair" || op.text == "strongly_fair" do throw "fairness operator"
      match a with
      | .mk (.path p) _ => let _ ← inspect st p (some .action) true
      | .mk (.closure [_] _) _ => pure ()
      | _ => throw "fairness argument"
      return (1,op.text == "strongly_fair")
    | .quant .all [] (.mk [] a _) => clause st n a
    | .quant .all (b::bs) (.mk [] a body) =>
      let size ← domainSize st true b
      let (count,strong) ← clause st n (.mk (.quant .all bs (.mk [] a body)) sp)
      return (size * count,strong)
    | _ => throw s!"unsupported fairness at {sp.lo}"

end Pipeline.Surface.Tr.Fragment.Whole.Records.Temporal
