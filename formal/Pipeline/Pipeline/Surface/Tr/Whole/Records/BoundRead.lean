import Pipeline.Surface.Tr.Cx

/-! Experimental F0019 / #248. A bound sees its retained recording owner and unit.
The conservative read check ranges over all owners, including that one.
Follow the actual syntax, even inside a helper in another unit.
A read is a dependency, whether or not the value is supplied by the model. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Constants
open _root_.Surface

namespace Bounds

private def block : SBlock → List SExpr
  | .mk ss e _ => ss.map (fun
    | .let_ _ _ v _ | .require v _ | .requireLet _ v _ => v) ++ [e]

private def domains (bs : List SBinder) := bs.filterMap fun
  | .mk _ (.in_ e) _ => some e
  | .mk _ (.type _) _ => none

/-- Range types have their own roots in boundExprs. Visit value expressions
only. As in Check.structExprAt, a shorthand field is a path at the field
span. An explicit field has only its supplied value to resolve. -/
def children : SExpr → List SExpr
  | .mk k _ => match k with
    | .int _ | .bool _ | .floatLit _ | .charLit _ | .strLit _ | .bitVec _
    | .selfValue | .hole | .path _ | .genericPath .. => []
    | .set xs | .seq xs | .tuple xs => xs
    | .map es => es.flatMap fun (k,v) => [k,v]
    | .mapOf k v bs => domains bs ++ [k,v]
    | .setOf v bs f | .seqOf v bs f => domains bs ++ f.toList ++ [v]
    | .struct _ _ fs base => base.toList ++ fs.map fun
      | (_,some v) => v
      | (name,none) => .mk (.path ⟨[name],name.span⟩) name.span
    | .call e args | .method e _ args => e :: args.map fun (.mk _ v) => v
    | .field e _ | .component e _ _ | .unary _ e | .try_ e
    | .closure _ e | .lambda _ _ _ e => [e]
    | .index a b | .binary _ a b | .range a b _ => [a,b]
    | .if_ c t f => c :: block t ++ f.toList
    | .match_ e arms => e :: arms.map fun (.mk _ v _) => v
    | .guardedMatch e arms => e :: arms.flatMap fun (.mk _ v _,g) => g.toList ++ [v]
    | .block b | .within _ b => block b
    | .quant _ bs b | .any bs (.block b) => domains bs ++ block b
    | .any bs (.arms es) => domains bs ++ es
    | .random _ e b => e :: block b

structure Node where
  owner : String
  unit : Nat
  expr : SExpr
  active : List String := []

def Node.cx (q : Node) (st : Check.St) : Cx :=
  {st, unit := q.unit, key := q.owner, fn := q.owner}

def direct (st : Check.St) (q : Node) : Option String := do
  let p ← match q.expr with
    | .mk (.path p) _ | .mk (.genericPath p _ (some _)) _ => some p
    | _ => none
  let some (.const name) := (q.cx st).resAtRec q.unit p.span | none
  return name

def target (st : Check.St) (q : Node) : Option String := do
  let cx := q.cx st
  let called := fun sp => match cx.resAtRec q.unit sp with
    | some (.fn k) => some k
    | _ => none
  match q.expr with
  | .mk (.call (.mk (.path p) _) _) _
  | .mk (.call (.mk (.genericPath p _ (some _)) _) _) _ => called p.span
  | .mk (.method _ m _) _ => called m.span
  | .mk (.field e x) _ => cx.derivedKey (← cx.tyAtRec q.unit e.sp) x.text
  | _ => none

/-- Expand the first call of each instance on a branch. Re-entering that
same definition cannot reach another resolution. Still visit every argument. -/
def next (st : Check.St) (q : Node) : List Node :=
  let localNodes := (children q.expr).map fun e => {q with expr := e}
  match target st q with
  | none => localNodes
  | some key =>
    if key ∈ q.active then localNodes else
    match st.fnDefs.get? key with
    | none => localNodes
    | some (f,u) => localNodes ++ (block f.body).map fun e => ⟨key,u,e,key :: q.active⟩

inductive Reads (st : Check.St) (name : String) : Node → Prop where
  | here (h : direct st q = some name) : Reads st name q
  | via (edge : r ∈ next st q) (tail : Reads st name r) : Reads st name q

/-- The executable census must stop on exhaustion (none). The logical
predicate has no depth limit. Both use the very same edges. -/
def scan (st : Check.St) : Nat → Node → List (Option String)
  | 0, _ => [none]
  | n+1, q => (direct st q).toList.map some ++ (next st q).flatMap (scan st n)

theorem scan_iff {st : Check.St} {n : Nat} {q : Node} {name : String}
    (done : none ∉ scan st n q) : some name ∈ scan st n q ↔ Reads st name q := by
  induction n generalizing q with
  | zero => simp [scan] at done
  | succ n ih =>
    have child {r} (h : r ∈ next st q) : some name ∈ scan st n r ↔ Reads st name r :=
      ih (fun bad => done (by rw [scan]; exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,h,bad⟩)))
    rw [scan,List.mem_append,List.mem_flatMap]
    simp only [List.mem_map,Option.mem_toList,Option.some.injEq,exists_eq_right]
    constructor
    · rintro (hit | ⟨r,h,tail⟩)
      · exact .here hit
      · exact .via h ((child h).mp tail)
    · intro read
      cases read with
      | here hit => exact .inl hit
      | via h tail => exact .inr ⟨_,h,(child h).mpr tail⟩

end Bounds

/-- A potential read in a recorded bound under any enclosing function key.
This includes initialized constants, without consulting the model bindings. -/
def BoundRead (st : Check.St) : Prop :=
  ∃ key e u excl owner name, st.boundExprs.get? key = some (e,u,excl) ∧
    Bounds.Reads st name ⟨owner,u,e,[]⟩

/-- A path endpoint, as in the Hanoi aliases. Check the path span,
not the (possibly wider) expression span or the spelling of the key. -/
theorem BoundRead.path {cx : Cx} {key u excl name sp} {p : _root_.Surface.Path}
    (hit : cx.st.boundExprs.get? key = some (.mk (.path p) sp,u,excl))
    (res : cx.resAtRec u p.span = some (.const name)) : BoundRead cx.st := by
  refine ⟨key,_,u,excl,cx.key,name,hit,.here ?_⟩
  have h : (Bounds.Node.cx ⟨cx.key,u,.mk (.path p) sp,[]⟩ cx.st).resAtRec u p.span =
      some (.const name) := res
  simp [Bounds.direct,h]

theorem literalBounds {st : Check.St}
    (literals : ∀ key e u excl, st.boundExprs.get? key = some (e,u,excl) →
      ∃ n sp, e = .mk (.int n) sp) : ¬ BoundRead st := by
  rintro ⟨key,e,u,excl,owner,name,hit,read⟩
  obtain ⟨n,sp,rfl⟩ := literals key e u excl hit
  cases read with
  | here h => simp [Bounds.direct] at h
  | via h _ => simp [Bounds.next,Bounds.children,Bounds.target] at h

end Pipeline.Surface.Tr.Fragment.Whole.Records.Constants
