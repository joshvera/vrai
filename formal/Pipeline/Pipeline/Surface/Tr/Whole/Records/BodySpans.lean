import Surface.Check.Base
import Std.Data.HashSet.Lemmas

/-! # Occurrence keys for checked bodies (F0019, #440)

Walk the syntax once per checker unit, before following any recorded edge.
Count a site even when the checker infers a value without writing anything.
A path and its enclosing expression often have the very same byte range.
Only observations in the same table can alias. -/

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits
open _root_.Surface

namespace Occurrence

inductive Role where
  | expression -- raw type and optional coercion
  | resolution -- path, method, derived field or shorthand
  | pattern
  deriving DecidableEq, Hashable, Repr

abbrev Key := Role × Nat × Nat

private abbrev Collect := StateT (List Key) Option Unit

private def add (role : Role) (s : Span) : Collect :=
  modify ((role, s.lo, s.hi) :: ·)

private inductive Node where
  | expr (e : Expr)
  | pat (p : Pattern)
  | ty (t : TypeExpr)
  | block (b : Block)
  | binder (b : Binder)
  | arm (a : Arm)

/-- Depth bounds nesting only. Never certify a truncated walk. -/
private def visit : Nat → Node → Collect
  | 0, _ => failure
  | n+1, node => do
    let expr := fun e => visit n (.expr e)
    let pat := fun p => visit n (.pat p)
    let ty := fun t => visit n (.ty t)
    let block := fun b => visit n (.block b)
    let binders := fun (bs : List Binder) => bs.forM fun b => visit n (.binder b)
    let args := fun (as : List Arg) => as.forM fun (.mk _ e) => expr e
    match node with
    | .ty (.mk kind _) => match kind with
      | .path _ ts | .anyTrait _ ts | .tuple ts => ts.forM ty
      | .fnType ts r => ts.forM ty; ty r
      | .range a b _ => expr a; expr b
    | .pat (.mk kind sp) =>
      add .pattern sp
      match kind with
      | .positional _ ps | .tuple ps | .or ps => ps.forM pat
      | .named _ fs _ =>
        for (id, value) in fs do
          match value with
          | some p => pat p
          | none => add .pattern id.span
      | .wild | .path _ | .int _ | .bitVec _ | .bool _ => pure ()
    | .block (.mk stmts tail _) =>
      for stmt in stmts do
        match stmt with
        | .let_ p t e _ => pat p; t.forM ty; expr e
        | .require e _ => expr e
        | .requireLet p e _ => pat p; expr e
      expr tail
    | .binder (.mk p d _) =>
      pat p
      match d with
      | .in_ e => expr e
      | .type t => ty t
    | .arm (.mk p e _) => pat p; expr e
    | .expr (.mk kind sp) =>
      add .expression sp
      match kind with
      | .bool _ | .int _ | .floatLit _ | .charLit _ | .strLit _ | .bitVec _
      | .selfValue | .hole => pure ()
      | .path p => add .resolution p.span
      | .genericPath p ts _ => add .resolution p.span; ts.forM ty
      | .tuple es | .set es | .seq es => es.forM expr
      | .setOf v bs guard | .seqOf v bs guard => expr v; binders bs; guard.forM expr
      | .map entries => for (k,v) in entries do expr k; expr v
      | .mapOf k v bs => expr k; expr v; binders bs
      | .struct p ts fields base =>
        add .resolution p.span
        ts.forM ty
        for (id, value) in fields do
          match value with
          | some v => expr v
          | none =>
            -- The implicit path also has a type lookup at a nested Nat destination.
            add .resolution id.span
            add .expression id.span
        base.forM expr
      | .call f as => expr f; args as
      | .method r m as => expr r; add .resolution m.span; args as
      | .field r f => expr r; add .resolution f.span
      | .component e .. | .unary _ e | .try_ e => expr e
      | .index a b | .binary _ a b | .range a b _ => expr a; expr b
      | .if_ cond yes no => expr cond; block yes; no.forM expr
      | .match_ e arms => expr e; arms.forM fun a => visit n (.arm a)
      | .guardedMatch e arms =>
        expr e
        for (a,g) in arms do visit n (.arm a); g.forM expr
      | .block b | .within _ b => block b
      | .quant _ bs b => binders bs; block b
      | .any bs body =>
        binders bs
        match body with
        | .arms es => es.forM expr
        | .block b => block b
      | .random _ set b => expr set; block b
      | .closure ps e =>
        for .mk _ t _ in ps do ty t
        expr e
      | .lambda _ ps ret e =>
        for .mk p t _ in ps do pat p; t.forM ty
        ret.forM ty
        expr e

private def typeSites (t : TypeExpr) := visit checkDepth (.ty t)
private def exprSites (e : Expr) := visit checkDepth (.expr e)

private def signature (ps : List Param) (ret : TypeExpr) : Collect := do
  for .mk _ t _ in ps do typeSites t
  typeSites ret

private def functionSites (f : FnItem) : Collect := do
  signature f.params f.ret
  visit checkDepth (.block f.body)

private def entrySites : ModelEntry → Collect
  | .const _ e _ | .set _ e _ => exprSites e
  | .type _ ts t _ => do ts.forM typeSites; typeSites t
  | .atoms .. | .spec .. | .refines .. => pure ()

/-- Include declarations outside the selected roots. Even an unused
declaration can write to an ordinary key later read by a selected body. -/
private def itemSites : Item → Collect
  | .test _ => pure ()
  | .use u => u.givens.forM fun
    | .type _ t _ => typeSites t
    | .const _ e _ => exprSites e
  | .const c => do typeSites c.ty; c.value.forM exprSites
  | .type t => match t.def_ with
    | .atoms => pure ()
    | .alias a => typeSites a
    | .variant cs => cs.forM fun c => match c.payload with
      | .none => pure ()
      | .positional ts => ts.forM typeSites
      | .named fs => fs.forM fun f => typeSites f.ty
  | .struct s => do
    for f in s.fields do typeSites f.ty
    s.derived.forM functionSites
  | .trait t => do
    for m in t.items do signature m.params m.ret
    t.laws.forM functionSites
  | .impl i => do
    i.traitArgs.forM typeSites
    i.tyArgs.forM typeSites
    i.items.forM functionSites
  | .fn f => functionSites f
  | .spec s => s.entries.forM entrySites
  | .model m => m.entries.forM entrySites
  | .interface i => i.ops.forM fun o => signature o.params o.ret

def keys (file : File) : Option (List Key) :=
  ((file.items.forM itemSites).run []).map Prod.snd

private def collision (seen : Std.HashSet Key) : List Key → Option Key
  | [] => none
  | x :: xs => if x ∈ seen then some x else collision (seen.insert x) xs

private theorem collision_none (seen : Std.HashSet Key) (xs : List Key) :
    collision seen xs = none ↔ xs.Nodup ∧ ∀ x ∈ xs, x ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [collision]
  | cons x xs ih =>
    rw [collision, List.nodup_cons]
    split
    · simp_all
    · rw [ih]
      simp only [List.mem_cons, Std.HashSet.mem_insert]
      grind

inductive Failure where
  | depth (unit : Nat)
  | alias (unit : Nat) (key : Key)
  deriving Repr

def check : List File → Nat → Except Failure Unit
  | [], _ => .ok ()
  | u :: us, i =>
    match keys u with
    | none => .error (.depth i)
    | some ks => match collision ∅ ks with
      | some k => .error (.alias i k)
      | none => check us (i+1)

def Distinct (files : List File) : Prop :=
  ∀ file ∈ files, ∃ ks, keys file = some ks ∧ ks.Nodup

theorem check_iff (files : List File) (i : Nat) :
    check files i = .ok () ↔ Distinct files := by
  induction files generalizing i with
  | nil => simp [check, Distinct]
  | cons u us ih =>
    simp only [Distinct, List.forall_mem_cons] at *
    rw [check]
    cases hk : keys u with
    | none => simp
    | some ks =>
      have eq : collision ∅ ks = none ↔ ks.Nodup := by simp [collision_none]
      cases hc : collision ∅ ks <;> simp_all

end Occurrence

/-- Unit is part of every key. An instance can fall back to the ordinary
table, so do not partition a unit's occurrences by callable or instance. -/
def SpanInjective (st : Check.St) : Prop :=
  Occurrence.Distinct (st.units.toList.map (·.file))

def checkSpans (st : Check.St) := Occurrence.check (st.units.toList.map (·.file)) 0

theorem checkSpans_iff (st : Check.St) :
    checkSpans st = .ok () ↔ SpanInjective st := Occurrence.check_iff _ _

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits
