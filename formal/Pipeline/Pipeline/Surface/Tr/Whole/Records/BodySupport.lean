import Pipeline.Surface.Tr.Whole.Records.BodyCount

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence

/-- A single reservation keeps the other table at the same byte
range available. An owner reservation covers both tables. -/
inductive Watch where
  | name (site : Nat × Nat × Nat)
  | pattern (site : Nat × Nat × Nat)

abbrev Reservation := Option (String × Option Watch)

/-- A write is relevant only at its declaration unit and recording
owner. Ordinary records use none, even inside a named callable. -/
structure Address where
  unit : Nat
  owner : Option String
  span : Span
  expected : Option Check.Ty
  reserved : Reservation := none

structure Mode where
  cur : Nat
  within : Option String
  instance_ : Bool
  synthetic : Bool

def Mode.ofState (s : Check.St) : Mode := ⟨s.cur,s.within,s.inMono,s.synthetic⟩

def Mode.owner (m : Mode) := if m.instance_ || m.synthetic then m.within else none

abbrev SlotRole := BodyLimits.Occurrence.Role

/-- A checker write only spends an occurrence of its own role.
Expression and name traversals can still select their role as a pair. -/
structure FocusFor (ρ : SlotRole) where
  key : Address
  mode : Mode

def role (names : Bool) : Role := if names then .resolution else .expression
abbrev FocusAt (names : Bool) := FocusFor (role names)
abbrev Focus := FocusFor (role false)

variable {ρ : SlotRole}

def FocusFor.home (k : FocusFor ρ) (u : Nat) : FocusFor ρ := ⟨k.key,u,none,false,false⟩
def FocusFor.live (k : FocusFor ρ) : Prop := k.mode.cur = k.key.unit ∧ k.mode.owner = k.key.owner
def FocusFor.clear (k : FocusFor ρ) (sp : Span) : Prop :=
  if ρ = .expression then k.live → sp ≠ k.key.span else True
def FocusFor.named (k : FocusFor ρ) (sp : Span) : Prop :=
  if ρ = .resolution then k.live → sp ≠ k.key.span else True

def FocusFor.marked (k : FocusFor ρ) (sp : Span) : Prop :=
  if ρ = .pattern then k.live → sp ≠ k.key.span else True

-- Keep the qualified rewrite names used by the recording and
-- quantifier proofs while sharing a single definition for all roles.
namespace FocusAt
export FocusFor (live)
end FocusAt

class Support (α : Type) where
  holds : {ρ : SlotRole} → FocusFor ρ → α → Prop

abbrev Good {α} [Support α] {ρ : SlotRole} (k : FocusFor ρ) (a : α) := Support.holds k a

variable {α β κ : Type} {k : FocusFor ρ}
instance (priority := low) trivialSupport : Support α := ⟨fun _ _ => True⟩
instance [Support α] [Support β] : Support (α × β) :=
  ⟨fun k p => Good k p.1 ∧ Good k p.2⟩
instance [Support α] : Support (List α) := ⟨fun k xs => ∀ a ∈ xs, Good k a⟩
instance [Support α] : Support (Array α) := ⟨fun k xs => Good k xs.toList⟩
instance [Support α] : Support (Option α) := ⟨fun k x => ∀ a, x = some a → Good k a⟩
instance [Support α] : Support (ForInStep α) :=
  ⟨fun k x => match x with | .yield a | .done a => Good k a⟩
instance [BEq κ] [Hashable κ] [Support α] : Support (Std.HashMap κ α) :=
  ⟨fun k xs => ∀ j, Good k (xs.get? j)⟩

def Disjoint (k : FocusFor ρ) (node : Node) :=
  k.live → ∃ d, ByRole.Apart k.key.span (visit (d+1) node) ρ

instance : Support Expr := ⟨fun k e => e.k = .hole ∨ Disjoint k (.expr e)⟩
/-- pureMethodAt assembles an impl head from its type arguments. -/
inductive AllowedAt (ρ : SlotRole) (live : Prop) (sp : Span) : TypeExpr → Prop where
  | source {t} : (live → ∃ d, ByRole.Apart sp (visit (d+1) (.ty t)) ρ) → AllowedAt ρ live sp t
  | head {p ts s} : (∀ t ∈ ts, AllowedAt ρ live sp t) → AllowedAt ρ live sp (.mk (.path p ts) s)
abbrev AllowedType (k : FocusFor ρ) := AllowedAt ρ k.live k.key.span
instance : Support TypeExpr := ⟨AllowedType⟩
instance : Support Block := ⟨fun k b => Disjoint k (.block b) ∨ b = default⟩
instance : Support Arm := ⟨fun k a => match a with | .mk _ e _ => Good k e⟩
instance : Support Arg := ⟨fun k a => match a with | .mk _ e => Good k e⟩
instance : Support Param := ⟨fun k a => match a with | .mk _ t _ => Good k t⟩
instance : Support Stmt := ⟨fun k a => match a with
  | .let_ _ t e _ => Good k t ∧ Good k e
  | .require e _ | .requireLet _ e _ => Good k e⟩
instance : Support Domain := ⟨fun k a => match a with
  | .type t => Good k t
  | .in_ e => Good k e⟩
instance : Support Binder := ⟨fun k b => match b with | .mk p d _ => k.marked p.sp ∧ Good k d⟩
instance : Support AnyBody := ⟨fun k b => match b with
  | .arms es => Good k es
  | .block body => Good k body⟩

/-- Only an omitted field value invokes pathExpr on the field name. -/
instance : Support (Ident × Option Expr) := ⟨fun k p =>
  (match p.2 with | none => k.named p.1.span | some _ => True) ∧ Good k p.2⟩

def kindSupport (k : FocusFor ρ) : ExprKind → Prop
  | .path p => k.named p.span
  | .genericPath p ts _ => k.named p.span ∧ Good k ts
  | .tuple es | .set es | .seq es => Good k es
  | .setOf e bs g | .seqOf e bs g => Good k e ∧ Good k bs ∧ Good k g
  | .map pairs => Good k pairs
  | .mapOf a b bs => Good k a ∧ Good k b ∧ Good k bs
  | .struct p ts fields base => k.named p.span ∧ Good k ts ∧ Good k fields ∧ Good k base
  | .call f args => Good k f ∧ Good k args
  | .method r m args => Good k r ∧ k.named m.span ∧ Good k args
  | .field r f => Good k r ∧ k.named f.span
  | .component r .. | .unary _ r | .try_ r => Good k r
  | .index l r | .binary _ l r | .range l r _ => Good k l ∧ Good k r
  | .if_ c yes no => Good k c ∧ Good k yes ∧ Good k no
  | .match_ s arms => Good k s ∧ Good k arms
  | .guardedMatch s arms => Good k s ∧ Good k arms
  | .block b => Good k b
  | .quant _ bs b => Good k bs ∧ Good k b
  | .any bs b => Good k bs ∧ Good k b
  | .random _ s b => Good k s ∧ Good k b
  | .closure ps e => Good k ps ∧ Good k e
  | .within _ b => Good k b
  | _ => True
instance : Support ExprKind := ⟨kindSupport⟩

def child (k : FocusFor ρ) (f : Collect) := k.live → ByRole.Apart k.key.span f ρ

variable {a b : Collect} {d : Nat}
theorem child.split (h : child k (a >>= fun _ => b)) (p : ByRole.Grows k.key.span a ρ)
    (q : ByRole.Grows k.key.span b ρ) : child k a ∧ child k b :=
  ⟨fun l => ((h l).seq p q).1, fun l => ((h l).seq p q).2⟩

theorem child.each {xs : List α} {f : α → Collect} (h : child k (xs.forM f))
    (p : ∀ x, ByRole.Grows k.key.span (f x) ρ) : ∀ x ∈ xs, child k (f x) :=
  fun x i l => (h l).each p x i

theorem child.opt {xs : Option α} {f : α → Collect} (h : child k (xs.forM f)) :
    ∀ x, xs = some x → child k (f x) := fun x i l => (h l).opt x i

theorem child.node {x : Node} (h : child k (visit d x)) : Disjoint k x := by
  intro live
  cases d with
  | zero => obtain ⟨_,_,bad,_⟩ := h live; rw [visit] at bad; contradiction
  | succ d => exact ⟨d,h live⟩

theorem child.expr {x : Expr} (h : child k (visit d (.expr x))) : Good k x := .inr h.node
theorem child.ty {t : TypeExpr} (h : child k (visit d (.ty t))) : Good k t := .source h.node
theorem child.block {b : Block} (h : child k (visit d (.block b))) : Good k b := .inl h.node

theorem Disjoint.childOf {node} (h : Disjoint k node) : ∃ d, child k (visit (d+1) node) := by
  by_cases live : k.live
  · obtain ⟨d,h⟩ := h live; exact ⟨d,fun _ => h⟩
  · exact ⟨0,fun on => False.elim (live on)⟩

theorem child.name {s} (h : child k (add .resolution s)) : k.named s := by
  cases ρ
  · exact True.intro
  · exact fun on => ByRole.Apart.add (role := .resolution) (h on)
  · exact True.intro

theorem child.pattern {p : Pattern} (h : child k (visit d (.pat p))) : k.marked p.sp := by
  cases ρ
  · exact True.intro
  · exact True.intro
  obtain ⟨n,h⟩ := h.node.childOf
  obtain ⟨kind,sp⟩ := p
  rw [visit.eq_def] at h
  dsimp only at h
  have parts := h.split ByRole.growsAdd (by
    have g : ∀ n node, ByRole.Grows k.key.span (visit n node) .pattern := fun _ _ => ByRole.growsVisit
    count_sites)
  exact fun live => ByRole.Apart.add (role := .pattern) (parts.1 live)

theorem child.binder {b : Binder} (h : child k (visit d (.binder b))) : Good k b := by
  obtain ⟨n,h⟩ := h.node.childOf
  obtain ⟨p,d,s⟩ := b
  cases d <;> rw [visit] at h <;>
    obtain ⟨pat,dom⟩ := h.split ByRole.growsVisit ByRole.growsVisit
  · exact ⟨pat.pattern,dom.expr⟩
  · exact ⟨pat.pattern,dom.ty⟩

theorem child.arm {a : Arm} (h : child k (visit d (.arm a))) : Good k a := by
  obtain ⟨n,h⟩ := h.node.childOf
  cases a
  rw [visit] at h
  exact (h.split ByRole.growsVisit ByRole.growsVisit).2.expr

theorem child.stmt {s} (h : child k (statements d s)) : Good k s := by
  cases s <;> rw [statements] at h
  · have t := (h.split ByRole.growsVisit
      (ByRole.Grows.seq (ByRole.growsOpt fun _ => ByRole.growsVisit) ByRole.growsVisit)).2
    have pair := t.split (ByRole.growsOpt fun _ => ByRole.growsVisit) ByRole.growsVisit
    exact ⟨fun x i => (pair.1.opt x i).ty, pair.2.expr⟩
  · exact h.expr
  · exact (h.split ByRole.growsVisit ByRole.growsVisit).2.expr

theorem Good.unwrapBlock {ss e sp} (h : Good k (Block.mk ss e sp)) :
    Good k ss ∧ Good k e := by
  rcases h with good|eq
  · obtain ⟨_,h⟩ := good.childOf
    rw [blockSites] at h
    obtain ⟨xs,r⟩ := h.split (ByRole.growsList fun _ => ByRole.growsStmt) ByRole.growsVisit
    exact ⟨fun _ i => (xs.each (fun _ => ByRole.growsStmt) _ i).stmt,r.expr⟩
  · cases eq; exact ⟨by intro a m; contradiction,.inl rfl⟩

private theorem args {as : List Arg}
    (h : child k (as.forM fun (.mk _ e) => visit d (.expr e))) : Good k as := by
  rintro ⟨x,e⟩ i
  exact (h.each (by rintro ⟨_,_⟩; exact ByRole.growsVisit) _ i).expr

private theorem closures {as : List Param}
    (h : child k (forIn as () fun (.mk _ t _) _ => do visit d (.ty t); pure (.yield ()))) :
    Good k as := by
  rw [loop (g := fun (.mk _ t _) => visit d (.ty t)) (by rintro ⟨_,_,_⟩; rfl)] at h
  rintro ⟨x,t,s⟩ i
  exact (h.each (by rintro ⟨_,_,_⟩; exact ByRole.growsVisit) _ i).ty

private theorem mapItems {es : List (Expr × Expr)}
    (h : child k (forIn es () fun p _ => do visit d (.expr p.1); visit d (.expr p.2); pure (.yield ()))) :
    Good k es := by
  rw [loop (g := fun p => do visit d (.expr p.1); visit d (.expr p.2))
    (by rintro ⟨_,_⟩; simp only [bind_assoc])] at h
  rintro ⟨x,y⟩ i
  have pair := (h.each (fun _ => ByRole.Grows.seq ByRole.growsVisit ByRole.growsVisit) _ i).split ByRole.growsVisit ByRole.growsVisit
  exact ⟨pair.1.expr,pair.2.expr⟩

private def fieldSites (n : Nat) : Ident × Option Expr → Collect
  | (_,some e) => visit n (.expr e)
  | (id,none) => do add .resolution id.span; add .expression id.span

private theorem fields {es : List (Ident × Option Expr)}
    (h : child k (forIn es () fun (i,v) _ => do
      match v with
      | some e => visit d (.expr e)
      | none => add .resolution i.span; add .expression i.span
      pure (.yield ()))) : Good k es := by
  rw [loop (g := fieldSites d)
    (by rintro ⟨i,_|e⟩ <;> simp only [fieldSites, bind_assoc])] at h
  rintro ⟨x,v⟩ i
  have one := h.each (by rintro ⟨_,_|_⟩; exact ByRole.Grows.seq ByRole.growsAdd ByRole.growsAdd; exact ByRole.growsVisit) _ i
  cases v with
  | none => exact ⟨(one.split ByRole.growsAdd ByRole.growsAdd).1.name,by intro _ bad; contradiction⟩
  | some e => exact ⟨trivial,by intro a eq; cases Option.some.inj eq; exact one.expr⟩

private theorem many {es : List Expr} (h : child k (es.forM fun e => visit d (.expr e))) :
    Good k es := fun _ i => (h.each (fun _ => ByRole.growsVisit) _ i).expr

private theorem types {ts : List TypeExpr} (h : child k (ts.forM fun t => visit d (.ty t))) :
    Good k ts := fun _ i => (h.each (fun _ => ByRole.growsVisit) _ i).ty

private theorem binds {bs : List Binder} (h : child k (bs.forM fun b => visit d (.binder b))) :
    Good k bs := fun _ i => (h.each (fun _ => ByRole.growsVisit) _ i).binder

private theorem maybe {v : Option Expr} (h : child k (v.forM fun e => visit d (.expr e))) :
    Good k v := fun _ i => (h.opt _ i).expr

private theorem arms {as : List Arm} (h : child k (as.forM fun a => visit d (.arm a))) :
    Good k as := fun _ i => (h.each (fun _ => ByRole.growsVisit) _ i).arm

macro "site_growth" : tactic => `(tactic|
  repeat' first | exact ByRole.growsVisit | exact ByRole.growsPure | exact ByRole.growsAdd | exact ByRole.yieldPure
                | apply ByRole.Grows.seq | apply ByRole.yieldSeq | apply ByRole.growsList | apply ByRole.growsOpt
                | apply ByRole.growsFor | split | intro x)

/-- The selected node can spend one occurrence at its own key.
All writes in its children must still be disjoint. -/
def Inside (k : FocusFor ρ) (e : Expr) (n : Nat) :=
  k.live → ∃ x y, (visit (n+1) (.expr e)).run x = some ((),y) ∧
    y.count (ByRole.pin k.key.span ρ) ≤ (pin e.sp :: x).count (ByRole.pin k.key.span ρ)

private theorem insideRest {s} {body : Collect} (g : ByRole.Grows k.key.span body ρ)
    (h : k.live → ∃ x y, ((add .expression s) >>= fun _ => body).run x = some ((),y) ∧
      y.count (ByRole.pin k.key.span ρ) ≤ (pin s :: x).count (ByRole.pin k.key.span ρ)) : child k body := by
  intro on
  obtain ⟨x,y,r,l⟩ := h on
  change body.run (pin s :: x) = some ((),y) at r
  exact ⟨_,_,r,Nat.le_antisymm l (g _ _ r)⟩

set_option maxHeartbeats 750000 in
theorem Inside.kind {e : Expr} {n} (h : Inside k e n) : Good k e.k := by
  obtain ⟨kind,s⟩ := e
  unfold Inside at h
  rw [visit.eq_def] at h
  dsimp only at h
  have hs := insideRest (k := k) (s := s) (by
    have g : ∀ n node, ByRole.Grows k.key.span (visit n node) ρ := fun _ _ => ByRole.growsVisit
    count_sites) h
  change kindSupport k kind
  clear h
  cases kind <;> simp only [kindSupport] <;> try trivial
  case path => exact hs.name
  case genericPath =>
    have pair := hs.split ByRole.growsAdd (ByRole.growsList fun _ => ByRole.growsVisit)
    exact ⟨pair.1.name,types pair.2⟩
  case field =>
    have pair := hs.split ByRole.growsVisit ByRole.growsAdd
    exact ⟨pair.1.expr,pair.2.name⟩
  case method =>
    have pair := hs.split ByRole.growsVisit (by site_growth)
    have rest := pair.2.split ByRole.growsAdd (by site_growth)
    exact ⟨pair.1.expr,rest.1.name,args rest.2⟩
  case map =>
    dsimp only at hs
    have y := hs.split (by site_growth) ByRole.growsPure
    exact mapItems (d := n) y.1
  case guardedMatch =>
    dsimp only at hs
    have pair := hs.split (by site_growth) (by site_growth)
    refine ⟨pair.1.expr,?_⟩
    have rest := (pair.2.split (by site_growth) ByRole.growsPure).1
    rw [loop (g := fun p : Arm × Option Expr => do
      visit n (.arm p.1); p.2.forM fun e => visit n (.expr e))
      (by rintro ⟨_,_⟩; simp only [bind_assoc])] at rest
    rintro ⟨a,g⟩ i
    have one := (rest.each (by site_growth) _ i).split ByRole.growsVisit (by site_growth)
    exact ⟨one.1.arm,maybe one.2⟩
  case any bs t =>
    cases t <;> dsimp only at hs
    · have pair := hs.split (by site_growth) (by site_growth)
      exact ⟨binds pair.1,many pair.2⟩
    · have pair := hs.split (by site_growth) (by site_growth)
      exact ⟨binds pair.1,pair.2.block⟩
  all_goals
    dsimp only at hs
    first
      | exact hs.expr | exact hs.block | exact many hs | exact fields hs | exact maybe hs
      | exact types hs | exact binds hs | exact arms hs | exact mapItems hs | exact args hs
      | exact closures hs
      | have pair := hs.split (by site_growth) (by site_growth)
        clear hs
        first
        | exact pair.1.expr
        | exact ⟨pair.1.expr,pair.2.expr⟩
        | exact ⟨pair.1.expr,args pair.2⟩
        | exact ⟨pair.1.expr,arms pair.2⟩
        | exact ⟨pair.1.expr,pair.2.block⟩
        | exact ⟨binds pair.1,pair.2.block⟩
        | exact ⟨closures pair.1,pair.2.expr⟩
        | exact types pair.2
        | have r := pair.2.split (by site_growth) (by site_growth)
          first
          | exact ⟨pair.1.expr,args r.2⟩
          | exact ⟨pair.1.expr,binds r.1,maybe r.2⟩
          | exact ⟨pair.1.expr,r.1.expr,binds r.2⟩
          | exact ⟨pair.1.expr,r.1.block,maybe r.2⟩
          | have last := r.2.split (by site_growth) (by site_growth)
            exact ⟨pair.1.name,types r.1,fields last.1,maybe last.2⟩

set_option maxHeartbeats 750000 in
theorem Good.decompose {e : Expr} (h : Good k e) : (e.k ≠ .hole → k.clear e.sp) ∧ Good k e.k := by
  rcases h with eq|good
  · exact ⟨fun h => False.elim (h eq),by rw [eq]; trivial⟩
  obtain ⟨n,h⟩ := good.childOf
  obtain ⟨kind,s⟩ := e
  rw [visit.eq_def] at h
  dsimp only at h
  have hs := h.split ByRole.growsAdd (by
    have g : ∀ n node, ByRole.Grows k.key.span (visit n node) ρ := fun _ _ => ByRole.growsVisit
    count_sites)
  refine ⟨?_,?_⟩
  · intro _
    cases ρ
    · exact fun on => ByRole.Apart.add (role := .expression) (hs.1 on)
    · exact True.intro
    · exact True.intro
  apply Inside.kind (n := n)
  intro live
  obtain ⟨x,y,r,l⟩ := (show child k (visit (n+1) (.expr (.mk kind s))) from by
    rw [visit.eq_def]; exact h) live
  exact ⟨_,_,r,by rw [l,List.count_cons]; omega⟩

theorem Good.span {e : Expr} (h : Good k e) : e.k ≠ .hole → k.clear e.sp := h.decompose.1

theorem Good.ofExpr {e : Expr} (h : Good k e) : Good k e.k := h.decompose.2

theorem Good.tpath {p ts s} (h : Good k (TypeExpr.mk (.path p ts) s)) : Good k ts := by
  cases (show AllowedType _ _ from h)
  case head hs => exact hs
  rename_i h
  obtain ⟨d,run⟩ := Disjoint.childOf (k := k) h
  rw [visit] at run
  exact types run

theorem Good.ttuple {ts s} (h : Good k (TypeExpr.mk (.tuple ts) s)) : Good k ts := by
  cases (show AllowedType _ _ from h)
  rename_i h
  obtain ⟨d,run⟩ := Disjoint.childOf (k := k) h
  rw [visit] at run
  exact types run

theorem Good.trange {l r b s} (h : Good k (TypeExpr.mk (.range l r b) s)) :
    Good k l ∧ Good k r := by
  cases (show AllowedType _ _ from h)
  rename_i h
  obtain ⟨d,run⟩ := Disjoint.childOf (k := k) h
  rw [visit] at run
  have both := run.split ByRole.growsVisit ByRole.growsVisit
  exact ⟨both.1.expr,both.2.expr⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
