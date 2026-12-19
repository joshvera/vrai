import Pipeline.Surface.Tr.Whole.Records.BodyRemaining
import Pipeline.Surface.Tr.Whole.Records.BodyDomainSize

/-! F0019, #440. Source requirements for value visits. Each rule gives
the possible local outcomes, reasons for refusal, and required children.
The rules inspect the source and its recordings only. The correspondence
proof relates them to the actual visit at any recursion depth. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (Problem ScanCx typed Kind splitRun stop missing budget layout pattern typeSite sizeOfDomain)
open BodyLimits.Failure (visit)

structure Requirements (α : Type) where
  yields : α → Prop
  issue : Span → Kind → Prop
  needs : Child → Prop

namespace Requirements

variable {α β : Type} {d : Nat} {c : ScanCx}

def done (a : α) : Requirements α :=
  ⟨(· = a),fun _ _ => False,fun _ => False⟩

def next (a : Requirements α) (f : α → Requirements β) : Requirements β :=
  ⟨fun y => ∃ x, a.yields x ∧ (f x).yields y,
   fun s k => a.issue s k ∨ ∃ x, a.yields x ∧ (f x).issue s k,
   fun child => a.needs child ∨ ∃ x, a.yields x ∧ (f x).needs child⟩

instance : Monad Requirements where
  pure := done
  bind := next

/-- An inline return belongs to the callee, after its block child has
succeeded. Keep its exact declaration and the source comparison apart
from ordinary issues located in the caller. -/
inductive ReturnFailure (st : Check.St) (req : Requirements α) (p : Problem) : Prop where
  | tail {a : ScanCx} {f : FnItem} {ss : List Stmt} {e : Expr} {sp ps r fuel}
      (same : a.st = st) (item : st.fnDefs.get? a.key = some (f,a.unit))
      (sig : st.callables.get? a.key = some (.fn ps r))
      (body : f.body = .mk ss e sp)
      (edge : req.needs (.job a fuel (.block false f.body)))
      (raw : a.wantAtRec a.unit e.sp = none) (nested : natNested r = true)
      (loc : Located a e.sp p)
      (why : (typed a e.sp = none ∧ p.kind = .missingRecord) ∨
        ∃ src, typed a e.sp = some src ∧ Comparison 64 src r ∧
          req.issue e.sp (.limit .natDepth) ∧ p.kind = .limit .natDepth) :
      ReturnFailure st req p

theorem ReturnFailure.map {st p} {x : Requirements α} {y : Requirements β}
    (h : ReturnFailure st x p) (child : ∀ j, x.needs j → y.needs j)
    (issue : ∀ s k, x.issue s k → y.issue s k) : ReturnFailure st y p := by
  cases h with
  | tail same item sig body edge raw nested loc why =>
    refine .tail same item sig body (child _ edge) raw nested loc ?_
    rcases why with miss | ⟨src,read,path,bad,eq⟩
    · exact .inl miss
    exact .inr ⟨src,read,path,issue _ _ bad,eq⟩

structure Accounts (d : Nat) (c : ScanCx) (a : Requirements α) (run : Except Problem α) : Prop where
  ok : ∀ {x}, run = .ok x → a.yields x ∧ (∀ s k, ¬ a.issue s k) ∧
    ∀ child, a.needs child → child.run d = .ok ()
  unique : ∀ {x y}, a.yields x → a.yields y → x = y
  bad : ∀ {p}, run = .error p →
    (∃ s, Located c s p ∧ a.issue s p.kind ∧ (p.kind = .missingRecord ∨ ∃ t, p.kind = .limit t)) ∨
    (∃ child, a.needs child ∧ child.state = c.st ∧ child.run d = .error p) ∨ ReturnFailure c.st a p

variable {a : Requirements α} {r : Except Problem α}

theorem Accounts.pure (x : α) : Accounts d c (Pure.pure x) (Pure.pure x) := by
  constructor
  · intro y h; cases h
    exact ⟨rfl,fun _ _ h => False.elim h,fun _ h => False.elim h⟩
  · exact fun h g => Eq.trans h (Eq.symm g)
  · intro p h; contradiction

theorem Accounts.bind {f : α → Requirements β} {g : α → Except Problem β}
    (left : Accounts d c a r) (right : ∀ x, Accounts d c (f x) (g x)) :
    Accounts d c (a >>= f) (r >>= g) := by
  constructor
  · intro y pass
    obtain ⟨x,h,t⟩ := splitRun pass
    obtain ⟨hx,clear,first⟩ := left.ok h
    obtain ⟨hy,clear',last⟩ := (right x).ok t
    refine ⟨⟨x,hx,hy⟩,?_,?_⟩
    · rintro s k (why | ⟨z,hz,why⟩)
      · exact clear s k why
      cases left.unique hx hz
      exact clear' s k why
    · rintro child (edge | ⟨z,hz,edge⟩)
      · exact first child edge
      cases left.unique hx hz
      exact last child edge
  · rintro y z ⟨x,hx,hy⟩ ⟨u,hu,hz⟩
    cases left.unique hx hu
    exact (right x).unique hy hz
  · intro p fail
    rcases failedBind fail with first | ⟨x,h,last⟩
    · rcases left.bad first with ⟨s,loc,why,k⟩ | ⟨v,edge,st,err⟩ | ret
      · exact .inl ⟨s,loc,.inl why,k⟩
      · exact .inr (.inl ⟨v,.inl edge,st,err⟩)
      exact .inr (.inr (ret.map (fun _ => Or.inl) (fun _ _ => Or.inl)))
    have hx := (left.ok h).1
    rcases (right x).bad last with ⟨s,loc,why,k⟩ | ⟨v,edge,st,err⟩ | ret
    · exact .inl ⟨s,loc,.inr ⟨x,hx,why⟩,k⟩
    · exact .inr (.inl ⟨v,.inr ⟨x,hx,edge⟩,st,err⟩)
    exact .inr (.inr (ret.map (fun _ h => .inr ⟨x,hx,h⟩) (fun _ _ h => .inr ⟨x,hx,h⟩)))

/-- A pure lookup fixes the signature used by its continuation. -/
theorem Accounts.afterPure {x : α} {f : α → Requirements β} {g : α → Except Problem β}
    (rest : Accounts d c (f x) (g x)) :
    Accounts d c (Pure.pure x >>= f) (Pure.pure x >>= g) := by
  simp only [pure_bind]
  constructor
  · intro y pass
    obtain ⟨hy,clear,children⟩ := rest.ok pass
    refine ⟨⟨x,rfl,hy⟩,?_,?_⟩
    · rintro s k (bad | ⟨z,rfl,bad⟩)
      · contradiction
      exact clear s k bad
    rintro child (edge | ⟨z,rfl,edge⟩)
    · contradiction
    exact children _ edge
  · rintro y z ⟨_,rfl,hy⟩ ⟨_,rfl,hz⟩
    exact rest.unique hy hz
  · intro p fail
    rcases rest.bad fail with ⟨s,loc,why,k⟩ | ⟨v,edge,st,err⟩ | ret
    · exact .inl ⟨s,loc,.inr ⟨x,rfl,why⟩,k⟩
    · exact .inr (.inl ⟨v,.inr ⟨x,rfl,edge⟩,st,err⟩)
    exact .inr (.inr (ret.map (fun _ h => .inr ⟨x,rfl,h⟩) (fun _ _ h => .inr ⟨x,rfl,h⟩)))

theorem Accounts.loop {xs : List α} {b : β} {f : α → β → Requirements (ForInStep β)}
    {g : α → β → Except Problem (ForInStep β)}
    (each : ∀ x y, Accounts d c (f x y) (g x y)) :
    Accounts d c (forIn xs b f) (forIn xs b g) := by
  induction xs generalizing b with
  | nil => rw [List.forIn_nil,List.forIn_nil]; exact .pure _
  | cons x xs ih =>
    rw [List.forIn_cons,List.forIn_cons]
    apply Accounts.bind (each x b)
    intro step
    cases step with
    | done => exact .pure _
    | yield => exact ih

def fault (s : Span) (k : Kind) : Requirements α :=
  ⟨fun _ => False,fun z why => z = s ∧ why = k,fun _ => False⟩

def require (x : Child) : Requirements Unit :=
  ⟨fun _ => True, fun _ _ => False, (· = x)⟩

theorem Accounts.child {x : Child} (same : x.state = c.st) :
    Accounts d c (require x) (x.run d) := by
  constructor
  · rintro ⟨⟩ h
    refine ⟨trivial,fun _ _ why => False.elim why,?_⟩
    intro y eq
    change y = x at eq
    exact eq.symm ▸ h
  · exact fun _ _ => Subsingleton.elim _ _
  · exact fun h => .inr (.inl ⟨x,rfl,same,h⟩)

theorem Accounts.fault {s k msg} (valid : k = Kind.missingRecord ∨ ∃ t, k = .limit t) :
    Accounts d c (fault (α := α) s k) (.error ⟨k,c.unit,c.key,s,msg⟩) := by
  constructor
  · intro x h; contradiction
  · exact fun h => False.elim h
  · intro p h
    cases h
    exact .inl ⟨_,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,valid⟩

def room (s : Span) (n : Nat) : Requirements Unit :=
  if n = 0 then fault s (.limit .bodyFuel) else done ()

theorem Accounts.budget {s n msg} : Accounts d c (room s n) (budget c s n msg) := by
  cases n with
  | zero => exact Accounts.fault (.inr ⟨_,rfl⟩)
  | succ => exact .pure ()

def shape (c : ScanCx) (s : Span) (t : Check.Ty) : Requirements Unit :=
  ⟨fun _ => True,fun z k => z = s ∧ Diagnosis c.st t k,fun _ => False⟩

theorem Accounts.layout {s t} : Accounts d c (shape c s t) (layout c s t) := by
  constructor
  · intro u h
    refine ⟨trivial,?_,fun _ edge => False.elim edge⟩
    rintro z k ⟨rfl,why⟩
    simp only [BodyLimits.layout,why.missing,Option.isNone_none,↓reduceIte] at h
    obtain ⟨_,_,bad⟩ := splitRun h
    contradiction
  · exact fun _ _ => Subsingleton.elim _ _
  · intro p bad
    obtain ⟨loc,why⟩ := layoutFailure bad
    refine .inl ⟨_,loc,⟨rfl,why⟩,?_⟩
    rcases why.kinds with miss | ⟨t,eq,_⟩
    · exact .inl miss
    exact .inr ⟨t,eq⟩

/-- The same traversal has two interpretations. Source rules use no
recursion depth and never run children. The scan uses the actual
child visitors at the next smaller depth. -/
structure Ops (c : ScanCx) (M : Type → Type) where
  limit : {α : Type} → Span → BodyLimits.Tag → String → M α
  absent : {α : Type} → Span → String → M α
  pay : Span → Nat → String → M Unit
  check : Span → Check.Ty → M Unit
  returned : ScanCx → Nat → Block → Check.Ty → M Unit
  ask : (x : Child) → x.state = c.st → M Unit

def returnPlan (a : ScanCx) (n : Nat) (body : Block) (r : Check.Ty) : Requirements Unit :=
  let .mk _ e _ := body
  ⟨fun _ => True, fun s k => s = e.sp ∧ k = .limit .natDepth ∧
    a.wantAtRec a.unit e.sp = none ∧ natNested r = true ∧
    ∃ src, typed a e.sp = some src ∧ Comparison 64 src r,
   (· = .job a n (.block false body))⟩

def source (c : ScanCx) : Ops c Requirements where
  limit := fun s tag _ => fault s (.limit tag)
  absent := fun s _ => fault s .missingRecord
  pay := fun s n _ => room s n
  check := shape c
  returned := returnPlan
  ask := fun x _ => require x

def actual (d : Nat) (c : ScanCx) : Ops c (Except Problem) where
  limit := stop c
  absent := missing c
  pay := budget c
  check := layout c
  returned := fun a n b r => do
    visit d a n (.block false b)
    BodyLimits.checkReturn a r b
  ask := fun x _ => x.run d

theorem Accounts.limit {s tag msg} :
    Accounts d c ((source c).limit (α := α) s tag msg) ((actual d c).limit s tag msg) :=
  Accounts.fault (.inr ⟨_,rfl⟩)

theorem Accounts.absent {s msg} :
    Accounts d c ((source c).absent (α := α) s msg) ((actual d c).absent s msg) :=
  Accounts.fault (.inl rfl)

theorem Accounts.pay {s n msg} :
    Accounts d c ((source c).pay s n msg) ((actual d c).pay s n msg) :=
  Accounts.budget

theorem Accounts.check {s t} :
    Accounts d c ((source c).check s t) ((actual d c).check s t) :=
  Accounts.layout

theorem Accounts.ask {x} {eq : x.state = c.st} :
    Accounts d c ((source c).ask x eq) ((actual d c).ask x eq) :=
  Accounts.child eq

variable {s : Span}

theorem stopped {tag msg} {f : α → Requirements β} {g : α → Except Problem β} :
    Accounts d c ((source c).limit s tag msg >>= f) ((actual d c).limit s tag msg >>= g) := by
  constructor
  · intro x h; contradiction
  · rintro _ _ ⟨_,h,_⟩; exact False.elim h
  · intro p h; cases h
    exact .inl ⟨_,⟨rfl,rfl,rfl⟩,.inl ⟨rfl,rfl⟩,.inr ⟨_,rfl⟩⟩

theorem noRecord {msg} {f : α → Requirements β} {g : α → Except Problem β} :
    Accounts d c ((source c).absent s msg >>= f) ((actual d c).absent s msg >>= g) := by
  constructor
  · intro x h; contradiction
  · rintro _ _ ⟨_,h,_⟩; exact False.elim h
  · intro p h; cases h
    exact .inl ⟨_,⟨rfl,rfl,rfl⟩,.inl ⟨rfl,rfl⟩,.inl rfl⟩

theorem branch {p : Prop} [Decidable p] {a b : Requirements α} {x y : Except Problem α}
    (yes : Accounts d c a x) (no : Accounts d c b y) :
    Accounts d c (if p then a else b) (if p then x else y) := by split <;> assumption

end Requirements

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
