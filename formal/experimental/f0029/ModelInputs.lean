import Frame

namespace F0029.Frame
open Surface

structure Binding where
  id : Ident
  expr : Expr
  span : Span

def Binding.entry (b : Binding) := ModelEntry.const b.id b.expr b.span

def bindings : List ModelEntry → List Binding × List ModelEntry
  | .const k e s :: es => (⟨k,e,s⟩ :: (bindings es).1,(bindings es).2)
  | es => ([],es)

theorem bindings_exact (es : List ModelEntry) :
    es = (bindings es).1.map Binding.entry ++ (bindings es).2 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e <;> try rfl
    exact congrArg (List.cons _) ih

structure Assumption where
  id : Ident
  pathSpan : Span
  span : Span

def Assumption.expr (a : Assumption) : Expr := .mk (.path ⟨[a.id],a.pathSpan⟩) a.span

inductive Assumptions where
  | absent
  | one (slot : Slot) (ref : Assumption)
  | many (slot : Slot) (refs : List Assumption) (span : Span)

def Assumptions.refs : Assumptions → List Assumption
  | .absent => []
  | .one _ r => [r]
  | .many _ rs _ => rs

def Assumptions.entries : Assumptions → List ModelEntry
  | .absent => []
  | .one s r => [s.entry "assumptions" r.expr]
  | .many s rs sp => [s.entry "assumptions" (.mk (.seq (rs.map Assumption.expr)) sp)]

def closedRefs : List Expr → Option (List Assumption)
  | [] => some []
  | .mk (.path ⟨[x],p⟩) s :: rest => do return ⟨x,p,s⟩ :: (← closedRefs rest)
  | _ => none

theorem closed_exact (h : closedRefs es = some rs) : es = rs.map Assumption.expr := by
  induction es using closedRefs.induct generalizing rs with
  | case1 => cases Option.some.inj h; rfl
  | case3 => simp_all [closedRefs]
  | case2 _ _ _ _ ih =>
    obtain ⟨xs,hx,eq⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj eq
    rw [ih hx]
    rfl

structure Input where
  domains : List Domain
  given : List Binding
  initial : Slot
  init : Ref
  step : Slot
  next : Ref
  assumptions : Assumptions
  tail : Tail

def Input.labels (h : Input) := h.domains.head?.map Domain.labels |>.getD []
def Input.invs (h : Input) : List Ref := match h.tail with
  | .plain => []
  | .named _ rs _ | .explicit _ rs .. => rs
def Input.deadlock (h : Input) : Bool := match h.tail with
  | .explicit _ _ _ _ b _ => b
  | _ => true

def Input.entries (h : Input) : List ModelEntry :=
  h.domains.map Domain.entry ++ (h.given.map Binding.entry ++
    h.initial.entry "init" h.init.expr :: h.step.entry "next" h.next.expr ::
      (h.assumptions.entries ++ h.tail.entries))

def readClaims : List ModelEntry → Option (Assumptions × Tail)
  | .set id e sp :: rest => do
    if id.text = "assumptions" then
      let t ← (readTail 0 rest).toOption
      match e with
      | .mk (.path ⟨[x],p⟩) s => return (.one ⟨id.span,sp⟩ ⟨x,p,s⟩,t)
      | .mk (.seq xs) s => return (.many ⟨id.span,sp⟩ (← closedRefs xs) s,t)
      | _ => none
    return (.absent,← (readTail 0 (.set id e sp :: rest)).toOption)
  | [] => some (.absent,.plain)
  | _ => none

theorem claims_exact (h : readClaims xs = some (a,t)) :
    xs = a.entries ++ t.entries := by
  have inv {xs t} (ht : (readTail 0 xs).toOption = some t) : xs = t.entries := by
    apply (tail_iff _).mp
    cases he : readTail 0 xs <;> simp [he,Except.toOption] at ht
    rw [ht]
  unfold readClaims at h
  split at h
  · split at h
    · rename_i key
      obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
      split at h <;> try contradiction
      · cases Option.some.inj h
        simp [Assumptions.entries,Assumption.expr, Slot.entry, inv hv, ← key]
      · obtain ⟨rs,hr,h⟩ := Option.bind_eq_some_iff.mp h
        cases Option.some.inj h
        simp [Assumptions.entries, Slot.entry, inv hv, closed_exact hr, ← key]
    · obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      exact inv hv
  · cases Option.some.inj h; rfl
  · contradiction

def parseInput (es : List ModelEntry) : Option Input := do
  let (ds,left) := domains es
  let (bs,.set i x p :: .set n y q :: rest) := bindings left | none
  guard (i.text == "init" && n.text == "next")
  let (a,t) ← readClaims rest
  return ⟨ds,bs,⟨i.span,p⟩,← ref? x,⟨n.span,q⟩,← ref? y,a,t⟩

theorem input_exact (h : parseInput es = some u) : es = u.entries := by
  have hd := domains_exact es
  have hb := bindings_exact (domains es).2
  unfold parseInput at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i eq
  obtain ⟨_,keys,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨a,t⟩,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,hi,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,hn,h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  simp [guard] at keys
  rw [eq] at hb
  exact hd.trans (congrArg (_ ++ ·) (hb.trans (by
    simp [Slot.entry, ref_iff.mp hi, ref_iff.mp hn, claims_exact ha,
      ← keys.1, ← keys.2])))

def selectInput (g : Graph) (name : String) : Option Input := do
  let f :: _ := g.files | none
  guard (f.path == g.entry)
  let [m] := named f.ast.items name | none
  guard m.base.isNone
  parseInput m.entries

structure Selected (g : Graph) (name : String) where
  header : Input
  origin : selectInput g name = some header

theorem Selected.exact (s : Selected g name) :
    ∃ f rest m, g.files = f :: rest ∧ f.path = g.entry ∧ named f.ast.items name = [m] ∧
      m.base = none ∧ m.entries = s.header.entries := by
  have h := s.origin
  unfold selectInput at h
  split at h <;> try contradiction
  obtain ⟨_,path,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  obtain ⟨_,base,h⟩ := Option.bind_eq_some_iff.mp h
  simp [guard] at path base
  exact ⟨_,_,_,by assumption,path,by assumption,base,input_exact h⟩

theorem Selected.single (s : Selected g name) (one : g.files.length = 1) :
    ∃ f m, g.files = [f] ∧ f.path = g.entry ∧ named f.ast.items name = [m] ∧
      m.base = none ∧ m.entries = s.header.entries := by
  obtain ⟨f,rest,m,eq,h⟩ := s.exact
  simp [eq] at one
  exact ⟨f,m,by rwa [one] at eq,h⟩

end F0029.Frame
