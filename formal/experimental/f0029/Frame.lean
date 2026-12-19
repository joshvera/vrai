import Surface.Syntax

namespace F0029.Frame
open Surface

structure Ref where
  owner : Ident
  member : Ident
  pathSpan : Span
  span : Span

def Ref.key (r : Ref) := (r.owner.text, r.member.text)

structure Slot where
  keySpan : Span
  span : Span

/-- Absence carries no synthetic source span. The default deadlock
policy is true, including when the invariant list is absent. -/
inductive Tail where
  | plain
  | named (properties : Slot) (invs : List Ref) (listSpan : Span)
  | explicit (properties : Slot) (invs : List Ref) (listSpan : Span)
      (policy : Slot) (deadlock : Bool) (flagSpan : Span)

structure Header where
  carrier : Ident
  labels : List Ident
  atomSpan : Span
  initial : Slot
  init : Ref
  step : Slot
  next : Ref
  tail : Tail

def Header.invs (h : Header) : List Ref :=
  match h.tail with
  | .plain => []
  | .named _ rs _ | .explicit _ rs .. => rs

def Header.deadlock (h : Header) : Bool :=
  match h.tail with
  | .explicit _ _ _ _ flag _ => flag
  | _ => true

inductive Failure where
  | unsupported
  | order (index : Nat) (span : Span) (expected actual : String)
  deriving BEq

def Ref.expr (r : Ref) : Expr := .mk (.path ⟨[r.owner,r.member], r.pathSpan⟩) r.span

def Slot.entry (s : Slot) (key : String) (e : Expr) : ModelEntry :=
  .set ⟨key, s.keySpan⟩ e s.span

def Slot.properties (slot : Slot) (rs : List Ref) (sp : Span) :=
  slot.entry "invariants" (.mk (.seq (rs.map Ref.expr)) sp)

def Tail.entries : Tail → List ModelEntry
  | .plain => []
  | .named p rs sp => [p.properties rs sp]
  | .explicit p rs sp d b flag =>
    [p.properties rs sp, d.entry "deadlock" (.mk (.bool b) flag)]

/-- Reconstruct exactly the raw entries, including duplicates, spans
and absent defaults. -/
def Header.entries (h : Header) : List ModelEntry :=
  .atoms h.carrier h.labels h.atomSpan :: h.initial.entry "init" h.init.expr ::
  h.step.entry "next" h.next.expr :: h.tail.entries

def ref? : Expr → Option Ref
  | .mk (.path ⟨[a,b],p⟩) s => some ⟨a,b,p,s⟩
  | _ => none

def refs? : List Expr → Option (List Ref)
  | [] => some []
  | e :: es => do return (← ref? e) :: (← refs? es)

def readTail : List ModelEntry → Except Failure Tail
  | [] => .ok .plain
  | [.set p (.mk (.seq rs) u) d] =>
    if p.text ≠ "invariants" then .error (.order 3 d "invariants" p.text)
    else match refs? rs with
    | some invs => .ok (.named ⟨p.span,d⟩ invs u)
    | none => .error .unsupported
  | [.set p (.mk (.seq rs) u) d,.set z (.mk (.bool flag) v) e] =>
    if p.text ≠ "invariants" then .error (.order 3 d "invariants" p.text)
    else if z.text ≠ "deadlock" then .error (.order 4 e "deadlock" z.text)
    else match refs? rs with
    | some invs => .ok (.explicit ⟨p.span,d⟩ invs u ⟨z.span,e⟩ flag v)
    | none => .error .unsupported
  | _ => .error .unsupported

def read : List ModelEntry → Except Failure Header
  | .atoms t labels a :: .set i x b :: .set n y c :: rest =>
    if i.text ≠ "init" then .error (.order 1 b "init" i.text)
    else if n.text ≠ "next" then .error (.order 2 c "next" n.text)
    else match ref? x, ref? y, readTail rest with
    | some init, some next, .ok tail =>
      .ok ⟨t,labels,a,⟨i.span,b⟩,init,⟨n.span,c⟩,next,tail⟩
    | _,_,.error e => .error e
    | _,_,_ => .error .unsupported
  | _ => .error .unsupported

def named (items : List Item) (name : String) : List ModelItem :=
  items.filterMap fun
    | .model m => if m.name.text = name then some m else none
    | _ => none

def select (g : Graph) (name : String) : Except Failure Header :=
  match g.files with
  | [f] =>
    if f.path ≠ g.entry then .error .unsupported
    else match named f.ast.items name with
      | [m] => if m.base.isNone then read m.entries else .error .unsupported
      | _ => .error .unsupported
  | _ => .error .unsupported

theorem ref_iff : ref? e = some r ↔ e = r.expr := by
  constructor
  · intro h
    unfold ref? at h
    split at h <;> try contradiction
    cases Option.some.inj h
    rfl
  · rintro rfl
    rfl

theorem refs_iff : refs? es = some rs ↔ es = rs.map Ref.expr := by
  constructor
  · induction es generalizing rs with
    | nil =>
      intro h
      cases Option.some.inj h
      rfl
    | cons e es ih =>
      intro h
      obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tail, ht, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      rw [ref_iff.mp hr, ih ht]
      rfl
  · rintro rfl
    induction rs with
    | nil => rfl
    | cons r rs ih => simp [refs?, ih, ref?, Ref.expr]

theorem tail_iff : readTail xs = .ok t ↔ xs = t.entries := by
  constructor
  · intro ok
    unfold readTail at ok
    split at ok
    · cases ok; rfl
    · split at ok <;> try contradiction
      split at ok <;> try contradiction
      rename_i key _ rs eq
      cases Except.ok.inj ok
      simp at key
      rw [refs_iff.mp eq]
      simp [Tail.entries, Slot.properties, Slot.entry, ← key]
    · split at ok <;> try contradiction
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      rename_i key policy _ rs eq
      cases Except.ok.inj ok
      simp at key policy
      rw [refs_iff.mp eq]
      simp [Tail.entries, Slot.properties, Slot.entry, ← key, ← policy]
    · contradiction
  · rintro rfl
    have round (rs : List Ref) := (refs_iff (es := rs.map Ref.expr) (rs := rs)).mpr rfl
    cases t <;> simp [Tail.entries, Slot.properties, Slot.entry, readTail, round]

theorem read_iff : read xs = .ok h ↔ xs = h.entries := by
  constructor
  · intro ok
    unfold read at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i first second _ _ _ l r tail hl hr ht
    cases Except.ok.inj ok
    simp at first second
    rw [ref_iff.mp hl, ref_iff.mp hr, tail_iff.mp ht]
    simp [Header.entries, Slot.entry, ← first, ← second]
  · rintro rfl
    simp [Header.entries, Slot.entry, read, (tail_iff (xs := h.tail.entries) (t := h.tail)).mpr rfl,
      ref?, Ref.expr]

def Source (g : Graph) (name : String) (h : Header) : Prop :=
  ∃ f m, g.files = [f] ∧ f.path = g.entry ∧ named f.ast.items name = [m] ∧
    m.base = none ∧ m.entries = h.entries

theorem select_iff : select g name = .ok h ↔ Source g name h := by
  constructor
  · intro ok
    unfold select at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i f files path _ m names base
    exact ⟨f, m, files, by simpa using path, names, Option.isNone_iff_eq_none.mp base, read_iff.mp ok⟩
  · rintro ⟨f, m, files, path, names, base, es⟩
    simp [select, files, path, names, base, read_iff.mpr es]

/-- The output carries the exact source occurrence, indexed by input
and name. No Rust verdict metadata or checker state is consulted. -/
structure Checked (g : Graph) (name : String) where
  header : Header
  origin : Source g name header

def produce (g : Graph) (name : String) : Except Failure (Checked g name) :=
  match eq : select g name with
  | .ok h => .ok ⟨h, select_iff.mp eq⟩
  | .error err => .error err

theorem produce_iff : (∃ c, produce g name = .ok c ∧ c.header = h) ↔ Source g name h := by
  constructor
  · rintro ⟨c, _, rfl⟩
    exact c.origin
  · intro src
    unfold produce
    split
    · rename_i out eq
      exact ⟨_, rfl, Except.ok.inj (eq.symm.trans (select_iff.mpr src))⟩
    · rename_i err eq
      rw [select_iff.mpr src] at eq
      contradiction

theorem Checked.request (c : Checked g name) (index : Nat) :
    ∃ f m, g.files = [f] ∧ .model m ∈ f.ast.items ∧ m.name.text = name ∧
      ((m.entries[3]? = none ∧ c.header.invs = []) ∨
        ∃ slot sp es, m.entries[3]? = some (Slot.entry slot "invariants" (.mk (.seq es) sp)) ∧
          es[index]? = (c.header.invs[index]?).map Ref.expr) := by
  obtain ⟨f, m, files, _, names, _, entries⟩ := c.origin
  have hit : m ∈ named f.ast.items name := by simp [names]
  obtain ⟨item, mem, test⟩ := List.mem_filterMap.mp hit
  cases item <;> try contradiction
  dsimp only at test
  split at test <;> try contradiction
  rename_i same
  cases Option.some.inj test
  refine ⟨f, _, files, mem, same, ?_⟩
  rw [entries]
  unfold Header.entries Header.invs
  cases c.header.tail with
  | plain => exact .inl ⟨rfl,rfl⟩
  | named p rs sp | explicit p rs sp _ _ _ =>
    exact .inr ⟨p,sp,rs.map Ref.expr,rfl,List.getElem?_map⟩

end F0029.Frame
