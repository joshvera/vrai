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

structure Header where
  carrier : Ident
  labels : List Ident
  atomSpan : Span
  initial : Slot
  init : Ref
  step : Slot
  next : Ref
  properties : Slot
  invs : List Ref
  listSpan : Span
  policy : Slot
  deadlock : Bool
  flagSpan : Span

inductive Failure where
  | unsupported
  | order (index : Nat) (span : Span) (expected actual : String)
  deriving BEq

def Ref.expr (r : Ref) : Expr := .mk (.path ⟨[r.owner,r.member], r.pathSpan⟩) r.span

def Slot.entry (s : Slot) (key : String) (e : Expr) : ModelEntry :=
  .set ⟨key, s.keySpan⟩ e s.span

/-- An independent statement of the exact source entries, including
each occurrence, all original spans and the explicit deadlock policy. -/
def Header.entries (h : Header) : List ModelEntry :=
  [.atoms h.carrier h.labels h.atomSpan,
   h.initial.entry "init" h.init.expr, h.step.entry "next" h.next.expr,
   h.properties.entry "invariants" (.mk (.seq (h.invs.map Ref.expr)) h.listSpan),
   h.policy.entry "deadlock" (.mk (.bool h.deadlock) h.flagSpan)]

def ref? : Expr → Option Ref
  | .mk (.path ⟨[a,b],p⟩) s => some ⟨a,b,p,s⟩
  | _ => none

def refs? : List Expr → Option (List Ref)
  | [] => some []
  | e :: es => do return (← ref? e) :: (← refs? es)

/-- Recognition of the ordered inline frame only. Name resolution,
atom validity and checking each body belong to the next stage. -/
def read : List ModelEntry → Except Failure Header
  | [.atoms t labels a, .set i x b, .set n y c, .set p (.mk (.seq rs) u) d,
     .set z (.mk (.bool flag) v) e] =>
    if i.text ≠ "init" then .error (.order 1 b "init" i.text)
    else if n.text ≠ "next" then .error (.order 2 c "next" n.text)
    else if p.text ≠ "invariants" then .error (.order 3 d "invariants" p.text)
    else if z.text ≠ "deadlock" then .error (.order 4 e "deadlock" z.text)
    else match ref? x, ref? y, refs? rs with
    | some init, some next, some invs =>
      .ok ⟨t,labels,a,⟨i.span,b⟩,init,⟨n.span,c⟩,next,⟨p.span,d⟩,invs,u,⟨z.span,e⟩,flag,v⟩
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

theorem read_iff : read xs = .ok h ↔ xs = h.entries := by
  constructor
  · intro ok
    unfold read at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i first second third fourth _ _ _ l r rs hl hr hs
    cases Except.ok.inj ok
    simp at first second third fourth
    rw [ref_iff.mp hl, ref_iff.mp hr, refs_iff.mp hs]
    simp [Header.entries, Slot.entry, ← first, ← second, ← third, ← fourth]
  · rintro rfl
    simp [Header.entries, Slot.entry, read, (refs_iff (es := h.invs.map Ref.expr) (rs := h.invs)).mpr rfl,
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
    ∃ f m es, g.files = [f] ∧ .model m ∈ f.ast.items ∧ m.name.text = name ∧
      m.entries[3]? = some (c.header.properties.entry "invariants" (.mk (.seq es) c.header.listSpan)) ∧
      es[index]? = (c.header.invs[index]?).map Ref.expr := by
  obtain ⟨f, m, files, _, names, _, entries⟩ := c.origin
  have hit : m ∈ named f.ast.items name := by simp [names]
  obtain ⟨item, mem, test⟩ := List.mem_filterMap.mp hit
  cases item <;> try contradiction
  dsimp only at test
  split at test <;> try contradiction
  rename_i same
  cases Option.some.inj test
  exact ⟨f, _, c.header.invs.map Ref.expr, files, mem, same,
    by rw [entries]; rfl, List.getElem?_map⟩

end F0029.Frame
