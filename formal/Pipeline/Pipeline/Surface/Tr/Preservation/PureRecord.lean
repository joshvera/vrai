import Pipeline.Surface.Tr.Preservation.PureSites

/-! # Experimental #249, return layouts for scalar choices

A record starts at the branch's supplied position. Its end, constructor,
field label and payload are independent sites. The literal may occupy a
span of its own width. The local identifier x occupies one byte.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
open _root_.Surface _root_.Surface.Check ChoiceList LocalTail
open Mixed (save write)

structure RecordSite where
  hi : Nat
  owner : Nat
  label : Nat

namespace RecordSite
variable (r : RecordSite)

def standard (lo : Nat) : RecordSite := ⟨lo+10,lo,lo+4⟩

def make (lo : Nat) (v : SExpr) : SExpr :=
  .mk (.struct (Witness.path "S" r.owner) [] [(Witness.ident "n" r.label,some v)] none)
    ⟨lo,r.hi⟩

def read (lo pos : Nat) := r.make lo (Witness.ref "x" pos)
def literal (lo : Nat) (site : Span) := r.make lo (.mk (.int 1) site)

def types (lo : Nat) (site : Span) : TypeWrites :=
  [(⟨lo,r.hi⟩,.state),(site,.number)]

def localWrites (lo pos : Nat) : Writes :=
  ⟨r.types lo ⟨pos,pos+1⟩,[(⟨pos,pos+1⟩,"x")]⟩

structure Room (lo : Nat) (site : Span) : Prop where
  inside : Syntax.Inside ⟨lo,r.hi⟩ site
  later : lo < site.lo

variable {r} {lo pos : Nat} {site : Span} {s : Schema} {h : Header} {id : Nat} {st : St}

theorem room {outer k} (loc : Syntax.Located outer (r.make lo (.mk k site))) :
    r.Room lo site :=
  ⟨loc.tight.one_field.1,loc.one_field.2⟩

theorem standard_room (lo : Nat) : (standard lo).Room lo ⟨lo+7,lo+8⟩ := by
  constructor <;> simp [standard,Syntax.Inside]

theorem Room.width (a : r.Room lo site) : lo < r.hi :=
  Nat.lt_of_lt_of_le (Nat.lt_trans a.later a.inside.2.1) a.inside.2.2

theorem Room.range (a : r.Room lo site) : Mixed.Range ⟨lo,r.hi⟩ (r.types lo site) :=
  Mixed.enclose (Mixed.atom a.inside.2.1 .number) a.inside (.inl a.later) (mark := .state)

theorem Room.local_fit (a : r.Room lo ⟨pos,pos+1⟩) :
    Fits ⟨lo,r.hi⟩ (r.localWrites lo pos) :=
  ⟨a.range,List.forall_mem_singleton.mpr a.inside,List.pairwise_singleton _ _⟩

theorem Room.literal_step (a : r.Room lo site) (d : Nat)
    (slots : Recording.Slots s h id st (r.types lo site)) :
    (stepAt (d+8) (r.literal lo site) (.def_ id)).run st =
      .ok ((),save id (headerKey h) st (r.types lo site)) := by
  let recd : IntRecord := ⟨Witness.ident "S" r.owner,(Witness.path "S" r.owner).span,
    Witness.ident "n" r.label,1,site,⟨lo,r.hi⟩⟩
  have f := slots.ready.fresh
  have run := recd.expr_ok d (id := id) slots.plain slots.owner (slots.ready.scalar.slot slots.fields)
    (f _ (.tail _ (.head _))) (f _ (.head _)) a.later
  change (stepAt (d+8) recd.term (.def_ id)).run st = _
  rw [stepAt]
  simp only [IntRecord.term,Expr.k] at run ⊢
  rw [actionCallAt]
  simp only [Expr.k,StateT.run_bind,StateT.run_pure,pure_bind,run]
  rfl

theorem Room.read_step (a : r.Room lo ⟨pos,pos+1⟩) (d : Nat)
    (x : (st.body.scopes.findSome? fun sc => sc.lookup "x") = some (.int,.none))
    (slots : Recording.Slots s h id st (r.types lo ⟨pos,pos+1⟩)) :
    (stepAt (d+9) (r.read lo pos) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st (r.types lo ⟨pos,pos+1⟩) [(⟨pos,pos+1⟩,"x")]) := by
  let recd : IntRecord := ⟨Witness.ident "S" r.owner,(Witness.path "S" r.owner).span,
    Witness.ident "n" r.label,0,⟨pos,pos+1⟩,⟨lo,r.hi⟩⟩
  have f := slots.ready.fresh
  have run := recd.local_expr_ok d (Witness.ident "x" pos) ⟨pos,pos+1⟩
    (id := id) slots.plain slots.owner (slots.ready.scalar.slot slots.fields) x
    (f _ (.tail _ (.head _))) (f _ (.head _)) a.later
  change (stepAt (d+9) (recd.localTerm (Witness.ident "x" pos) ⟨pos,pos+1⟩) (.def_ id)).run st = _
  rw [stepAt]
  simp only [IntRecord.localTerm,Expr.k] at run ⊢
  rw [actionCallAt]
  simp only [Expr.k,StateT.run_bind,StateT.run_pure,pure_bind,run,Recording.ok_bind]
  cases syn : st.synthetic <;>
    simp [recd,IntRecord.written,write,save,Mixed.locals,types,saveType,saveLocal,syn] <;> rfl

end RecordSite
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
