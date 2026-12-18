import Pipeline.Surface.Tr.Whole.Records.BodyStmtWant

/-! F0019, #440. Destination frames needed at an initializer. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Want
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory.Slots (Address)

def address (c : Cx) (pos : Span) (owner : Option String) : Address :=
  { unit := c.unit, owner, span := pos, expected := none }

def slot (k : Address) (s : St) : Option Check.Ty :=
  match k.owner with
  | none => s.wantAt.get? (k.unit,k.span.lo,k.span.hi)
  | some name => s.monoWant.get? (name,k.unit,k.span.lo,k.span.hi)

/-- Parameter for the shared quantifier frame. Instantiate interval k
with CommittedInterval (wantPolicy k), whose value side condition is
writesHere k s x.sp → NoDestination v w, and preserve with wantFrame. -/
structure Frame where
  interval : Address → St → St → Prop
  preserve : ∀ {k b z}, interval k b z → slot k z = slot k b

/-- Leave out the initializer's own stamp and expected-type check.
Only a nonterminal needs a frame through its intrinsic body. -/
def Outside (F : Frame) (c : Cx) (d : Nat) (b : St) (x : SExpr)
    (w : Option Check.Ty) (y : V) (z : St) : Prop :=
  ∃ start : St, start.wantAt = ∅ ∧ start.monoWant = ∅ ∧
    ∀ owner, owner = some c.key ∨ owner = none →
      let k := address c x.sp owner
      F.interval k start b ∧ F.interval k z c.st ∧
      (¬ RhsLeaf x → ∀ {i v m}, d = i+2 → BodyExpr.Trace i b x w v m y z → F.interval k b m)

private theorem read {F : Frame} {c : Cx} {sp : Span} {b z : St}
    (runs : ∀ owner, owner = some c.key ∨ owner = none → F.interval (address c sp owner) b z) :
    atState c sp z = atState c sp b := by
  change (slot (address c sp (some c.key)) z).orElse (fun _ => slot (address c sp none) z) =
    (slot (address c sp (some c.key)) b).orElse (fun _ => slot (address c sp none) b)
  rw [F.preserve (runs _ (.inl rfl)),F.preserve (runs _ (.inr rfl))]

theorem Outside.exclude {F : Frame} {c : Cx} {d : Nat} {b z : St} {x : SExpr}
    {w : Option Check.Ty} {y : V} {dst : Check.Ty}
    (frames : Outside F c d b x w y z) (want : c.wantAtRec c.unit x.sp = some dst)
    (source : Origin c d b x w y z dst) : False := by
  obtain ⟨start,ordinary,keyed,runs⟩ := frames
  have prior : atState c x.sp b = none := by
    rw [read (F := F) (b := start) (fun o h => (runs o h).1)]
    simp [atState,Cx.wantAtRec,ordinary,keyed]
  have after : atState c x.sp z = some dst :=
    (read (F := F) (z := c.st) (fun o h => (runs o h).2.1)).symm.trans want
  rcases source with later | ⟨_,earlier | ⟨_,nonleaf,i,v,m,depth,trace,hit⟩⟩
  · exact later after
  · rw [prior] at earlier; contradiction
  · rw [read (F := F) (b := b) (fun o h => (runs o h).2.2 nonleaf depth trace),prior] at hit
    contradiction

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Want
