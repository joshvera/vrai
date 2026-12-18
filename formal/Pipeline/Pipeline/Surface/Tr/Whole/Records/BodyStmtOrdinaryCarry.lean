import Pipeline.Surface.Tr.Whole.Records.BodyStmtOrdinaryVisit

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory.Slots (Mode)

variable {k : Focus} {s t : St} {α : Type} [Support α]

/-- For the whole selected block, only propagate declaration provenance
and mode. Its individual disjoint children will be checked with the
ordinary slot watched again. -/
def muted (k : Focus) (s : St) : Focus :=
  ⟨{k.key with watch := false},Mode.ofState s,false⟩

theorem mutedOff : ¬ (muted k s).live := by simp [muted,Focus.live]

theorem Tables.mute (h : Tables k s) : State (muted k s) s :=
  ⟨⟨h.names,h.consts,h.structs,h.types,h.impls,h.builtin,h.model,h.specs,h.calls,h.files⟩,
    rfl,fun bad => by contradiction⟩

theorem recover (h : State (muted k s) t) : Tables k t :=
  ⟨h.names,h.consts,h.structs,h.types,h.impls,h.builtin,h.model,h.specs,h.calls,h.files⟩

def Carries (s t : St) := ∀ k, Tables k s → Tables k t

theorem carry {f : M α} {a} (run : f.run s = .ok (a,t))
    (ok : ∀ k, Safe (muted k s) f) : Carries s t :=
  fun k h => recover ((ok k) h.mute run).1

theorem mutedExpr {e : Expr} : Good (muted k s) e := .inr (fun l => (mutedOff l).elim)

theorem mutedTy {x : TypeExpr} : Good (muted k s) x := .source (fun l => (mutedOff l).elim)

theorem mutedStmt {x : Stmt} : Good (muted k s) x := by
  cases x
  · exact ⟨fun _ _ => mutedTy,mutedExpr⟩
  · exact mutedExpr
  · exact mutedExpr

theorem selectedBlock {q : BodyHistory.Block} (h : State k q.start)
    (run : (BodyHistory.checkBlock q.sig q.item).run q.start = .ok ((),t))
    (miss : k.key.stored t) : State k t := by
  have good : Good (muted k q.start) q.item.body := .inl (fun l => (mutedOff l).elim)
  have done := (Safe.checkedBlock (q := q) good h.toTables.mute run).1
  exact ⟨recover done, done.mode.trans h.mode,miss⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
