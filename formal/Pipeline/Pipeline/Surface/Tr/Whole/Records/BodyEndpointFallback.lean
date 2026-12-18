import Pipeline.Surface.Tr.Whole.Records.BodyEndpointSlots

/-! F0019, #440. Ordinary endpoint reads try the empty specialization
key before consulting the ordinary table. Neither queued methods nor
synthetic law bodies can install entries under that key. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records
open _root_.Surface
namespace BodyHistory.Slots

private theorem syntheticKey (s : Check.St) (u : Nat) (o : Option Ident) (f : FnItem)
    (iface : Option _root_.Surface.Path) (on : Check.lawCopy o f = true) :
    Pass.key s u (o,iface,f) ≠ "" := by
  have h := Pass.keyRun {s with cur := u} (o,iface,f)
  change (Check.callableKey o f iface).run _ = .ok (Pass.key s u (o,iface,f),_) at h
  cases o with
  | none =>
    have eq : Pass.key s u (none,iface,f) = s.units[u]!.pre ++ f.name.text := by rfl
    rw [eq]
    intro empty
    rw [Check.lawCopy,(String.append_eq_empty_iff.mp empty).2] at on
    contradiction
  | some o =>
    cases iface with
    | none =>
      have eq : Pass.key s u (some o,none,f) = s.units[u]!.pre ++ s!"{o.text}::{f.name.text}" := by rfl
      rw [eq]
      intro empty
      exact Index.Good.qualifiedKey _ _ (String.append_eq_empty_iff.mp empty).2
    | some p =>
      rw [Check.callableKey] at h
      obtain ⟨owner,_,_,h⟩ := bindRun h
      obtain ⟨i,_,_,endRun⟩ := bindRun h
      intro empty
      exact Index.Good.qualifiedKey (Check.implOwner owner i) f.name.text
        ((Prod.mk.inj (Except.ok.inj endRun)).1.trans empty)

variable {g : Graph} {m : String} {st : Check.St} {w : History g m st}
  {v : Visit} {q : Block}

theorem specializedOwner (mem : v ∈ w.visits) (hit : blockAt v = some q) :
    (localMode v.job q.key).owner ≠ some "" := by
  intro bad
  have empty := forcedKey bad
  have job := (Index.snapshots w v mem).2
  cases eq : v.job with
  | instanceOf mb =>
    rw [eq] at job
    change Index.Good (Index.extent v.before) mb at job
    let a := v.job.localState v.before
    have read : lookup v = .ok (mb.key,signature (a.callables.get? mb.key),a) := by
      unfold lookup a
      rw [eq]
      rfl
    exact job.2 ((lineBlock read hit).1.symm.trans empty)
  | ordinary u h =>
    obtain ⟨o,iface,f⟩ := h
    rw [eq] at bad
    have on : Check.lawCopy o f = true := by
      cases law : Check.lawCopy o f
      · simp [localMode,Mode.owner,law] at bad
      · rfl
    let a := {v.before with cur := u}
    let name := Pass.key a u (o,iface,f)
    have read : lookup v = .ok (name,signature (a.callables.get? name),a) := by
      have key : (Check.callableKey o f iface).run a = .ok (name,a) := Pass.keyRun a (o,iface,f)
      rw [lookup,eq]
      dsimp only [Job.key,Job.localState]
      rw [key]
      rfl
    exact syntheticKey a u o f iface on ((lineBlock read hit).1.symm.trans empty)

/-- Before the first body visit, even a lazily instantiated header
checks its types in declaration scope. Reserve any future owner. -/
theorem declarationSlots (p : Phases w) (key : String) (u : Nat) (sp : Span) :
    Rest {reserve key with unit := u, span := sp} p.declared := by
  let r : Address := {reserve key with unit := u, span := sp}
  refine BodyLayout.ConstantRows.setupAway (a := quiet r) p ?_ ?_
  · rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
    refine ⟨Tables.inactive _ (fun _ h => nomatch h.2),rfl,?_,.plain rfl,?_⟩
    · exact ⟨by simp [BodyEntry.recordingStart]; rfl,by simp [BodyEntry.recordingStart]⟩
    · intro name h watch _
      cases watch <;> simp [Watch.empty,BodyEntry.recordingStart]
  · intro _ _ _ _ _
    exact Or.inr fun h => nomatch h.2

/-- Keep a type slot at an arbitrary source address and reserve every
resolution and pattern slot for the same empty key. -/
theorem emptyKey (w : History g m st) (u : Nat) (sp : Span) :
    st.monoTy.get? ("",u,sp.lo,sp.hi) = none ∧ Vacant (some ("",none)) st := by
  obtain ⟨p⟩ := phases w
  have first := declarationSlots p "" u sp
  have post := (sequence p).vacantAt (key := "") (u := u) (pos := sp)
    (fun j mem => ⟨w.completed j mem,fun _ hit => specializedOwner mem hit⟩) first
  exact ⟨post.stored.1,post.vacant⟩
end BodyHistory.Slots

namespace BodyLayout.EndpointRun
variable {g : Graph} {m : String} {c : BodyLimits.ScanCx} {key : String}
  {e : Expr} {d : Nat} {b z : Check.St} {v : Check.V}

/-- The endpoint and its children all use ordinary lookups. A path or
pattern need not share the span of the enclosing expression. -/
theorem ordinaryReads (run : EndpointRun c key e d b z v)
    (hc : Check.checkModel g m true = .ok c.st)
    (off : (z.inMono || z.synthetic) = false) (p : Span) :
    BodyLimits.typed c.toCx p = c.st.tyAt.get? (c.unit,p.lo,p.hi) ∧
    c.toCx.resAtRec c.unit p = c.st.resAt.get? (c.unit,p.lo,p.hi) ∧
    c.toCx.patTyRec c.unit p = c.st.patTy.get? (c.unit,p.lo,p.hi) := by
  obtain ⟨w⟩ := BodyHistory.checkedHistory hc
  obtain ⟨ty,vacant⟩ := BodyHistory.Slots.emptyKey w c.unit p
  have ordinary : c.key = "" := by rw [run.owner,off]; rfl
  unfold BodyLimits.typed Cx.tyAtRec Cx.resAtRec Cx.patTyRec
  simp only [ordinary,ty,vacant.owner,vacant.patterns]
  exact ⟨rfl,rfl,rfl⟩

theorem noShadow (run : EndpointRun c key e d b z v)
    (hc : Check.checkModel g m true = .ok c.st)
    (off : (z.inMono || z.synthetic) = false) :
    c.st.monoTy.get? (c.key,c.unit,e.sp.lo,e.sp.hi) = none := by
  obtain ⟨w⟩ := BodyHistory.checkedHistory hc
  rw [run.owner,off]
  exact (BodyHistory.Slots.emptyKey w c.unit e.sp).1

end BodyLayout.EndpointRun
end Pipeline.Surface.Tr.Fragment.Whole.Records
