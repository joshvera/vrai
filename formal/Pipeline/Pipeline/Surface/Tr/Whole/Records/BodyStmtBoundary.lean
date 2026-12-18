import Pipeline.Surface.Tr.Whole.Records.BodyStmtIntervals
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingScope

/-! F0019, #440. Cut the recording pass on either side of the callable
containing a let. The selected RHS may change its own destination. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Want
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.RecordingFrame
open BodyHistory.Slots (Address Focus Good localMode home quiet)
open BodyQuant (wantPolicy)

variable {g : Graph} {m : String} {st u : St} {h : History g m st}
  {v : Visit} {q : BodyHistory.Block} {rs : BodyLimits.RequestRoots st}
  {r : Address} {e : SExpr} {i : Nat}

/-- Both queue drains retain the stamped impl that supplied a method.
Its own signature is usable. Its body cannot occur in the ordinary
headers, even when the method has formula-shaped return syntax. -/
theorem generatedInput (p : Phases h) (selected : BodyLimits.roots st = .ok rs)
    (mem : v ∈ h.visits) (hit : blockAt v = some q)
    (unit : r.unit = home v.job) (cost : Slots.Cost r.span (Slots.bodySites q.item) 1)
    (gen : Slots.generated v.job = true) :
    BodyExpr.Registry.SignatureSupport (quiet r) st ∧
    BodyExpr.Registry.RegisteredBodySupport (quiet r) st ∧
    BodyExpr.Registry.DirectWritesApart (quiet r) h := by
  have inj := BodyLimits.roots_spanInjective selected
  have uniq := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  have row := Slots.lines p uniq mem
  have origin := (BodyExpr.Registry.schedule p (BodyExpr.Registry.registered p)).2
    v (BodyExpr.generatedMember p mem gen)
  obtain ⟨imp,⟨⟨lt,src⟩,stamp⟩,method⟩ := origin
  rw [(row.block _ hit).2.1] at cost
  have apart : ∀ f, f ∈ (Pass.items st (home v.job)).map (·.2.2) →
      Slots.Apart r.span (Slots.bodySites f) :=
    fun _ listed => BodyExpr.headerApart inj lt src method cost stamp listed
  refine ⟨BodyExpr.Registry.entryInputs (k := quiet r) inj lt src method cost unit,?_,?_⟩
  · intro j f listed
    apply Slots.child.block (d := checkDepth)
    intro live
    have same : j = home v.job := live.1.trans unit
    subst j
    exact apart f listed
  · intro a listed block found plain same
    have direct := Sites.directHeader listed plain
    change home a.job = r.unit at same
    rw [same,unit] at direct
    rw [((Slots.lines p uniq listed).block _ found).2.1]
    exact apart _ direct

/-- The exit obligation is only about the sources and mode needed by
the remaining checker calls. It imposes no condition on the slot. -/
def Boundary (h : History g m st) (r : Address) (v : Visit) (q : BodyHistory.Block) : Prop :=
  Active ⟨r,localMode v.job q.key⟩ q.start ∧ Interval r h.source q.start ∧
    ∃ z, (checkBlock q.sig q.item).run q.start = .ok ((),z) ∧
      (Active ⟨r,localMode v.job q.key⟩ z → Interval r z st)

theorem boundary (p : Phases h) (selected : BodyLimits.roots st = .ok rs)
    (mem : v ∈ h.visits) (hit : blockAt v = some q)
    (cost : Slots.Cost r.span (Slots.bodySites q.item) 1)
    (addr : r = ⟨home v.job,r.owner,r.span,none,none⟩)
    (owner : r.owner = none ∨ r.owner = some q.key)
    (rules : Rules (wantPolicy r) r) :
    Boundary h r v q := by
  by_cases indexed : Slots.generated v.job = true → r.owner = some q.key
  · have row := Slots.lines p (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
    have spent := (Slots.chosenFacts row hit cost).2
    have gaps := rules.selected p selected (by rw [addr]) (by
      intro plain
      have gen : Slots.generated v.job = false := Bool.eq_false_iff.mpr fun on => by
        have own := indexed on
        rw [plain] at own
        contradiction
      have unit : r.unit = home v.job := congrArg Address.unit addr
      rw [unit]
      exact spent gen)
    exact gaps.block rules.passive rules.named rules.blocks selected mem hit cost addr owner indexed
  have gen : Slots.generated v.job = true := by
    apply Classical.byContradiction
    intro off
    exact indexed fun on => (off on).elim
  have plain := owner.resolve_right (fun eq => indexed fun _ => eq)
  have unit : r.unit = home v.job := congrArg Address.unit addr
  obtain ⟨sig,registered,direct⟩ := generatedInput p selected mem hit unit cost gen
  obtain ⟨setup,bodies⟩ := ordinarySources (k := quiet r) p plain (.ofRegistry sig) registered direct
  have gaps := rules.gaps p (.ofRegistry sig) (.ofRegistry p sig) setup
  obtain ⟨xs,ys,order⟩ := List.append_of_mem mem
  have other : ∀ a ∈ xs ++ ys, Carries (wantPolicy r) (Active (quiet r)) a.before a.after := by
    intro a ha
    have listed : a ∈ h.visits := by
      rw [order]
      exact List.mem_append.mpr ((List.mem_append.mp ha).imp_right (List.mem_cons_of_mem _))
    exact visits rules.passive rules.named rules.blocks a listed (h.completed a listed) (bodies a listed)
  obtain ⟨⟨before,pre⟩,post⟩ := gaps.outside order other
  have own : OwnerInput (wantPolicy r) r v.job := by
    cases job : v.job <;> rw [job] at gen
    · contradiction
    · trivial
  obtain ⟨start,enter,z,call,resume⟩ :=
    openVisit rules.passive own (h.completed v mem) before hit
  refine ⟨start,.seq pre enter,z,call,fun after => ?_⟩
  obtain ⟨out,last⟩ := resume after
  exact .seq last (.seq (post out) (rules.passive.output p))

private theorem resumeSources {k : Focus} (saved : Slots.State (Slots.save k u) u) :
    Active k u := by
  have tables : Slots.Tables k u := saved.toTables.expect (y := k.key.expected)
  have signature {j : Nat} {imp : ImplItem} (ok : Good (quiet k.key j) imp) :
      SignatureSupport (quiet k.key j) imp :=
    ⟨ok.1,fun f hf => ⟨(ok.2 f hf).1,(ok.2 f hf).2.1⟩⟩
  refine ⟨⟨tables.names,tables.consts,tables.structs,tables.types,?_,?_,tables.model,tables.specs,
    registeredBodies (key := quiet k.key) tables.calls,?_,fun j => (tables.files j).2⟩,saved.mode⟩
  · exact fun name xs hit item mem => signature (tables.impls name xs hit item mem)
  · exact fun item mem => signature (tables.builtin item mem)
  · intro j x mem
    have ok := (tables.files j).1 x mem
    cases x <;> try exact ok
    case impl => exact signature (Slots.Good.Item_impl ok)

/-- Restart the shared frame immediately after the selected expression.
The existing type-slot proof supplies the state at that point even if
the initializer itself installed a new destination. -/
theorem resumeAt (p : Phases h) (selected : BodyLimits.roots st = .ok rs)
    (visit : At h i q) (pos : h.visits[i]? = some v) (hit : blockAt v = some q)
    (cost : Slots.Cost e.sp (Slots.bodySites q.item) 1) (site : Slots.Local q e u) :
    Active (Slots.focus (localMode v.job q.key) e.sp) u := by
  have mem := List.mem_of_getElem? pos
  have inj := BodyLimits.roots_spanInjective selected
  have uniq := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  have row := Slots.lines p uniq mem
  have room := Slots.sourceRoom inj row.unit row.source e.sp
  rw [← (row.block _ hit).2.1] at room
  let mode := localMode v.job q.key
  let k := Slots.focus mode e.sp
  have tracks (y) : Slots.Tracks (Slots.chosen v q e.sp) st (k.expect y).key := by
    have owner : mode.owner = none ∨ mode.owner = some q.key := by
      unfold mode Slots.Mode.owner
      rw [Slots.modeKey]
      split <;> simp
    simpa only [k,Slots.focus,Focus.expect,mode,Slots.modeUnit] using
      Slots.tracksChosen (sp := e.sp) row hit _ owner (fun on => Slots.monoOwner on) y
  obtain ⟨one,spent⟩ := Slots.chosenFacts row hit cost
  have available : k.key.owner = none → 1 ≤ Slots.weight e.sp (Slots.sourceFns st k.key.unit) := by
    intro off
    have plain : Slots.generated v.job = false := Bool.eq_false_iff.mpr fun on => by
      have own : k.key.owner = some q.key := (tracks none).instanceOwner on
      rw [off] at own
      contradiction
    simpa only [k,Slots.focus,mode,Slots.modeUnit] using spent plain
  have flags := Pass.modesAt visit
  rw [recordingStartOfStable (w := h) (resolvedInputStability h)] at flags
  have result : (Slots.save k u).key.stored st ∧ Slots.Recorded k e u := by
    refine Slots.through p inj uniq mem one (tracks none) (tracks _) rfl available ?_
    intro input
    refine Slots.transfer input (h.completed v mem) (fun _ _ => .free)
      (fun bad => by rw [hit] at bad; contradiction) ?_
    intro b eq prior t run
    cases Option.some.inj (hit.symm.trans eq)
    exact site mode prior (congrArg Prod.fst flags) room t run
  exact resumeSources result.2.atNode

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Want
