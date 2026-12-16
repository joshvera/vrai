import Pipeline.Surface.Tr.Whole.Selection
import Pipeline.Surface.Tr.Whole.Records.Model

/-! Experimental F0019 / #248. A model can supply the complete behavior in
the entry unit. No spec lookup, inherited entries or implicit actions. -/

namespace Pipeline.Surface.Tr.Fragment.Whole.Records
open _root_.Surface

/-- The checker and the source must agree on the *entire* entry list.
The recording run and the declaration sites are supplied by Records.Valid. -/
structure FromInline (g : Graph) (m : String) (p : Input) : Prop where
  unit : p.unit = 0
  root : p.st.units[0]!.pre = ""
  listed : m ∈ g.models
  source : ∃ f mo, g.files.head? = some f ∧ f.path = g.entry ∧
    modelsNamed f m = [mo] ∧ mo.name.text = m ∧ mo.base = none ∧
    Identity p.st f mo ∧ p.st.model.entries = mo.entries ∧ mo.entries = p.entries

variable {g : Graph} {m : String} {p : Input} {t : TFull}

theorem FromInline.entries (h : FromInline g m p) : p.st.model.entries = p.entries := by
  obtain ⟨_,_,_,_,_,_,_,_,checked,source⟩ := h.source
  exact checked.trans source

theorem fromInline : FrameSound FromInline := by
  constructor
  · intro g m p h
    rw [entriesIn,h.entries,h.unit]
    unfold Input.entries Input.actions Input.requests
    cases p.constraints <;> cases p.invariants <;> cases p.flag <;> rfl
  · intro g m p h
    rw [stateless,h.entries]
    rfl

theorem inlineComplete {grammar : Grammar} (rules : Sound grammar)
    (v : Valid FromInline g m p) (h : Covered grammar p) :
    ∃ t, Front.run g m = .ok p.st ∧ trFull p.st = .ok t ∧ accept g m = .ok t ∧
      t.model.S = p.S ∧ t.model.M.Typed t.model.S ∧ Retains p t :=
  complete fromInline rules v h

/-- The target layout is fixed by the checker's state type. -/
theorem Inline.layout (v : Valid FromInline g m p) (kept : Retains p t) :
    Front.lay p.st Front.layDepth (.def_ p.id) = some t.model.S := by
  obtain ⟨gen,cs,isafe,a,b,ok,⟨state,_⟩,_,_,_,_,rfl⟩ := kept
  rw [stateOf,v.state] at state
  cases h : Front.lay p.st Front.layDepth (.def_ p.id) <;> simp [h,pure,Except.pure] at state
  subst_vars
  rfl

/-- Contradict the source frame itself, independently of executable controls. -/
theorem Inline.rejectsMissing (missing : "set next" ∉ p.st.model.entries.map Check.modelKey) :
    ¬ FromInline g m p := by
  intro h
  rw [h.entries] at missing
  exact missing (.tail _ (.head _))

theorem Inline.rejectsRequests (changed : p.st.model.entries ≠ p.entries) :
    ¬ FromInline g m p :=
  fun h => changed h.entries

theorem Inline.rejectsAction {key : String} (different : key ≠ p.next.key)
    (changed : p.st.resAt.get? (0,p.next.pathSpan.lo,p.next.pathSpan.hi) = some (.fn key)) :
    ¬ Valid FromInline g m p := by
  intro v
  have hit := v.next.site
  rw [v.frameEvidence.unit,changed] at hit
  exact different (by simpa using hit)

theorem Inline.rejectsFlippedDefault (absent : p.flag = none)
    (flipped : t.model.M.deadlock = false) : ¬ Retains p t := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,rfl⟩
  change p.deadlock = false at flipped
  simp [Input.deadlock,absent] at flipped

end Pipeline.Surface.Tr.Fragment.Whole.Records
