import CertifiedRun.Request

namespace CertifiedRun
open Pipeline Pipeline.Surface
open _root_.Surface.Check (St)

structure Prepared where
  st : St
  t : Tr.TFull
  c : SpockIR.Ctx

def prepare (q : Request) (e : Observation) : Except String Prepared :=
  match bindRun q e with
  | .error msg => .error msg
  | .ok () =>
    match Front.run q.graph q.model with
    | .error msg => .error s!"recording: {msg}"
    | .ok st =>
      match Tr.accept q.graph q.model with
      | .error msg => .error s!"translation: {msg}"
      | .ok t =>
        match inventory q st t e.program e.sites with
        | .error msg => .error msg
        | .ok () =>
          match SpockIR.Ctx.load e.program with
          | .error _ => .error "program load failed"
          | .ok c =>
            if Lowering.checkLowering c t.model.M then .ok ⟨st,t,c⟩
            else .error "lowering mismatch"

def validate (q : Request) (e : Observation) (p : Prepared) : Except String Unit :=
  match e.actual with
  | .pass => cover p.c e.cover
  | .other msg => .error msg
  | .invariant origin key rows =>
    if origin.model ≠ q.model then .error "witness model mismatch"
    else if origin ≠ q.invocation then .error "witness origin mismatch"
    else
      match selected q p.st p.t key with
      | .error msg => .error msg
      | .ok (i,φ) =>
        let tr := (rows.map (Lowering.bk e.program)).reverse
        if p.t.model.M.invs[i]? ≠ some φ then .error "wrong property slot"
        else if !isTraceCB p.t.model.M tr then .error "illegal trace"
        else if Witness.replayNamedInvC p.t.model.M tr i then .ok ()
        else .error "reported invariant did not fail or trace evaluation failed"

def Answer (q : Request) (e : Observation) (st : St) (t : Tr.TFull) (c : SpockIR.Ctx) : Prop :=
  match e.actual with
  | .pass =>
      CoverOK c e.cover ∧ (∀ x, Lowering.IRReach c x → x ∈ e.cover) ∧
      Lowering.IRSafe c ∧ SafeC t.model.M
  | .invariant origin key rows =>
      let tr := (rows.map (Lowering.bk e.program)).reverse
      origin.model = q.model ∧ origin = q.invocation ∧
      ∃ i φ s, RequestedAt q st t key i φ ∧ t.model.M.invs[i]? = some φ ∧
        Witness.clean t.model.M tr = true ∧ IsTraceC t.model.M tr ∧ tr.head? = some s ∧
        t.model.M.ev (Model.env s) φ = .ok (.bool false) ∧ ¬ SafeC t.model.M
  | .other _ => False

theorem validate_sound {q : Request} {e : Observation} {p : Prepared}
    (lower : Lowering.checkLowering p.c p.t.model.M = true)
    (ok : validate q e p = .ok ()) : Answer q e p.st p.t p.c := by
  unfold Answer
  unfold validate at ok
  cases ha : e.actual <;> rw [ha] at ok <;> dsimp only at ok ⊢
  · have h := cover_ok ok
    exact ⟨h,(safe h).1,(safe h).2,Lowering.checkLowering_sound lower (safe h).2⟩
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    next i φ hs =>
      split at ok <;> try contradiction
      next he =>
        split at ok <;> try contradiction
        split at ok <;> try contradiction
        next hr =>
          obtain ⟨hc,ht,⟨s,ψ,hhead,hslot,hfail⟩,bad⟩ := Witness.replayNamedInvC_sound hr
          rw [Classical.byContradiction he] at hslot
          cases hslot
          exact ⟨Classical.byContradiction (by assumption),Classical.byContradiction (by assumption),
            i,φ,s,hs,Classical.byContradiction he,hc,ht,hhead,hfail,bad⟩
  · contradiction

def certify (q : Request) (e : Observation) : Except String Unit :=
  (prepare q e).bind (validate q e)

theorem certified_run_sound (q : Request) (e : Observation)
    (ok : certify q e = .ok ()) :
    Bound q e ∧ ∃ st t c,
      _root_.Surface.Check.checkModel q.graph q.model true = .ok st ∧
      Tr.trFull st = .ok t ∧ Tr.accept q.graph q.model = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retained q st t e.program e.sites ∧
      SpockIR.Ctx.load e.program = .ok c ∧ Lowering.checkLowering c t.model.M = true ∧
      Answer q e st t c := by
  unfold certify prepare at ok
  split at ok <;> try contradiction
  next hb =>
    have bound : Bound q e := by
      unfold bindRun at hb
      repeat' first | contradiction | split at hb
      exact Classical.byContradiction (by assumption)
    refine ⟨bound,?_⟩
    split at ok <;> try contradiction
    next st hr =>
      split at ok <;> try contradiction
      next t ha =>
        obtain ⟨st',hr',ht⟩ := Tr.check_of_accept ha
        rw [hr] at hr'
        cases hr'
        unfold Front.run at hr
        cases he : _root_.Surface.Check.checkModel q.graph q.model true <;> rw [he] at hr
        · contradiction
        cases hr
        split at ok <;> try contradiction
        next hi =>
          split at ok <;> try contradiction
          next c hl =>
            split at ok <;> try contradiction
            next lower =>
              exact ⟨st,t,c,rfl,ht,ha,Tr.accept_typed ha,hi,hl,lower,
                validate_sound (p := ⟨st,t,c⟩) lower ok⟩

end CertifiedRun
