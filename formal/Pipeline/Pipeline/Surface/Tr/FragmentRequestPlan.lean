import Pipeline.Surface.Tr.FragmentRequestSettings

/-! # Experimental F0019 / #248, coupling entry expansion to the four recording sites -/

namespace Pipeline.Surface.Tr.Fragment.Inventory
open _root_.Surface _root_.Surface.Check

variable {g : Graph} {m : String} {f : SourceFile} {src : Source} {mo : ModelItem}
  {sp : SpecItem} {xs ys : Entries} {ps : Paths} {st : St}

structure Plan (f : SourceFile) (src : Source) (mo : ModelItem) (sp : SpecItem)
    (xs ys : Entries) (ps : Paths) : Prop where
  targets : Targets f src sp mo
  expansion : Expansion mo sp xs ys
  ranges : Syntax.RequestRanges f.ast.items sp mo
  selected : ps.Selected sp mo src
  first : ∃ loc, settingIn sp.entries "init" = some (.mk (.path ps.init) loc)
  step : ∃ loc, settingIn sp.entries "next" = some (.mk (.path ps.next) loc)
  allow : ∃ e loc, settingIn mo.entries "constraints" = some e ∧
    listOf e = [.mk (.path ps.allow) loc]
  safe : ∃ e loc, settingIn mo.entries "invariants" = some e ∧
    listOf e = [.mk (.path ps.safe) loc]
  deadlock : DeadlockOn mo.entries

theorem plan (v : Valid g m src) (hf : g.files = [f])
    (models : Effects.models f.ast = [mo])
    (specs : (f.ast.items.filterMap fun | .spec s => some s | _ => none) = [sp]) :
    ∃ xs ys ps, Plan f src mo sp xs ys ps := by
  have t := targets v hf models specs
  obtain ⟨_, _, hm, hs, _, _, keys, acts⟩ := request_keys v hf
  obtain rfl := List.singleton_inj.mp (hm.symm.trans models)
  obtain rfl := List.singleton_inj.mp (hs.symm.trans specs)
  obtain ⟨p,use,name⟩ := t.spec
  obtain ⟨xs,ys,exp⟩ := expansion use name keys acts
  obtain ⟨_, _, _, hm, hs, ranges, _⟩ := request_sites v hf
  obtain rfl := List.singleton_inj.mp (hm.symm.trans models)
  obtain rfl := List.singleton_inj.mp (hs.symm.trans specs)
  obtain ⟨_, _, hm, hs, dead, a, b, c, d⟩ := request_paths v hf
  obtain rfl := List.singleton_inj.mp (hm.symm.trans models)
  obtain rfl := List.singleton_inj.mp (hs.symm.trans specs)
  obtain ⟨_, i, _, hi, vi, ni⟩ := a
  obtain ⟨_, n, _, hn, vn, nn⟩ := b
  obtain ⟨_, l, _, hl, vl, nl⟩ := c
  obtain ⟨_, s, _, hs, vs, ns⟩ := d
  have sel : Paths.Selected ⟨i,n,l,s⟩ _ _ src :=
    ⟨setting_path hi vi, setting_path hn vn, setting_path hl vl, setting_path hs vs, ni, nn, nl, ns⟩
  obtain rfl := List.singleton_inj.mp vi
  obtain rfl := List.singleton_inj.mp vn
  exact ⟨xs, ys, _, t, exp, ranges, sel, ⟨_,hi⟩, ⟨_,hn⟩, ⟨_,_,hl,vl⟩, ⟨_,_,hs,vs⟩, dead⟩

theorem Plan.frame (h : Plan f src mo sp xs ys ps) (id : Nat) (st : St) :
    ps.Resolved (ps.lowered id st) ∧ Positions.BodyReads f st (ps.lowered id st) :=
  ⟨(h.selected.separate h.ranges).resolved id st, fun _ mem _ pos =>
    (h.selected.avoids h.ranges mem pos).reads id st⟩

theorem Plan.stateful (h : Plan f src mo sp xs ys ps) (model : st.model.entries = mo.entries) :
    stateless st = false := by
  obtain ⟨_, _, eq, _⟩ := h.expansion.splitAt
  rw [stateless, model, eq, List.any_append, List.any_cons]
  simp

theorem Plan.deadlock_on (h : Plan f src mo sp xs ys ps)
    (entries : entriesIn st = .ok (xs ++ sp.entries ++ ys, 0)) : deadlockOf st = .ok true := by
  have k : setting st "deadlock" = settingIn mo.entries "deadlock" := by
    rw [setting, entriesOf, entries]
    exact h.expansion.local_setting (by decide)
  rw [deadlockOf, k]
  cases eq : settingIn mo.entries "deadlock" with
  | none => rfl
  | some e =>
    obtain ⟨_, rfl⟩ := h.deadlock _ eq
    rfl

end Pipeline.Surface.Tr.Fragment.Inventory
