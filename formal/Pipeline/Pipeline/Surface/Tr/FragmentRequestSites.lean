import Pipeline.Surface.Tr.FragmentCoveredFull

/-! # Experimental F0019 / #248, independent placement of the four references -/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

/-- A lookup in the reader's exact request inventory points at a real
entry, including when a predicate is wrapped in a singleton sequence. -/
theorem setting_path {es key e p loc} {pred : Bool}
    (hit : settingIn es key = some e)
    (one : (if pred = true then listOf e else [e]) = [.mk (.path p) loc]) :
    Syntax.SettingPath es key p := by
  obtain ⟨l, a, r, eq, found, _⟩ := List.findSome?_eq_some_iff.mp hit
  have mem : a ∈ es := List.mem_reverse.mp (by simp [eq])
  split at found <;> try contradiction
  simp at found
  obtain ⟨same, rfl⟩ := found
  refine ⟨_, _, _, mem, same, ?_⟩
  cases pred with
  | false =>
    obtain rfl := List.singleton_inj.mp one
    exact .direct _
  | true =>
    simp only [↓reduceIte, listOf] at one
    split at one
    · cases one
      exact .singleton _ _
    · cases List.singleton_inj.mp one
      exact .direct _

structure Paths where
  init : _root_.Surface.Path
  next : _root_.Surface.Path
  allow : _root_.Surface.Path
  safe : _root_.Surface.Path

namespace Paths

structure Selected (ps : Paths) (sp : SpecItem) (mo : ModelItem) (src : Source) : Prop where
  init : Syntax.SettingPath sp.entries "init" ps.init
  next : Syntax.SettingPath sp.entries "next" ps.next
  allow : Syntax.SettingPath mo.entries "constraints" ps.allow
  safe : Syntax.SettingPath mo.entries "invariants" ps.safe
  initName : ps.init.segments.map (·.text) = src.init.path
  nextName : ps.next.segments.map (·.text) = src.next.path
  allowName : ps.allow.segments.map (·.text) = src.constraint.path
  safeName : ps.safe.segments.map (·.text) = src.invariant.path

/-- Operations on the four paths need neither declaration order nor
distinct target names. In particular two requests can name the same predicate. -/
structure Separate (ps : Paths) : Prop where
  inext : ps.init.span.lo ≠ ps.next.span.lo
  iallow : ps.init.span.lo ≠ ps.allow.span.lo
  isafe : ps.init.span.lo ≠ ps.safe.span.lo
  nallow : ps.next.span.lo ≠ ps.allow.span.lo
  nsafe : ps.next.span.lo ≠ ps.safe.span.lo
  predicates : ps.allow.span.lo ≠ ps.safe.span.lo

def Avoids (ps : Paths) (p : Span) : Prop :=
  p.lo ≠ ps.init.span.lo ∧ p.lo ≠ ps.next.span.lo ∧
    p.lo ≠ ps.allow.span.lo ∧ p.lo ≠ ps.safe.span.lo

variable {ps : Paths} {sp : SpecItem} {mo : ModelItem} {xs : List _root_.Surface.Item}
  {src : Source}

private theorem distinct {a b p q} (x : Syntax.Inside a p) (y : Syntax.Inside b q)
    (sep : Syntax.Apart p q) : p.lo ≠ q.lo := by
  unfold Syntax.Inside at x y
  unfold Syntax.Apart at sep
  omega

theorem Selected.separate (sel : ps.Selected sp mo src) (r : Syntax.RequestRanges xs sp mo) :
    ps.Separate := by
  have i := r.spec.inside sel.init
  have n := r.spec.inside sel.next
  have c := r.model.inside sel.allow
  have v := r.model.inside sel.safe
  exact ⟨distinct i n (r.spec.apart sel.init sel.next (by decide)),
    distinct i c (r.apart.inside i c), distinct i v (r.apart.inside i v),
    distinct n c (r.apart.inside n c), distinct n v (r.apart.inside n v),
    distinct c v (r.model.apart sel.allow sel.safe (by decide))⟩

theorem Selected.avoids (sel : ps.Selected sp mo src) (r : Syntax.RequestRanges xs sp mo)
    {fn} (mem : fn ∈ xs.flatMap Syntax.functions) {p} (pos : Syntax.Inside fn.span p) :
    ps.Avoids p := by
  obtain ⟨spec, model⟩ := r.bodies fn mem
  have i := r.spec.inside sel.init
  have n := r.spec.inside sel.next
  have c := r.model.inside sel.allow
  have v := r.model.inside sel.safe
  exact ⟨distinct pos i (spec.inside pos i), distinct pos n (spec.inside pos n),
    distinct pos c (model.inside pos c), distinct pos v (model.inside pos v)⟩

end Paths

/-- Applies to every valid graph, including free functions and reordered
items. No syntax coverage or success of the checker is needed. -/
theorem request_sites {g m src} (v : Valid g m src) {f} (hf : g.files = [f]) :
    ∃ sp mo ps, Effects.models f.ast = [mo] ∧
      (f.ast.items.filterMap fun | .spec s => some s | _ => none) = [sp] ∧
      Syntax.RequestRanges f.ast.items sp mo ∧ Paths.Selected ps sp mo src ∧
      ps.Separate ∧ ∀ fn ∈ f.ast.items.flatMap Syntax.functions,
        ∀ p, Syntax.Inside fn.span p → ps.Avoids p := by
  obtain ⟨mo, sp, models, specs, _, a, b, c, d⟩ := request_paths v hf
  have spec : _root_.Surface.Item.spec sp ∈ f.ast.items := by
    obtain ⟨x, mem, eq⟩ := List.mem_filterMap.mp (specs.symm ▸ List.mem_singleton_self sp :
      sp ∈ f.ast.items.filterMap fun | .spec s => some s | _ => none)
    cases x <;> try contradiction
    cases eq; exact mem
  have model : _root_.Surface.Item.model mo ∈ f.ast.items := by
    unfold Effects.models at models
    obtain ⟨x, mem, eq⟩ := List.mem_filterMap.mp (models.symm ▸ List.mem_singleton_self mo :
      mo ∈ f.ast.items.filterMap fun | .model m => some m | _ => none)
    cases x <;> try contradiction
    cases eq; exact mem
  have ranges := Syntax.request_ranges v.2.1 hf spec model
  obtain ⟨_, i, _, hi, vi, ni⟩ := a
  obtain ⟨_, n, _, hn, vn, nn⟩ := b
  obtain ⟨_, l, _, hl, vl, nl⟩ := c
  obtain ⟨_, s, _, hs, vs, ns⟩ := d
  have sel : Paths.Selected ⟨i,n,l,s⟩ sp mo src :=
    ⟨setting_path hi vi, setting_path hn vn, setting_path hl vl, setting_path hs vs, ni, nn, nl, ns⟩
  exact ⟨_, _, _, models, specs, ranges, sel, sel.separate ranges, fun _ mem _ pos => sel.avoids ranges mem pos⟩

end Pipeline.Surface.Tr.Fragment
