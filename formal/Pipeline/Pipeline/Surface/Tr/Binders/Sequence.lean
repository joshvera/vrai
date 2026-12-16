import Pipeline.Surface.Tr.Binders.Domain
import Pipeline.Surface.Tr.Collections.Sequence
import Pipeline.Lowering.Types

/-! Experimental F0019 / #249. A sequence is not a set domain.
Its elements() method first traverses every position, including repeats,
then forms the set. No change to either binder fold. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Binders
open _root_.Surface TypedTLA Std.Do Collections

private theorem positions (ys : List Val) (g : Val → EvalRes)
    (read : ∀ j : Nat, ∀ hj : j < ys.length, g (.int (1 + (j : Int))) = .ok ys[j]) :
    evalCompList (fun _ => .ok (.bool true)) g (makeRangeSet 1 ys.length) = some ys := by
  have range : makeRangeSet 1 ys.length = IR.ints 1 ys.length := by
    rw [IR.makeRangeSet_eq]
    split
    · have e : ys.length = 0 := by omega
      rw [e]; rfl
    · rw [show ((ys.length : Int) - 1 + 1).toNat = ys.length by omega]
  let atIndex : Val → Val := fun u => match u with
    | .int i => if h : (i-1).toNat < ys.length then ys[(i-1).toNat] else u
    | _ => u
  have atJ (j : Nat) (hj : j < ys.length) : atIndex (.int (1 + (j : Int))) = ys[j] := by
    simp [atIndex, show (1 + (j : Int)).toNat - 1 = j by omega, hj]
  rw [range, Lowering.evalCompList_all (g := atIndex)]
  · congr 1
    apply List.ext_getElem
    · simp [IR.ints]
    · intro j _ hj
      simpa [IR.ints] using atJ j hj
  · intro u hu
    simp only [IR.ints, List.mem_map, List.mem_range] at hu
    obtain ⟨j,hj,rfl⟩ := hu
    exact ⟨rfl, (read j hj).trans (congrArg EvalRes.ok (atJ j hj).symm)⟩

/-- Exact element set, including the converse membership direction.
The last zero-based index must fit checked subtraction. -/
theorem elementSet {η : ValEnv} {e : TypedTLA.Expr} {a i : Var} {ys : List Val}
    (apart : a ≠ i) (ev : evalM elabCfg .empty η e = .ok (.seq ys))
    (bound : ys.length ≤ 2 ^ 63) :
    evalM elabCfg .empty η (Seq.elems a i e) = .ok (.set (canonSet ys)) := by
  have one := IntMode.chk_of elabCfg.ints (n := 1) (by unfold inI64; omega)
  simp only [Seq.elems, Seq.len, evalM, ev, ValEnv.extend, ↓reduceIte, one]
  rw [positions ys]
  intro j hj
  have fit := IntMode.chk_of elabCfg.ints (n := (j : Int)) (by unfold inI64; omega)
  simp [Seq.idx, evalM, ValEnv.extend, apart, fit, one,
    show 1 + (j : Int) - 1 = j by omega, hj]

private theorem lengthOf {s d ρ es ns} (h : elements s d ρ es = some ns) :
    ns.length = es.length := by
  induction es generalizing ns with
  | nil => simp [elements] at h; subst ns; rfl
  | cons e es ih =>
    rw [elements] at h
    cases head : number s d e ρ <;> cases tail : elements s d ρ es <;> simp [head, tail] at h
    subst ns
    exact congrArg Nat.succ (ih tail)

private theorem translated {Δ : TyEnv} (t : Tm .empty Δ (.seq .int)) {a i : Var}
    (apart : a ≠ i) :
    ∃ u, seqElems a i t = .ok u ∧ u.e = Seq.elems a i t.e := by
  have get {Γ : TyEnv} {v : Var} {ty : Ty} (slot : Γ v = some ty) :
      Tm.var (Φ := .empty) (Γ := Γ) v = .ok ⟨ty,⟨.var v, .var slot⟩⟩ := by
    unfold Tm.var
    split <;> rename_i he <;> rw [slot] at he
    · cases he; rfl
    · contradiction
  let Γ := Δ.extend a (.seq .int)
  have av : Γ a = some (.seq .int) := by simp [Γ, TyEnv.extend]
  have av' : Γ.extend i .int a = some (.seq .int) := by simp [TyEnv.extend, apart, av]
  have iv : Γ.extend i .int i = some .int := by simp [TyEnv.extend]
  simp only [seqElems, varAt, get av, get av', get iv]
  exact ⟨_, rfl, rfl⟩

theorem sequenceElements {s : Schema} {id d k : Nat} {cx : Cx} {key : String} {Δ : TyEnv}
    {x : Site} {es : List SExpr} {ts : List (Tm .empty Δ .int)} {sp : Span}
    (layout : Layout s id cx key) (r : Reads cx x) (items : Items id cx key Δ d k es ts)
    (bound : es.length ≤ 2 ^ 63) (method outer : Span)
    (site : cx.checkTy sp = .ok (.seq .int)) (builtin : cx.resAtRec cx.unit method = none) :
    ∃ u, Ready s id key cx Δ k x
      (.in_ (.mk (.method (.mk (.seq es) sp) ⟨"elements",method⟩ []) outer))
      u (fun ρ => (elements s d ρ es).map order) := by
  have ty : cx.tyAt sp = .ok (.seq .int) := by rw [Cx.tyAt, site]; rfl
  have built := Collections.sequence layout items ty
  have apart : cx.temp "seq" ≠ cx.temp "seqIndex" := by simp [Cx.temp,generated,String.append_left_inj]; decide
  obtain ⟨u, trElem, expr⟩ := translated (seqLit .int ts) apart
  refine ⟨u, fromSet (src := fun ρ => elements s d ρ es) layout r rfl ?_⟩
  constructor
  · intro Q
    have spec := built.translate
    have translatedSeq : tr (k+1) .empty Δ cx (.mk (.seq es) sp) = .ok ⟨_, seqLit .int ts⟩ := by
      apply Domains.okOfWp
      mvcgen [spec] <;> trivial
    rw [tr, layout.target.plain.want]
    simp only [trMethod.eq_def, _root_.Surface.Expr.sp, site, builtin, translatedSeq]
    change Triple (do
      let v ← seqElems (cx.temp "seq") (cx.temp "seqIndex") (seqLit .int ts)
      pure (⟨.set .int, v⟩ : STm .empty Δ)) _ Q
    rw [trElem]
    exact fun hp => hp
  · intro ρ η env
    have ev := built.evaluate env
    rw [expr]
    cases h : elements s d ρ es with
    | none =>
      rw [h] at ev
      rw [Seq.elems, evalM, ev]
      rfl
    | some ns =>
      rw [h] at ev
      exact elementSet (ys := ns.map Val.int) apart ev (by rw [List.length_map, lengthOf h]; exact bound)

end Pipeline.Surface.Tr.Fragment.Preservation.Binders
