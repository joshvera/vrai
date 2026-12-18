import Pipeline.Surface.Tr.Whole.Records.BodyStmtGuardFields

/-! #440. Checked let patterns introduce their writes in preorder.
Every projection reads the original result temporary. Only its alias is
used for the outer tuple. Nested tuples store their own projections. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St Opaque)
open BodyBindings (push)
open Front (CTy lay layDepth)

namespace TupleLet

variable {a c : Cx} {b m z : St} {x : Var} {Φ : FnTyEnv} {ξ τ : Ty}
  {ws ys : List (BindingWrite Φ)} {v : Open Φ τ} {o : Opaque} {t raw : CTy}

structure Input (c : Cx) (x : Var) (ξ : Ty) (b : St)
    (Γ : TyEnv) (ls : List (String × Var)) : Prop where
  frame : Frame b Γ { c with locals := ls }
  separate : Separate { c with locals := ls }
  slots : TupleTargets { c with locals := ls }
  read : Γ x = some ξ

def Safe (c : Cx) (x : Var) : Prop :=
  (∀ y, x ≠ c.name y) ∧ ∀ j, x ≠ slot c "tuple" j

def Valid (c : Cx) (x : Var) (ξ : Ty) (b z : St) (ws : List (BindingWrite Φ)) : Prop :=
  ∀ {Γ ls}, Input c x ξ b Γ ls →
    Ready (ws.filterMap BindingWrite.toLet) Γ ∧
    Input c x ξ z (letEnv (ws.filterMap BindingWrite.toLet) Γ)
      (ws.foldl (fun acc w => w.localEntry :: acc) ls)

theorem Valid.append (h : Valid c x ξ b m ws) (k : Valid c x ξ m z ys) :
    Valid c x ξ b z (ws ++ ys) := by
  intro Γ ls input
  obtain ⟨r,mid⟩ := h input
  obtain ⟨s,post⟩ := k mid
  rw [List.filterMap_append,List.foldl_append,Guard.letsAppend]
  exact ⟨Guard.readyAppend r s,post⟩

theorem named {y : String} (layout : lay c.st layDepth t = some τ) (safe : Safe c x)
    (read : Guard.Reads x ξ v) :
    Valid c x ξ b (push b ⟨.source y,t,o⟩) [.define (.source y) ⟨c.name y,τ,v⟩] := by
  intro Γ ls input
  refine ⟨⟨read input.read,True.intro⟩,
    input.frame.installName input.separate (fun _ _ => rfl) rfl layout,
    input.separate.bind y,input.slots.bind y,?_⟩
  change Γ.extend (c.name y) τ x = _
  simp [TyEnv.extend,safe.1 y,input.read]

theorem aliasSlot {origin : BindingOrigin} (layout : lay c.st layDepth t = some ξ)
    (safe : Safe c x) :
    Valid (Φ := Φ) c x ξ b (push b ⟨origin,t,.none⟩) [.alias origin x] := by
  intro Γ ls input
  have h := input.frame
  refine ⟨True.intro,⟨h.unit,h.owner,h.active,h.recording,?_⟩,
    ⟨input.separate.1,?_⟩,?_,input.read⟩
  · exact writeScope h.scope rfl layout input.read (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  · intro y name mem
    rcases List.mem_cons.mp mem with eq | old
    · exact False.elim (safe.1 name (congrArg Prod.snd eq).symm)
    · exact input.separate.2 y name old
  · intro j
    refine ⟨(input.slots j).1,?_⟩
    intro y mem
    rcases List.mem_cons.mp mem with eq | old
    · exact False.elim (safe.2 j (congrArg Prod.snd eq).symm)
    · exact (input.slots j).2 y old

theorem nestedSlot (layout : lay c.st layDepth t = some τ) (safe : Safe c x)
    (read : Guard.Reads x ξ v) :
    Valid c x ξ b (push b ⟨.tuple,t,.none⟩) [.define .tuple ⟨c.temp "tuple",τ,v⟩] := by
  intro Γ ls input
  have h := input.frame
  obtain ⟨self,owned⟩ := input.slots c.tempDepth
  refine ⟨⟨read input.read,True.intro⟩,⟨h.unit,h.owner,h.active,h.recording,?_⟩,
    ⟨input.separate.1,?_⟩,?_,?_⟩
  · refine writeScope (x := c.temp "tuple") (Δ := Γ.extend (c.temp "tuple") τ)
      h.scope rfl layout (by simp [TyEnv.extend]) ?_ ?_
    · intro y hit
      have ne : y ≠ c.temp "tuple" := fun eq => self (hit.trans (congrArg some eq))
      simp [TyEnv.extend,ne]
    · intro y u diff hit
      have ne : u ≠ c.temp "tuple" := by
        intro eq
        subst u
        obtain ⟨l,r,list,_⟩ := List.lookup_eq_some_iff.mp hit
        exact diff (owned y (by rw [list]; simp [slot,Cx.temp]))
      simp [TyEnv.extend,ne]
  · intro y name mem
    rcases List.mem_cons.mp mem with eq | old
    · exact False.elim (c.temp_ne_name c _ name (congrArg Prod.snd eq).symm)
    · exact input.separate.2 y name old
  · intro j
    refine ⟨(input.slots j).1,?_⟩
    intro y mem
    rcases List.mem_cons.mp mem with eq | old
    · exact congrArg Prod.fst eq
    · exact (input.slots j).2 y old
  · change Γ.extend (c.temp "tuple") τ x = _
    have ne : x ≠ c.temp "tuple" := safe.2 c.tempDepth
    simp [TyEnv.extend,ne,input.read]

variable {d n k i j : Nat} {p : Pattern} {ps : List Pattern}
  {cs us : List CTy} {ts : List Ty} {s : Span}

def Translates (b : St) (p : Pattern) (t : CTy) (z : St) : Prop :=
  ∀ {Φ : FnTyEnv} {a c : Cx} {raw : CTy} {x : Var} {root : Option Var}
    {ξ τ : Ty} {v : Open Φ τ} {n k : Nat},
    Check.compatible raw t = true → lay c.st layDepth raw = some τ →
    Safe c x → (root = none ∨ root = some x ∧ τ = ξ) → Guard.Reads x ξ v →
    BodyLimits.pattern a true k raw p = .ok () → k ≤ n →
    ∃ ws, bindingWrites n c root p raw τ v = .ok ws ∧ Valid c x ξ b z ws

def Induction (d : Nat) : Prop :=
  ∀ {b z p t o}, (Check.letPatternAt d p t o).run b = .ok ((),z) → Translates b p t z

private def loop (d : Nat) (o : Opaque) (xs : List (Pattern × CTy)) (i j : Nat) :
    Check.M Std.Legacy.Range :=
  forIn xs ([i:j] : Std.Legacy.Range) fun q r =>
    match Std.Stream.next? r with
    | none => pure (.done r)
    | some (u,r') => do
      Check.letPatternAt d q.1 q.2 (o.component u)
      return .yield r'

private def project (n : Nat) (c : Cx) (ts : List Ty) (v : Open Φ (Front.tupTy ts))
    (q : (Pattern × CTy) × Nat) :=
  let σ := ts.getD q.2 .bool
  bindingWrites n c none q.1.1 q.1.2 σ (fieldO ts q.2 v σ)

/-- The checker and translator use different type lists when a tuple
is coerced. Compatibility matches the two lists component by component. -/
private theorem parts {r} {w : Open Φ (Front.tupTy ts)} (ih : Induction d)
    (len : ps.length = us.length) (same : cs.length = us.length)
    (enough : i + ps.length ≤ j) (compat : Check.compatibleAll cs us = true)
    (run : (loop d o (ps.zip us) i j).run b = .ok (r,z))
    (safe : Safe c x) (read : Guard.Reads x ξ w)
    (layout : ∀ l t, cs[l]? = some t →
      ∃ σ, ts[i+l]? = some σ ∧ lay c.st layDepth t = some σ)
    (scan : ∀ q l, (q,l) ∈ (ps.zip cs).zipIdx i → BodyLimits.pattern a true (k-l) q.2 q.1 = .ok ())
    (le : k ≤ n) :
    ∃ rows, ((ps.zip cs).zipIdx i).mapM (project n c ts w) = .ok rows ∧
      Valid c x ξ b z rows.flatten := by
  induction ps generalizing b i cs us with
  | nil =>
    cases run
    exact ⟨[],rfl,fun input => ⟨True.intro,input⟩⟩
  | cons p ps more =>
    cases us with
    | nil => contradiction
    | cons t us =>
      cases cs with
      | nil => contradiction
      | cons raw cs =>
        rw [Check.compatibleAll] at compat
        obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp compat
        have next : Std.Stream.next? ([i:j] : Std.Legacy.Range) = some (i,[i+1:j]) := by
          have lt : i < j := by simp at enough; omega
          simp [Std.Stream.next?,lt]
        unfold loop at run
        rw [List.zip_cons_cons,List.forIn_cons,next,bind_assoc] at run
        obtain ⟨⟨⟩,m,first,rest⟩ := BodyHistory.bindRun run
        simp only [pure_bind] at rest
        simp only [List.zip_cons_cons,List.zipIdx_cons] at scan ⊢
        obtain ⟨σ,index,lay⟩ := layout 0 raw rfl
        have seen := scan (p,raw) i (.head _)
        obtain ⟨ws,h,valid⟩ := ih first head lay safe (.inl rfl) (read.field index)
          seen (Nat.le_trans (Nat.sub_le ..) le)
        obtain ⟨ys,eq,post⟩ := more (i := i+1) (Nat.succ.inj len) (Nat.succ.inj same)
          (by simp at enough; omega) tail rest (fun l u get => by
            rw [show i+1+l = i+(l+1) by omega]; exact layout (l+1) u get)
          (fun q l mem => scan q l (.tail _ mem))
        have firstOk : project n c ts w ((p,raw),i) = .ok ws := by
          have idx : ts[i]? = some σ := index
          have hit : ts.getD i .bool = σ := by simp [List.getD,idx]
          dsimp only [project]
          rw [hit]
          exact h
        refine ⟨ws :: ys,?_,?_⟩
        · rw [List.mapM_cons,firstOk,eq]; rfl
        · rw [List.flatten_cons]
          exact valid.append post

theorem reflexive (t : CTy) : Check.compatible t t = true := by
  rw [Check.compatible.eq_def]
  simp

private theorem rawTuple (ok : Check.compatible raw (.tuple us) = true) :
    ∃ cs, raw = .tuple cs ∧ cs.length = us.length ∧ Check.compatibleAll cs us = true := by
  rw [Check.compatible.eq_def] at ok
  split at ok
  · rename_i same
    refine ⟨us,eq_of_beq same,rfl,?_⟩
    clear same
    induction us with
    | nil => rfl
    | cons t us ih => rw [Check.compatibleAll,reflexive,ih]; rfl
  · cases raw <;> try contradiction
    case tuple cs _ =>
      have h : (cs.length == us.length && Check.compatibleAll cs us) = true := by
        simpa only [Check.isInt,Bool.false_and,Bool.false_eq_true,↓reduceIte] using ok
      obtain ⟨len,items⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨cs,rfl,eq_of_beq len,items⟩

private theorem tuple (ih : Induction d)
    (run : (Check.letPatternAt (d+1) (.mk (.tuple ps) s) t o).run b = .ok ((),z)) :
    Translates b (.mk (.tuple ps) s) t z := by
  rw [Check.letPatternAt] at run
  split at run
  case _ =>
    rename_i us ty
    cases t <;> simp only [Check.tupleTys?,Option.some.injEq] at ty <;> try contradiction
    subst us
    rename_i us
    split at run
    · contradiction
    rename_i len
    have count : ps.length = us.length := by symm; simpa using len
    obtain ⟨_,_,slot,rest⟩ := BodyHistory.bindRun run
    cases slot
    obtain ⟨_,_,checks,done⟩ := BodyHistory.bindRun rest
    cases done
    intro Φ a c raw x root ξ τ v n k same layout safe mode read scan le
    obtain ⟨cs,rfl,size,compat⟩ := rawTuple same
    have checked := (BodyExpr.compatibleLayout same).symm.trans layout
    obtain ⟨ts,rfl,mapped,items⟩ := Guard.tupleLayout (a := c) layout
    cases k with
    | zero => rw [BodyLimits.pattern.eq_def] at scan; contradiction
    | succ k =>
      cases n with
      | zero => contradiction
      | succ n =>
        rw [BodyLimits.pattern.eq_def] at scan
        have seen := (Guard.loopSeen (binding := true) (xs := (ps.zip cs).zipIdx)
          (k := k-1) (a := a) (s := s) (n := k+1-1-(ps.zip cs).length) scan).2
        obtain ⟨ys,sub,valid⟩ := parts (i := 0) (j := ps.length) (o := o)
          (b := push b ⟨.tuple,.tuple us,.none⟩) ih count size (by simp) compat checks safe
          (read.cast "a tuple") (by simpa [Guard.Layouts] using items) seen (show k-1 ≤ n by omega)
        rw [bindingWrites.eq_def]
        have len' := count.trans size.symm
        simp only [len',bne_self_eq_false,Bool.false_eq_true,↓reduceIte,mapped,Bind.bind,Except.bind]
        unfold project at sub
        simp only [Bind.bind,Except.bind] at sub
        rw [sub]
        rcases mode with rfl | ⟨rfl,rfl⟩
        · exact ⟨_,rfl,Valid.append (nestedSlot checked safe read) valid⟩
        · exact ⟨_,rfl,Valid.append (aliasSlot (origin := .tuple) checked safe) valid⟩
  · obtain ⟨_,_,_,bad⟩ := BodyHistory.bindRun run
    contradiction

theorem checked (d : Nat) : Induction d := by
  induction d with
  | zero =>
    intro b z p t o run
    rw [Check.letPatternAt] at run
    contradiction
  | succ d ih =>
    rintro b z ⟨kind,sp⟩ t o run
    cases kind
    case tuple ps => exact tuple ih run
    case named =>
      intro Φ a c raw x root ξ τ v n k same layout safe mode read scan le
      cases k <;> rw [BodyLimits.pattern.eq_def] at scan <;> contradiction
    all_goals rw [Check.letPatternAt] at run <;> try contradiction
    case path q =>
      split at run <;> try contradiction
      cases run
      intro Φ a c raw x root ξ τ v n k same layout safe mode read scan le
      cases n with
      | zero => have := Nat.eq_zero_of_le_zero le; subst k; rw [BodyLimits.pattern.eq_def] at scan; contradiction
      | succ n =>
        exact ⟨_,rfl,named (y := Check.pathText q) (o := o)
          ((BodyExpr.compatibleLayout same).symm.trans layout) safe read⟩
    case wild =>
      cases run
      intro Φ a c raw x root ξ τ v n k same layout safe mode read scan le
      cases n with
      | zero => have := Nat.eq_zero_of_le_zero le; subst k; rw [BodyLimits.pattern.eq_def] at scan; contradiction
      | succ n =>
        exact ⟨_,rfl,named (y := "_") (o := .none)
          ((BodyExpr.compatibleLayout same).symm.trans layout) safe read⟩

def start (bound : Bool) (b : St) (t : CTy) : St :=
  if bound then push b ⟨.step,t,.none⟩ else b

/-- Both checker runs start their tuple at the recorded result type.
A step additionally exports the original result under its step slot. -/
theorem binding {bound : Bool} {Γ : TyEnv} (frame : Frame b Γ c)
    (sep : Separate c) (spare : Spare c) (slots : TupleTargets c)
    (run : (Check.letPatternAt d (.mk (.tuple ps) s) t o).run (start bound b t) = .ok ((),z))
    (compat : Check.compatible raw t = true) (layout : lay c.st layDepth raw = some τ)
    (scan : BodyLimits.pattern a true n raw (.mk (.tuple ps) s) = .ok ()) :
    ∃ r, PatternChild Φ c n (.mk (.tuple ps) s) raw τ r bound ∧
      ∀ Δ, Preserves c Γ Δ → Ready r.lets (Δ.extend (c.temp "l") τ) ∧
        Frame z (letEnv r.lets (Δ.extend (c.temp "l") τ)) r.cx := by
  have safe : Safe c.deeper (c.temp "l") := by
    refine ⟨fun y => c.temp_ne_name c _ y,?_⟩
    intro j eq
    have := slotRoles (c := c) (i := c.tempDepth) (j := j) (.inl rfl) (.inr (.inr rfl)) eq
    contradiction
  obtain ⟨ws,ok,valid⟩ := checked d run compat (c := c.deeper) layout safe
    (root := some (c.temp "l")) (.inr ⟨rfl,rfl⟩)
    (Guard.variableRead (Φ := Φ)) scan (Nat.le_refl _)
  let plan := if bound then .alias .step (c.temp "l") :: ws else ws
  have all : Valid c.deeper (c.temp "l") τ b z plan := by
    cases bound
    · exact valid
    · have source := (BodyExpr.compatibleLayout compat).symm.trans layout
      intro Γ ls input
      exact Valid.append (aliasSlot (c := c.deeper) (origin := .step) source safe) valid input
  refine ⟨⟨trueO,true,plan.filterMap BindingWrite.toLet,
    { c.deeper with locals := plan.foldl (fun ls w => w.localEntry :: ls) c.locals }⟩,
    ⟨?_,rfl⟩,?_⟩
  · unfold matchBinding
    rw [ok]
    cases bound <;> rfl
  · intro Δ ext
    have input : Input c.deeper (c.temp "l") τ b (Δ.extend (c.temp "l") τ) c.locals :=
      ⟨(frame.preserve ext).temp spare (.inl rfl),sep,slots,by simp [TyEnv.extend]⟩
    obtain ⟨ready,post⟩ := all input
    exact ⟨ready,post.frame⟩

end TupleLet
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
