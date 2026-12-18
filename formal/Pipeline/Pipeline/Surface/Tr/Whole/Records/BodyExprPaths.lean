import Pipeline.Surface.Tr.Whole.Records.BodyExprTuple

/-! F0019, #440. Resolutions from value paths and the layouts of nullary
constructors, including constructors next to nonempty payloads. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St V Res)
open BodyHistory (bindRun)

variable {b z : St} {d : Nat} {v : V} {p : _root_.Surface.Path}
  {sp : Span} {w : Option Check.Ty}

/-- Each successful path calls noteRes. Constants alone continue through
a type lookup after that call. -/
inductive PathEnd (d : Nat) (p : _root_.Surface.Path) (w : Option Check.Ty)
    (b : St) (v : V) (z : St) : Prop where
  | local_ {x : Ident} (single : p.segments = [x])
      (visible : (b.body.scopes.findSome? fun sc => sc.lookup x.text) = some (v.ty,v.plain))
      (write : (Check.noteRes p.span (.local_ x.text)).run b = .ok ((),z))
  | const {key u a} {x : Ident}
      (home : (Check.scopedPath p).run b = .ok ((u,[x]),b))
      (name : key = b.units[u]!.pre ++ x.text) (declared : b.consts.contains key = true)
      (write : (Check.noteRes p.span (.const key)).run b = .ok ((),a))
      (look : (Check.constTyAt d key x.span).run a = .ok (v.ty,z))
  | atom {tid i atoms} {x : Ident} (single : p.segments = [x])
      (found : b.atoms.get? x.text = some atoms) (entry : (tid,i) ∈ atoms)
      (ty : v.ty = .def_ tid) (ctx : Check.ctxIsModelConst b.body.ctx = true)
      (write : (Check.noteRes p.span (.atom tid i)).run b = .ok ((),z))
  | ctor {i a cs u}
      (pick : (Check.resolveCtorAt d p w).run b = .ok (some (v.ty,i),a))
      (decl : (Check.variantCtors v.ty).run a = .ok (cs,u))
      (empty : (cs.getD [])[i]!.fields.isEmpty = true)
      (write : (Check.noteRes p.span (.ctor v.ty i)).run u = .ok ((),z))

theorem pathRun (run : (Check.exprBodyAt (d+2) (.mk (.path p) sp) w).run b = .ok (v,z)) :
    PathEnd d p w b v z := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  rw [Check.pathExprAt.eq_def] at run
  dsimp -zeta only at run
  -- Keep each shared continuation once, in checker order.
  extract_lets constTy resolveCtor site name missing needType notAtom ctor atom global at run
  suffices (global ()).run b = .ok (v,z) → PathEnd d p w b v z by
    split at run
    · obtain ⟨_,_,found,tail⟩ := bindRun run
      cases found
      split at tail
      · obtain ⟨_,_,write,last⟩ := bindRun tail
        cases last
        exact .local_ (by assumption) (by assumption) write
      · exact this tail
    · exact this run
  clear run
  intro run
  obtain ⟨pair,u,home,rest⟩ := bindRun run
  have same : u = b := by cases home; rfl
  subst u
  obtain ⟨unit,names⟩ := pair
  suffices (atom ()).run b = .ok (v,z) → PathEnd d p w b v z by
    split at rest
    · rename_i n single
      change names = [n] at single
      subst names
      obtain ⟨_,_,get₁,rest⟩ := bindRun rest
      cases get₁
      obtain ⟨_,_,get₂,rest⟩ := bindRun rest
      cases get₂
      split at rest
      · obtain ⟨_,_,write,rest⟩ := bindRun rest
        obtain ⟨_,_,look,last⟩ := bindRun rest
        cases last
        exact .const (x := n) (u := unit) home
          rfl (by assumption) write look
      · exact this rest
    · exact this rest
  clear run rest
  intro run
  suffices (ctor ()).run b = .ok (v,z) → PathEnd d p w b v z by
    unfold atom at run
    split at run
    · rename_i x single
      obtain ⟨_,_,get₁,rest⟩ := bindRun run
      cases get₁
      split at rest
      · obtain ⟨_,_,get₂,rest⟩ := bindRun rest
        cases get₂
        split at rest
        · rename_i as_ found
          dsimp only at rest
          split at rest
          · rename_i tid i hit
            obtain ⟨_,_,write,last⟩ := bindRun rest
            cases last
            refine .atom single found ?_ rfl (by assumption) write
            split at hit
            · exact List.mem_of_find?_eq_some hit
            · split at hit
              · exact List.mem_of_mem_head? hit
              · contradiction
          · exact this rest
        · exact this rest
      · exact this rest
    · exact this run
  clear run
  intro run
  obtain ⟨_,_,pick,rest⟩ := bindRun run
  split at rest
  · obtain ⟨_,_,decl,rest⟩ := bindRun rest
    dsimp only at rest
    split at rest
    · obtain ⟨_,_,write,last⟩ := bindRun rest
      cases last
      exact .ctor pick decl (by assumption) write
    · obtain ⟨_,_,bad,_⟩ := bindRun rest
      contradiction
  · dsimp only [notAtom,needType,missing] at rest
    repeat' first | contradiction | obtain ⟨_,_,_,rest⟩ := bindRun rest | split at rest

inductive PathForm (p : _root_.Surface.Path) : ExprKind → Prop where
  | simple : PathForm p (.path p)
  | member {args m} : PathForm p (.genericPath p args (some m))

theorem genericRun {args m}
    (run : (Check.exprBodyAt (d+1) (.mk (.genericPath p args (some m)) sp) w).run b =
      .ok (v,z)) :
    ∃ key a u cs i,
      (Check.qualify p).run b = .ok (key,a) ∧
      (Check.instGenericAt d key args sp).run a = .ok (v.ty,u) ∧
      ∃ s, (Check.variantCtors v.ty).run u = .ok (some cs,s) ∧
        cs.findIdx? (·.name == m.text) = some i ∧ cs[i]!.fields.isEmpty = true ∧
        (Check.noteRes p.span (.ctor v.ty i)).run s = .ok ((),z) := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  obtain ⟨key,a,qualify,rest⟩ := bindRun run
  obtain ⟨_,_,read,rest⟩ := bindRun rest
  cases read
  split at rest
  · obtain ⟨vt,u,inst,rest⟩ := bindRun rest
    obtain ⟨_,_,decl,rest⟩ := bindRun rest
    split at rest
    · split at rest
      · split at rest
        · obtain ⟨_,_,write,last⟩ := bindRun rest
          cases last
          exact ⟨_,_,_,_,_,qualify,inst,_,decl,by assumption,by assumption,write⟩
        · obtain ⟨_,_,bad,_⟩ := bindRun rest
          contradiction
      · contradiction
    · contradiction
  · contradiction

/-- Recording a constructor cannot change the declaration just read.
The remaining lookup obligation can start at the actual body result. -/
theorem variantAfter {u cs i t}
    (decl : (Check.variantCtors t).run b = .ok (cs,u))
    (write : (Check.noteRes sp (.ctor t i)).run u = .ok ((),z)) :
    (Check.variantCtors t).run z = .ok (cs,z) := by
  have same : u.types = z.types := by
    unfold Check.noteRes at write
    obtain ⟨_,_,read,rest⟩ := bindRun write
    cases read
    repeat' first | solve | cases rest; rfl
                  | split at rest
  cases t <;> try cases decl; rfl
  simp only [Check.variantCtors,Check.defOf,StateT.run_bind,StateT.run_get,
    StateT.run_pure,pure_bind] at decl ⊢
  rename_i id
  cases h : b.types[id]!.kind <;> rw [h] at decl <;> cases decl <;> rw [← same,h] <;> rfl

private theorem sameRes {x y : Res} (h : (x == y) = true) : x = y := by
  cases x <;> cases y <;> simp_all [BEq.beq,Check.instBEqRes.beq]
  exact eq_of_beq h.1

/-- Compare the slot written by this path with the final effective read.
An instance may keep an older entry, so it also needs conflict freedom. -/
def ResolutionAt (c : Cx) (sp : Span) (z : St) : Prop :=
  if z.inMono || z.synthetic then
    z.resClash.contains (some c.key,c.unit,sp.lo,sp.hi) = false ∧
    z.monoRes.get? (c.key,c.unit,sp.lo,sp.hi) = c.resAtRec c.unit sp
  else z.resAt.get? (c.unit,sp.lo,sp.hi) = c.resAtRec c.unit sp

theorem ResolutionAt.read {c : Cx} {r : Res} (h : ResolutionAt c sp z)
    (recording : (z.record = true ∧ z.cur = c.unit) ∧ z.within = some c.key)
    (write : (Check.noteRes sp r).run b = .ok ((),z)) :
    c.resAtRec c.unit sp = some r := by
  obtain ⟨⟨recording,unit⟩,active⟩ := recording
  unfold Check.noteRes at write
  obtain ⟨_,_,get₁,rest⟩ := bindRun write
  clear write
  cases get₁
  split at rest
  · cases rest
    simp_all
  split at rest
  · split at rest
    · cases rest
      rename_i inst _ key owner
      simp only [ResolutionAt,inst,↓reduceIte] at h
      obtain ⟨clean,read⟩ := h
      rw [owner] at active
      cases active
      rw [← read,← unit,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew]
      rw [← unit] at clean
      by_cases mem : (c.key,b.cur,sp.lo,sp.hi) ∈ b.monoRes
      · simp only [Check.St.afterRes,Std.HashMap.get?_eq_getElem?,
          Std.HashMap.getElem?_eq_some_getElem mem, Option.any_some] at clean
        simp only [mem, not_true, and_false, ↓reduceIte, Std.HashMap.getElem?_eq_some_getElem mem]
        split at clean
        · simp at clean
        · rename_i agree
          exact congrArg some (sameRes (by simpa [bne] using agree))
      · simp [mem]
    · cases rest
      simp_all
  · cases rest
    rename_i mode
    simp only [ResolutionAt,mode,Bool.false_eq_true,↓reduceIte] at h
    rw [← h,← unit,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert]
    simp

open TypedTLA
open Front (lay layAll layCtors layDepth)

/-- The final declaration must still describe the constructor list
observed by variantCtors. Options have their own built-in declaration. -/
inductive DeclaredCtors (st : St) : Check.Ty → List Check.Ctor → Prop where
  | option {t} : DeclaredCtors st (.option t) [⟨"None",[]⟩,⟨"Some",[⟨"0",t⟩]⟩]
  | variant {id name cs} (visible : st.opaqueTys.contains id = false)
      (decl : st.types[id]? = some ⟨name,.variant cs⟩) : DeclaredCtors st (.def_ id) cs

variable {c : Cx} {n i : Nat} {t : Check.Ty} {τ : Ty}
  {ts : List Ty} {cs : List Check.Ctor} {Φ : FnTyEnv} {Γ : TyEnv}

theorem fieldLayouts {fs : List Check.Ty} (le : n ≤ layDepth)
    (h : layAll c.st n fs = some ts) : fs.mapM c.lay = .ok ts := by
  induction fs generalizing n ts with
  | nil =>
    cases n <;> rw [layAll] at h
    · contradiction
    cases h; rfl
  | cons f fs ih =>
    cases n with
    | zero => rw [layAll] at h; contradiction
    | succ n =>
      rw [layAll] at h
      cases hd : lay c.st n f with
      | none => rw [hd] at h; contradiction
      | some σ =>
        rw [hd] at h
        cases tl : layAll c.st n fs with
        | none => rw [tl] at h; contradiction
        | some us =>
          rw [tl] at h
          cases h
          have hit : c.lay f = .ok σ := by
            unfold Cx.lay
            rw [layoutMore (by omega : n ≤ layDepth) hd]
            rfl
          rw [List.mapM_cons,hit,ih (by omega) tl]
          rfl

private theorem payloadLayouts (le : n ≤ layDepth) (h : layCtors c.st n cs = some ts) :
    ((cs.map fun k => k.fields.map (·.ty)).mapM fun fs => do
      return Front.payloadTy (← fs.mapM c.lay)) = .ok ts ∧
    ∀ j, j < cs.length → cs[j]!.fields.isEmpty = true → ts[j]? = some .bool := by
  induction cs generalizing n ts with
  | nil =>
    cases n <;> rw [layCtors] at h
    · contradiction
    cases h; exact ⟨rfl,by simp⟩
  | cons k cs ih =>
    cases n with
    | zero => rw [layCtors] at h; contradiction
    | succ n =>
      rw [layCtors] at h
      cases hd : layAll c.st n (k.fields.map (·.ty)) with
      | none => rw [hd] at h; contradiction
      | some fs =>
        rw [hd] at h
        cases tl : layCtors c.st n cs with
        | none => rw [tl] at h; contradiction
        | some us =>
          rw [tl] at h
          cases h
          obtain ⟨tail,slot⟩ := ih (by omega) tl
          constructor
          · rw [List.map_cons,List.mapM_cons,fieldLayouts (by omega) hd,tail]
            rfl
          · intro j bound empty
            cases j with
            | zero =>
              simp at empty
              rw [empty,List.map_nil] at hd
              cases n <;> rw [layAll] at hd
              · contradiction
              cases hd; rfl
            | succ j =>
              exact slot j (Nat.lt_of_succ_lt_succ bound) (by simpa using empty)

theorem DeclaredCtors.payload (decl : DeclaredCtors c.st t cs)
    (bound : i < cs.length) (empty : cs[i]!.fields.isEmpty = true)
    (layout : lay c.st layDepth t = some τ) :
    ∃ ts, c.payloadTys t = .ok ts ∧ τ = Front.sumTy ts ∧ ts[i]? = some .bool := by
  rw [show layDepth = (layDepth-1)+1 from rfl] at layout
  cases decl with
  | option =>
    rename_i t
    rw [lay] at layout
    have zero : i = 0 := by
      cases i with
      | zero => rfl
      | succ i =>
        have : i = 0 := by simp at bound; omega
        subst i; contradiction
    subst i
    cases ht : lay c.st (layDepth-1) t with
    | none => rw [ht] at layout; contradiction
    | some σ =>
      rw [ht] at layout
      cases layout
      have obs : c.lay t = .ok σ := by
        unfold Cx.lay
        rw [layoutMore (Nat.sub_le ..) ht]
        rfl
      refine ⟨[.bool,σ],?_,rfl,rfl⟩
      simp only [Cx.payloadTys,Cx.ctors,Bind.bind,Except.bind,Pure.pure,Except.pure,
        List.mapM_cons,List.mapM_nil,obs]
      rfl
  | variant visible slot =>
    rw [lay] at layout
    simp only [visible,Bool.false_eq_true,↓reduceIte,slot,Bind.bind,Option.bind,
      Pure.pure] at layout
    cases hs : layCtors c.st (layDepth-1) cs with
    | none => rw [hs] at layout; contradiction
    | some ts =>
      rw [hs] at layout
      cases layout
      obtain ⟨read,atIndex⟩ := payloadLayouts (Nat.sub_le ..) hs
      refine ⟨ts,?_,rfl,atIndex i bound empty⟩
      simp only [Cx.payloadTys,Cx.ctors,slot,Bind.bind,Except.bind,Pure.pure,Except.pure]
      exact read

/-- Only the selected slot needs a Boolean payload. Neighbouring
constructors may carry arbitrary fields. -/
theorem nullaryAt (hit : ts[i]? = some .bool) :
    ∃ tm : Tm Φ Γ (Front.sumTy ts), nullary ts i = .ok tm := by
  unfold nullary
  induction ts generalizing i with
  | nil => simp at hit
  | cons t ts ih =>
    cases ts with
    | nil =>
      cases i <;> simp at hit
      subst t
      exact ⟨Tm.boolLit false,rfl⟩
    | cons u us =>
      cases i with
      | zero =>
        simp at hit
        subst t
        exact ⟨Tm.inl (Front.sumTy (u :: us)) (Tm.boolLit false),rfl⟩
      | succ i =>
        obtain ⟨tm,ok⟩ := ih (i := i) hit
        refine ⟨Tm.inr t tm,?_⟩
        change (do let arg ← Tm.inject (u :: us) i (Φ := Φ) (Γ := Γ) ⟨.bool,Tm.boolLit false⟩
                   pure (Tm.inr t arg)) = .ok (Tm.inr t tm)
        rw [ok]
        rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
