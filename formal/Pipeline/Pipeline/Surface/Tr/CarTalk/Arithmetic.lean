import Pipeline.Surface.Tr.CarTalk.Source

/-! Translation rules shared by the inline and recursive copies of pow.
Both the function environment and the local environment can change. -/

namespace Pipeline.Surface.Tr.CarTalk
open _root_.Surface TypedTLA

variable {p : Power} {st : Check.St} {cx : Cx} {k : Nat} {Φ : FnTyEnv} {Γ : TyEnv}
  {sp : Span} {n : Int} {e l r : SExpr} {v w : Tm Φ Γ .int}

theorem Reads.plain (h : Reads p st) (c : Cx) (eq : c.st = st) (sp : Span) :
    c.wantAtRec c.unit sp = none := by
  rw [Cx.wantAtRec,eq]
  simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_of_isEmpty h.want,
    Std.HashMap.getElem?_of_isEmpty h.monoWant]
  rfl

theorem Reads.typeAt {t : Check.Ty} (h : Reads p cx.st) (u : cx.unit = 0)
    (site : cx.st.tyAt.get? (0,sp.lo,sp.hi) = some t) : cx.tyAtRec cx.unit sp = some t := by
  rw [Cx.tyAtRec,u,site]
  simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_of_isEmpty h.monoTy]
  rfl

theorem Reads.resolve {r : Check.Res} (h : Reads p cx.st) (u : cx.unit = 0)
    (hit : cx.st.resAt.get? (0,sp.lo,sp.hi) = some r) :
    cx.resAtRec cx.unit sp = some r := by
  rw [Cx.resAtRec,u,hit]
  simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_of_isEmpty h.monoRes]
  rfl

theorem Reads.scalar (h : Reads p cx.st) (u : cx.unit = 0) (site : (sp.lo,sp.hi) ∈ ints) :
    bvAt cx sp = none := by
  rw [bvAt,h.typeAt u (h.numbers _ site)]; rfl

theorem Reads.num (h : Reads p cx.st) (u : cx.unit = 0) (site : (sp.lo,sp.hi) ∈ ints) :
    tr (k+1) Φ Γ cx (lit n sp) = .ok ⟨.int,Tm.intLit n⟩ := by
  unfold lit
  rw [tr.eq_def]
  simp only [h.plain cx rfl,h.scalar u site]
  rfl

theorem Reads.localAt {x y : String} (h : Reads p cx.st) (u : cx.unit = 0)
    (hit : cx.st.resAt.get? (0,sp.lo,sp.hi) = some (.local_ x))
    (name : cx.locals.lookup x = some y) (ok : Tm.var (Φ := Φ) (Γ := Γ) y = .ok ⟨.int,v⟩) :
    tr (k+2) Φ Γ cx (ref x sp) = .ok ⟨.int,v⟩ := by
  simp only [ref,tr,h.plain cx rfl,path,trPath,Cx.res,h.resolve u hit,
    Bind.bind,Except.bind,pure,Except.pure,name]
  exact ok

theorem atInt (hit : tr k Φ Γ cx e = .ok ⟨.int,v⟩) :
    trAt (k+1) Φ Γ cx .int e = .ok v := by
  rw [trAt.eq_def]
  change (do let t ← tr k Φ Γ cx e; t.at .int "an expression") = _
  rw [hit]; rfl

theorem atBool {b : Tm Φ Γ .bool} (hit : tr k Φ Γ cx e = .ok ⟨.bool,b⟩) :
    trAt (k+1) Φ Γ cx .bool e = .ok b := by
  rw [trAt.eq_def]
  change (do let t ← tr k Φ Γ cx e; t.at .bool "an expression") = _
  rw [hit]; rfl

theorem Reads.minus (s : Span) (h : Reads p cx.st)
    (a : bvAt cx l.sp = none) (b : bvAt cx r.sp = none)
    (hl : tr k Φ Γ cx l = .ok ⟨.int,v⟩) (hr : trAt k Φ Γ cx .int r = .ok w) :
    tr (k+2) Φ Γ cx (bin .sub l r s) = .ok ⟨.int,Tm.sub v w⟩ := by
  unfold bin
  rw [tr.eq_def]
  simp only [h.plain cx rfl]
  unfold trBinary
  rw [a,b,hl]
  change (do let t ← trAt k Φ Γ cx .int r; pure (⟨.int,Tm.sub v t⟩ : STm Φ Γ)) = _
  rw [hr]; rfl

theorem Reads.arith (mul : Bool) (s : Span) (h : Reads p cx.st)
    (a : bvAt cx l.sp = none) (b : bvAt cx r.sp = none)
    (hl : trAt k Φ Γ cx .int l = .ok v) (hr : trAt k Φ Γ cx .int r = .ok w) :
    tr (k+2) Φ Γ cx (bin (if mul then .mul else .add) l r s) =
      .ok ⟨.int,if mul then Tm.mul v w else Tm.add v w⟩ := by
  unfold bin
  rw [tr.eq_def]
  simp only [h.plain cx rfl]
  cases mul <;> simp only [↓reduceIte,Bool.false_eq_true] <;> unfold trBinary <;> rw [a,b,hl,hr] <;> rfl

theorem Reads.equal {τ : Ty} {v w : Tm Φ Γ τ} (s : Span) (h : Reads p cx.st)
    (a : bvAt cx l.sp = none) (b : bvAt cx r.sp = none)
    (hl : tr k Φ Γ cx l = .ok ⟨τ,v⟩) (hr : trAt k Φ Γ cx τ r = .ok w) :
    tr (k+2) Φ Γ cx (bin .eq l r s) = .ok ⟨.bool,Tm.eq v w⟩ := by
  unfold bin
  rw [tr.eq_def]
  simp only [h.plain cx rfl]
  unfold trBinary
  rw [a,b,hl]
  change (do let t ← trAt k Φ Γ cx τ r; pure (⟨.bool,Tm.eq v t⟩ : STm Φ Γ)) = _
  rw [hr]; rfl

theorem Reads.call {s t : Span} (h : Reads p cx.st) (u : cx.unit = 0)
    (site : (s.lo,s.hi) ∈ sites)
    (hit : inlineFn k Φ Γ cx "pow" none none [.mk none l,.mk none r] = .ok ⟨.int,v⟩) :
    tr (k+2) Φ Γ cx (invoke s l r t) = .ok ⟨.int,v⟩ := by
  unfold invoke
  rw [tr.eq_def]
  simp only [h.plain cx rfl]
  unfold ref path trCall
  simp only [pure,Except.pure,Bind.bind,Except.bind,h.resolve (sp := s) u (h.calls _ site)]
  exact hit

end Pipeline.Surface.Tr.CarTalk
