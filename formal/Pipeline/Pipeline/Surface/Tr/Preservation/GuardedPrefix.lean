import Pipeline.Surface.Tr.Preservation.GuardedRead

/-!
# Experimental #249, lexical bindings on both sides of a guard

Each let consumes two units of translation fuel and extends the scope
after its initializer. Each guard consumes one and keeps the same scope.
The checker visits every statement even if evaluation would stop early.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
open _root_.Surface LocalTail

variable {s : Schema} {ss : List SStmt} {w : Writes} {lo k : Nat} {env : Env} {sc : Scope}

theorem require_tail {tail d ps xs e n} (stmt : Span) (test : Test "x" e w n)
    (fuel : 6*n ≤ d+24) (bound : ∀ p ∈ w.names, p.2 ∈ sc.map Prod.fst)
    (rest : Recording.FramedTail tail d sc ss ps xs) :
    Recording.FramedTail tail d sc (.require e stmt :: ss)
      (ps ++ w.types) (xs ++ w.names) := by
  intro s h id st frame slots live
  obtain ⟨req,next,seen⟩ := require_visible d stmt test fuel bound slots live
  obtain ⟨out,last⟩ := rest next seen
  refine ⟨out,?_⟩
  rw [Mixed.write_append]
  unfold Recording.visitTail at last ⊢
  simp only [List.forIn_cons,StateT.run_bind,req,Recording.ok_bind]
  exact last

theorem require_framed_at {pos d ps xs e n} (stmt : Span) (test : Test "x" e w n)
    (fuel : 6*n ≤ d+24) (bound : ∀ p ∈ w.names, p.2 ∈ sc.map Prod.fst)
    (rest : Recording.FramedAt pos d sc ss ps xs) :
    Recording.FramedAt pos d sc (.require e stmt :: ss)
      (ps ++ w.types) (xs ++ w.names) :=
  require_tail (tail := readX pos) stmt test fuel bound rest

theorem require_framed {d ps xs e n} (stmt : Span) (test : Test "x" e w n)
    (fuel : 6*n ≤ d+24) (bound : ∀ p ∈ w.names, p.2 ∈ sc.map Prod.fst)
    (rest : Recording.Framed d sc ss ps xs) :
    Recording.Framed d sc (.require e stmt :: ss)
      (ps ++ w.types) (xs ++ w.names) :=
  require_framed_at (pos := 168) stmt test fuel bound rest

/-- Extract the two statement rules from the very same source loop. -/
theorem Input.guard_loop (input : Input s (blockAt ⟨lo,181⟩ (ss,useX))) :
    ∃ (f : BlockStep) (final : Env × List Size), LetStep s 14 f ∧
      (∀ e stmt env sizes out, f (.require e stmt) (env,sizes) = some out →
        ∃ t, expr s true 14 env false (some .bool) e = some t ∧
          out = .yield (env,node [t.size] :: sizes)) ∧
      forIn ss ([("x",SortTy.int),("self",.state)],[]) f = some final ∧
      ∀ z ∈ final.2, z.depth < 10 := by
  obtain ⟨_,run,size⟩ := input.block
  obtain ⟨_,f,final,step,req,loop,limit⟩ := statement_loop run
  exact ⟨f,final,step,req,loop,fun z mem => Nat.lt_of_lt_of_le (limit z mem) size⟩

/-- Existence alone suffices. Alignment determines the sort and the
checker slot. At the outer choice the only earlier local is x. -/
def Earlier (ns : List String) (env : Env) :=
  ∀ z ∈ ns, ∃ t, env.lookup z = some t

theorem Earlier.start : Earlier ["x"] [("x",.int),("self",.state)] := by
  intro z mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨.int,rfl⟩

theorem Earlier.push {ns} (a : Earlier ns env) (x : String) :
    Earlier (x :: ns) ((x,.int) :: env) := by
  intro z mem
  simp only [List.lookup_cons]
  split
  · exact ⟨_,rfl⟩
  · rename_i ne
    rcases List.mem_cons.mp mem with rfl | old
    · simp at ne
    · exact a z old

/-- A constructor spelling only counts as a copy when the initializer
finds a local in the environment before the declaration. -/
theorem Initializer.integer {ns e flat n d t} (bare : Initializer ns e)
    (enums : s.enums = [("E",["A","B"])]) (ctx : Aligned env sc) (prior : Earlier ns env)
    (tree : Operand e w flat n) (run : expr s true d env false none e = some t) :
    t.ty = .int := by
  rcases bare with old | ⟨r,rfl,ne,mem⟩
  · exact series_int enums ctx tree old run
  obtain ⟨ty,found⟩ := prior _ mem
  cases d with
  | zero => contradiction
  | succ d =>
    unfold LocalRef.name at run
    rw [expr] at run
    simp only [resolveValue,found,Option.bind_eq_bind,Option.bind_some,pure,Option.some.injEq] at run
    subst t
    exact ctx.sorts _ _ ne found

/-- Reserve the fuel for the tail at the end of the independent loop.
Each statement consumes positive span, at most two units of translation
fuel, and extends the lexical scope only after checking its initializer. -/
theorem PrefixIn.derive {ns ns' pos stop reserve u endExpr d m} {f : BlockStep} {sizes final} (shape : PrefixIn pos u ns ns' ss lo w)
    (enums : s.enums = [("E",["A","B"])]) (step : LetStep s d f)
    (req : ∀ e stmt env sizes out, f (.require e stmt) (env,sizes) = some out →
      ∃ t, expr s true d env false (some .bool) e = some t ∧
        out = .yield (env,node [t.size] :: sizes))
    (ctx : Aligned env sc) (prior : Earlier ns env)
    (loop : forIn ss (env,sizes) f = some final)
    (depth : ∀ z ∈ final.2, z.depth < d) (lower : 143 ≤ lo) (upper : pos ≤ 233)
    (small : 2 ≤ d ∧ d ≤ 14) (checker : 72 ≤ m) (base : 48 ≤ reserve)
    (fuel : 2*(pos-lo) + reserve ≤ k) (width : pos < stop)
    (finish : ∀ {sc b}, Aligned final.1 sc → Earlier ns' final.1 → reserve ≤ b →
      Fits ⟨pos,stop⟩ u ∧ Recording.FramedTail endExpr m sc [] u.types u.names ∧
      ∀ {id cx Δ}, Visible sc cx Δ → cx.fn = "step" → Mixed.Reads id cx u.types →
        NumericSites cx → Mixed.Names cx u.names → Preservation.Body id "n" cx Δ d b [] endExpr) :
    (∀ z ∈ sizes, z.depth < d) ∧ Fits ⟨lo,stop⟩ w ∧
    Recording.FramedTail endExpr m sc ss w.types w.names ∧
    ∀ {id cx Δ}, Visible sc cx Δ → cx.fn = "step" → Mixed.Reads id cx w.types →
      NumericSites cx → Mixed.Names cx w.names → Preservation.Body id "n" cx Δ d k ss endExpr := by
  induction shape generalizing env sc sizes k with
  | @finish ns lo room =>
    simp only [List.forIn_nil,pure,Option.some.injEq] at loop
    subst final
    obtain ⟨fits,done⟩ := finish (b := k) ctx prior (by omega)
    exact ⟨depth,Sequential.widen fits ⟨room,width,Nat.le_refl _⟩,done⟩
  | @check ns ns' lo stmt l r sp w n ss v tree loc rest ih =>
    simp only [List.forIn_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at loop
    obtain ⟨out,first,tail⟩ := loop
    obtain ⟨t,run,rfl⟩ := req _ _ _ _ _ first
    have part : Syntax.Inside ⟨lo,pos⟩ sp := Mixed.within loc
    obtain ⟨left,width,right⟩ := part
    change lo ≤ sp.lo at left
    change sp.hi ≤ pos at right
    obtain ⟨b,rfl⟩ : ∃ b, k = b+5 := ⟨k-5,by omega⟩
    obtain ⟨before,fit,frames,form⟩ := ih (k := b+4) ctx prior
      tail (by omega) (by omega) finish
    have size := before _ (.head _)
    have child := child_depth (x := t.size) (.head [])
    have wide : Syntax.Located ⟨89,233⟩ (.mk (.binary .lt l r) sp) := by
      obtain ⟨d,p,hit,ok⟩ := loc
      exact ⟨d,p,hit,Syntax.Inside.trans (by unfold Syntax.Inside; dsimp; omega) ok⟩
    obtain ⟨height,bound,guard⟩ := aligned_lt_at (k := b) ctx (by omega) tree wide run
      (by omega) small.2
    refine ⟨fun z mem => before z (.tail _ mem),
      (tree.ranges loc).concat fit ?_ ?_ (Nat.le_refl _),?_,?_⟩
    · exact ⟨left,width,by change sp.hi ≤ stop; omega⟩
    · unfold Syntax.Inside
      dsimp
      omega
    · have names : ∀ p ∈ w.names, p.2 ∈ sc.map Prod.fst := by
        intro p mem
        obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp (bound p mem)
        simp [eq]
      intro s h id st frame slots live
      exact require_tail stmt tree (by omega) names frames slots live
    · intro id cx Δ visible fn hits disp names
      simp only [Writes.thenWrite] at hits names
      obtain ⟨later,uses⟩ := List.forall_mem_append.mp names
      obtain ⟨_,cond⟩ := guard (id := id) visible disp uses
      exact .require _ cond (form visible fn (List.forall_mem_append.mp hits).1 disp later)
  | @bind ns ns' lo p pat stmt e w flat n ss v x src tree bare loc rest ih =>
    simp only [List.forIn_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at loop
    obtain ⟨out,first,tail⟩ := loop
    obtain ⟨name,t,run,rfl⟩ := step _ _ _ _ _ _ _ _ first
    have ty := bare.integer enums ctx prior tree run
    rw [ty] at tail
    obtain ⟨left,width,right⟩ := Mixed.within loc
    change lo ≤ e.sp.lo at left
    change e.sp.hi ≤ pos at right
    obtain ⟨b,rfl⟩ : ∃ b, k = b+3 := ⟨k-3,by omega⟩
    obtain ⟨before,fit,frames,form⟩ := ih (k := b+1) (ctx.push x.text) (prior.push x.text)
      tail (by omega) (by omega) finish
    have size := before _ (.head _)
    have child := child_depth (x := t.size) (.tail leaf (.head []))
    have height := operand_depth tree run
    have wide : Syntax.Located ⟨89,233⟩ e := by
      obtain ⟨d,q,hit,ok⟩ := loc
      exact ⟨d,q,hit,Syntax.Inside.trans (by unfold Syntax.Inside; dsimp; omega) ok⟩
    obtain ⟨bound,num⟩ := operand_number (d := d) (k := b) tree wide run ty ctx.integers
      (by omega) (by omega)
    refine ⟨fun z mem => before z (.tail _ mem),
      (tree.ranges loc).1.concat fit ?_ ?_ (Nat.le_refl _),
      Recording.FramedTail.cons x p pat stmt tree (by omega) bound frames,?_⟩
    · exact ⟨left,width,by change e.sp.hi ≤ stop; omega⟩
    · unfold Syntax.Inside
      dsimp
      omega
    · intro id cx Δ visible fn hits disp names
      simp only [Writes.thenWrite] at hits names
      obtain ⟨later,uses⟩ := List.forall_mem_append.mp names
      obtain ⟨_,value⟩ := num (id := id) visible disp uses
      have dst : cx.name x.text ≠ "self" := by
        intro eq
        have len := congrArg String.length eq
        simp [Cx.name,fn] at len
        change 5 + x.text.length = 4 at len
        omega
      exact .bind x p pat stmt name src dst value
        (form (visible.push x.text) fn (List.forall_mem_append.mp hits).1 disp later)

  | @shift ns ns' lo ss v q rest ih =>
    simp only [List.forIn_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at loop
    obtain ⟨out,first,tail⟩ := loop
    obtain ⟨_,tree⟩ := Levels.shift_tree lo q
    obtain ⟨name,t,run,rfl⟩ := step _ _ _ _ _ _ _ _ first
    have ty := series_int enums ctx tree (by intro r h; cases h) run
    rw [ty] at tail
    have room := rest.room
    obtain ⟨b,rfl⟩ : ∃ b, k = b+8 := ⟨k-8,by omega⟩
    obtain ⟨before,fit,frames,form⟩ := ih (k := b+6) (ctx.push "x") (prior.push "x")
      tail (by omega) (by omega) finish
    have left : Fits ⟨lo,lo+3⟩ (Levels.shiftWrites lo) := by
      constructor <;> constructor <;> simp [Levels.shiftWrites,Syntax.Inside,Mixed.Distinct,Span.mk.injEq]
    refine ⟨fun z mem => before z (.tail _ mem),left.concat fit ?_ ?_ (Nat.le_refl _),
      Recording.FramedTail.cons (Witness.ident "x" lo) _ _ _ tree (by omega) ?_ frames,?_⟩
    · unfold Syntax.Inside; dsimp; omega
    · unfold Syntax.Inside; dsimp; omega
    · intro u mem
      obtain rfl := List.mem_singleton.mp mem
      exact ctx.returnX
    · intro id cx Δ visible fn hits disp names
      obtain ⟨j,rfl⟩ : ∃ j, d = j+2 := ⟨d-2,by omega⟩
      simp only [Writes.thenWrite] at hits names
      obtain ⟨later,uses⟩ := List.forall_mem_append.mp names
      obtain ⟨seen,typed⟩ := visible "x" ctx.returnX
      have dst : cx.name "x" ≠ "self" := by simp [Cx.name,fn]
      have l := disp ⟨lo+1,lo+2⟩ (by unfold Syntax.Inside; dsimp; omega)
      have r := disp ⟨lo+2,lo+3⟩ (by unfold Syntax.Inside; dsimp; omega)
      exact .bind (Witness.ident "x" lo) _ _ _ name (by change "x" ≠ "self"; decide) dst
        (.op _ true (.read (Witness.ident "x" (lo+1)) (uses _ (.head _)) seen typed)
          (.lit q r) l r) (form (visible.push "x") fn (List.forall_mem_append.mp hits).1 disp later)

theorem Prefix.derive {pos stop reserve u endExpr d m} {f : BlockStep} {sizes final} (shape : Prefix pos u ss lo w)
    (enums : s.enums = [("E",["A","B"])]) (step : LetStep s d f)
    (req : ∀ e stmt env sizes out, f (.require e stmt) (env,sizes) = some out →
      ∃ t, expr s true d env false (some .bool) e = some t ∧
        out = .yield (env,node [t.size] :: sizes))
    (ctx : Aligned env sc) (loop : forIn ss (env,sizes) f = some final)
    (depth : ∀ z ∈ final.2, z.depth < d) (lower : 143 ≤ lo) (upper : pos ≤ 233)
    (small : 2 ≤ d ∧ d ≤ 14) (checker : 72 ≤ m) (base : 48 ≤ reserve)
    (fuel : 2*(pos-lo) + reserve ≤ k) (width : pos < stop)
    (finish : ∀ {sc b}, Aligned final.1 sc → reserve ≤ b →
      Fits ⟨pos,stop⟩ u ∧ Recording.FramedTail endExpr m sc [] u.types u.names ∧
      ∀ {id cx Δ}, Visible sc cx Δ → cx.fn = "step" → Mixed.Reads id cx u.types →
        NumericSites cx → Mixed.Names cx u.names → Preservation.Body id "n" cx Δ d b [] endExpr) :
    (∀ z ∈ sizes, z.depth < d) ∧ Fits ⟨lo,stop⟩ w ∧
    Recording.FramedTail endExpr m sc ss w.types w.names ∧
    ∀ {id cx Δ}, Visible sc cx Δ → cx.fn = "step" → Mixed.Reads id cx w.types →
      NumericSites cx → Mixed.Names cx w.names → Preservation.Body id "n" cx Δ d k ss endExpr := by
  obtain ⟨_,pre⟩ := shape.inScope []
  exact pre.derive (reserve := reserve) enums step req ctx (by simp [Earlier]) loop depth
    lower upper small checker base fuel width (fun aligned _ enough => finish aligned enough)

theorem StatementsAt.derive {pos g d m} {f : BlockStep} {sizes final} (shape : StatementsAt pos g ss lo w)
    (enums : s.enums = [("E",["A","B"])]) (step : LetStep s d f)
    (req : ∀ e stmt env sizes out, f (.require e stmt) (env,sizes) = some out →
      ∃ t, expr s true d env false (some .bool) e = some t ∧
        out = .yield (env,node [t.size] :: sizes))
    (ctx : Aligned env sc) (loop : forIn ss (env,sizes) f = some final)
    (depth : ∀ z ∈ final.2, z.depth < d) (lower : 143 ≤ lo) (upper : pos ≤ 233)
    (small : 2 ≤ d ∧ d ≤ 14) (checker : 72 ≤ m) (fuel : 2*(pos-lo) + 48 ≤ k) :
    (∀ z ∈ sizes, z.depth < d) ∧ Fits ⟨lo,pos+10⟩ w ∧
    Recording.FramedAt pos m sc ss w.types w.names ∧
    ∀ {id cx Δ}, Visible sc cx Δ → cx.fn = "step" → Mixed.Reads id cx w.types →
      NumericSites cx → Mixed.Names cx w.names → Preservation.Body id "n" cx Δ d k ss (readX pos) := by
  have fit : Fits ⟨pos,pos+10⟩ (localResult pos) := by
    constructor <;> constructor <;>
      simp [localResult,returned,xNames,Syntax.Inside,Mixed.Distinct,Span.mk.injEq]
  refine shape.toPrefix.derive (endExpr := readX pos) enums step req ctx loop depth lower upper
    small checker (Nat.le_refl _) fuel (by omega) ?_
  intro sc b aligned enough
  obtain ⟨r,rfl⟩ : ∃ r, b = r+8 := ⟨b-8,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, d = j+2 := ⟨d-2,by omega⟩
  refine ⟨fit,Recording.FramedAt.finish pos m aligned.returnX,?_⟩
  intro id cx Δ visible _ hits _ names
  obtain ⟨seen,typed⟩ := visible "x" aligned.returnX
  exact .ret _ _ rfl (hits _ (.head _))
    (.read (Witness.ident "x" (pos+7)) (names _ (.head _)) seen typed)

theorem Statements.deriveAt {g d m} {f : BlockStep} {sizes final} (shape : Statements g ss lo w)
    (enums : s.enums = [("E",["A","B"])]) (step : LetStep s d f)
    (req : ∀ e stmt env sizes out, f (.require e stmt) (env,sizes) = some out →
      ∃ t, expr s true d env false (some .bool) e = some t ∧
        out = .yield (env,node [t.size] :: sizes))
    (ctx : Aligned env sc) (loop : forIn ss (env,sizes) f = some final)
    (depth : ∀ z ∈ final.2, z.depth < d) (lower : 143 ≤ lo)
    (small : 2 ≤ d ∧ d ≤ 14) (checker : 72 ≤ m) (fuel : 2*(168-lo) + 48 ≤ k) :
    (∀ z ∈ sizes, z.depth < d) ∧ Fits ⟨lo,181⟩ w ∧
    Recording.Framed m sc ss w.types w.names ∧
    ∀ {id cx Δ}, Visible sc cx Δ → cx.fn = "step" → Mixed.Reads id cx w.types →
      NumericSites cx → Mixed.Names cx w.names → Preservation.Body id "n" cx Δ d k ss useX := by
  obtain ⟨before,fit,frames,form⟩ := shape.atReturn.derive enums step req ctx loop depth
    lower (by decide) small checker fuel
  have room := shape.room
  exact ⟨before,Sequential.widen fit (by unfold Syntax.Inside; dsimp; omega),frames,form⟩

theorem Statements.derive {g} {f : BlockStep} {sizes final} (shape : Statements g ss lo w)
    (enums : s.enums = [("E",["A","B"])]) (step : LetStep s 14 f)
    (req : ∀ e stmt env sizes out, f (.require e stmt) (env,sizes) = some out →
      ∃ t, expr s true 14 env false (some .bool) e = some t ∧
        out = .yield (env,node [t.size] :: sizes))
    (ctx : Aligned env sc) (loop : forIn ss (env,sizes) f = some final)
    (depth : ∀ z ∈ final.2, z.depth < 14) (lower : 143 ≤ lo)
    (fuel : 2*(168-lo) + 48 ≤ k) :
    (∀ z ∈ sizes, z.depth < 14) ∧ Fits ⟨lo,181⟩ w ∧
    Recording.Framed 99968 sc ss w.types w.names ∧
    ∀ {id cx Δ}, Visible sc cx Δ → cx.fn = "step" → Mixed.Reads id cx w.types →
      NumericSites cx → Mixed.Names cx w.names → Preservation.Body id "n" cx Δ 14 k ss useX := by
  exact Statements.deriveAt shape enums step req ctx loop depth lower (by decide) (by decide) fuel

theorem Guarded.derive {f : BlockStep} {sizes final} (shape : Guarded ss lo w)
    (enums : s.enums = [("E",["A","B"])]) (step : LetStep s 14 f)
    (req : ∀ e stmt env sizes out, f (.require e stmt) (env,sizes) = some out →
      ∃ t, expr s true 14 env false (some .bool) e = some t ∧
        out = .yield (env,node [t.size] :: sizes))
    (ctx : Aligned env sc) (loop : forIn ss (env,sizes) f = some final)
    (depth : ∀ z ∈ final.2, z.depth < 14) (lower : 143 ≤ lo)
    (fuel : 2*(168-lo) + 48 ≤ k) :
    (∀ z ∈ sizes, z.depth < 14) ∧ Fits ⟨lo,181⟩ w ∧
    Recording.Framed 99968 sc ss w.types w.names ∧
    ∀ {id cx Δ}, Visible sc cx Δ → cx.fn = "step" → Mixed.Reads id cx w.types →
      NumericSites cx → Mixed.Names cx w.names → Preservation.Body id "n" cx Δ 14 k ss useX := by
  exact Statements.derive shape enums step req ctx loop depth lower fuel

theorem Guarded.layer (shape : Guarded ss lo w) (enums : s.enums = [("E",["A","B"])])
    (lower : 143 ≤ lo) (input : Input s (blockAt ⟨lo,181⟩ (ss,useX))) :
    Fits ⟨lo,181⟩ w ∧ Levels.Layer 99968 14 994 (ss,useX) w := by
  obtain ⟨_,_,step,req,loop,depth⟩ := input.guard_loop
  obtain ⟨_,fit,frames,form⟩ := shape.derive (k := 994) enums step req Aligned.start loop
    (fun z mem => Nat.lt_trans (depth z mem) (by decide)) lower (by omega)
  exact ⟨fit,fun p a live => frames.block p a live,form⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
