import Pipeline.Surface.Tr.Preservation.ChoiceList

/-!
# Experimental #249, source evidence for a returned copy

A constructor spelling can denote an integer local or a tag. Recover
the initializer's sort from the returned field only when intervening
statements leave the binding visible. Resolve the operand in the
environment before the binding.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
open _root_.Surface LocalTail

section
variable {ns : List String} {env : Env} {s : Schema} {j d : Nat} {ss : List SStmt}
  {e tail : SExpr} {w flat : Writes} {n : Nat}

/-- Only integer lookups require a lexical witness. A pushed name
need not denote an integer, even in a valid block. -/
def Covers (ns : List String) (env : Env) :=
  ∀ z, env.lookup z = some .int → z ≠ "self" ∧ z ∈ ns

theorem Covers.start : Covers ["x"] [("x",.int),("self",.state)] := by
  intro z hit
  simp only [List.lookup_cons] at hit
  split at hit
  · rename_i eq
    rw [eq_of_beq eq]
    decide
  · split at hit <;> contradiction

theorem Covers.push (cover : Covers ns env) {x ty} (src : x ≠ "self") :
    Covers (x :: ns) ((x,ty) :: env) := by
  intro z hit
  simp only [List.lookup_cons] at hit
  split at hit
  · rename_i eq
    rw [eq_of_beq eq]
    exact ⟨src,.head _⟩
  · obtain ⟨ne,mem⟩ := cover z hit
    exact ⟨ne,.tail _ mem⟩

theorem initializer_of_integer {t} (cover : Covers ns env) (tree : Operand e w flat n)
    (run : expr s true d env false none e = some t) (ty : t.ty = .int) :
    Initializer ns e := by
  cases tree with
  | use a => exact .inr ⟨a,rfl,cover _ (integer_path a run ty)⟩
  | lit | negative | pair | more => exact .inl (by intro r eq; cases eq)

/-- Keep the statement loop and its final expression from the same
source block. The offset j already includes the block's size charge. -/
def SourceLoop (s : Schema) (j d : Nat) (env : Env) (ss : List SStmt) (tail : SExpr) :=
  ∃ (f : BlockStep) (sizes : List Size) (final : Env × List Size), LetStep s d f ∧
    (∀ e stmt env sizes out, f (.require e stmt) (env,sizes) = some out →
      ∃ t, expr s true d env false (some .bool) e = some t ∧
        out = .yield (env,node [t.size] :: sizes)) ∧
    forIn ss (env,sizes) f = some final ∧ InputIn s final.1 j d tail

theorem InputIn.source_loop {p} (input : InputIn s env j (d+1) (blockAt p (ss,tail))) :
    SourceLoop s (j+2) d env ss tail := by
  obtain ⟨_,run,size⟩ := input.block
  obtain ⟨f,final,step,req,loop,_,t,ret,small⟩ := statement_loop_tail run
  exact ⟨f,[],final,step,req,loop,t,ret,by omega⟩

theorem SourceLoop.bind {x p pat stmt} (loop : SourceLoop s j d env
    (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt :: ss) tail) :
    ∃ t, expr s true d env false none e = some t ∧
      SourceLoop s j d ((x.text,t.ty)::env) ss tail := by
  obtain ⟨f,sizes,final,step,req,run,ret⟩ := loop
  simp only [List.forIn_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
  obtain ⟨_,first,rest⟩ := run
  obtain ⟨_,t,init,rfl⟩ := step _ _ _ _ _ _ _ _ first
  exact ⟨t,init,f,_,final,step,req,rest,ret⟩

theorem SourceLoop.check {stmt} (loop : SourceLoop s j d env (.require e stmt :: ss) tail) :
    SourceLoop s j d env ss tail := by
  obtain ⟨f,sizes,final,step,req,run,ret⟩ := loop
  simp only [List.forIn_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
  obtain ⟨_,first,rest⟩ := run
  obtain ⟨_,_,rfl⟩ := req _ _ _ _ _ first
  exact ⟨f,_,final,step,req,rest,ret⟩

theorem SourceLoop.finish (loop : SourceLoop s j d env [] tail) : InputIn s env j d tail := by
  obtain ⟨_,_,_,_,_,run,ret⟩ := loop
  cases run
  exact ret

/-- A later declaration of the returned name breaks the inference
back to this initializer. Guards do not change the environment. -/
inductive Unshadowed (z : String) : List SStmt → Prop where
  | nil : Unshadowed z []
  | check {e stmt ss} (rest : Unshadowed z ss) : Unshadowed z (.require e stmt :: ss)
  | bind {x p pat stmt e ss} (other : z ≠ x.text) (rest : Unshadowed z ss) :
      Unshadowed z (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt :: ss)

theorem SourceLoop.lookup {z pos} (loop : SourceLoop s j d env ss (readName z pos))
    (field : s.fields.lookup "n" = some .int) (depth : 2 ≤ d) (keep : Unshadowed z ss) :
    env.lookup z = some .int := by
  induction keep generalizing env with
  | nil =>
    obtain ⟨_,run,_⟩ := loop.finish
    exact LocalName.source_lookup field depth run
  | check _ ih => exact ih loop.check
  | bind other _ ih =>
    obtain ⟨_,_,rest⟩ := loop.bind
    simpa only [List.lookup_cons,beq_eq_false_iff_ne.mpr other,Bool.false_eq_true,↓reduceIte]
      using ih rest

theorem SourceLoop.returned_integer {x p pat stmt pos}
    (loop : SourceLoop s j d env (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt :: ss)
      (readName x.text pos))
    (field : s.fields.lookup "n" = some .int) (depth : 2 ≤ d) (keep : Unshadowed x.text ss) :
    ∃ t, expr s true d env false none e = some t ∧ t.ty = .int := by
  obtain ⟨t,init,rest⟩ := loop.bind
  exact ⟨t,init,by simpa [List.lookup_cons] using rest.lookup field depth keep⟩

theorem PrefixShape.returned {x p pat stmt pos u ns' v}
    (loop : SourceLoop s j d env (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt :: ss)
      (readName x.text pos))
    (field : s.fields.lookup "n" = some .int) (depth : 2 ≤ d) (keep : Unshadowed x.text ss)
    (cover : Covers ns env) (src : x.text ≠ "self") (tree : Operand e w flat n)
    (rest : PrefixShape u (x.text :: ns) ns' ss v) :
    PrefixShape u ns ns' (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt :: ss) (w.thenWrite v) := by
  obtain ⟨_,run,ty⟩ := loop.returned_integer field depth keep
  exact .bind x src tree (initializer_of_integer cover tree run ty) rest

end

/-- A source check at every binding occurrence, including declarations
that disappear from lookup later. The environment indices follow source
order. No lexical name list or final field expectation is required. -/
inductive IntegerPrefix (s : Schema) (d : Nat) :
    Env → Env → List SStmt → (Writes → Writes) → Prop where
  | finish {env} : IntegerPrefix s d env env [] id
  | check {env out stmt l r sp w n ss v} (tree : Test "x" (.mk (.binary .lt l r) sp) w n)
      (rest : IntegerPrefix s d env out ss v) :
      IntegerPrefix s d env out (.require (.mk (.binary .lt l r) sp) stmt :: ss) (fun u => w.thenWrite (v u))
  | bind {env out p pat stmt e w flat n ss v} (x : Ident) (src : x.text ≠ "self")
      (tree : Operand e w flat n)
      (integer : ∀ t, expr s true d env false none e = some t → t.ty = .int)
      (rest : IntegerPrefix s d ((x.text,.int)::env) out ss v) :
      IntegerPrefix s d env out
        (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt :: ss) (fun u => w.thenWrite (v u))

/-- The source lookup must precede the push even for x := x. -/
theorem IntegerPrefix.copy {s d env out ss f p pat stmt} (x : Ident) (src : x.text ≠ "self")
    (r : LocalRef) (hit : env.lookup r.use.text = some .int)
    (rest : IntegerPrefix s d ((x.text,.int)::env) out ss f) :
    IntegerPrefix s d env out (.let_ (.mk (.path ⟨[x],p⟩) pat) none r.name stmt :: ss)
      (fun u => (Writes.mk [(r.ref,.number)] r.names).thenWrite (f u)) := by
  refine .bind x src (.use r) ?_ rest
  intro t run
  cases d with
  | zero => contradiction
  | succ d =>
    unfold LocalRef.name at run
    rw [expr] at run
    simp only [resolveValue,hit,Option.bind_eq_bind,Option.bind_some,pure,Option.some.injEq] at run
    subst t
    rfl

/-- Compare the independent evidence with the initializer actually
visited by the block. Derive membership before extending the scope.
The resulting environment belongs to the tail, never to a sibling. -/
theorem IntegerPrefix.derive {s d env out ss f j tail ns} (pre : IntegerPrefix s d env out ss f)
    (loop : SourceLoop s j d env ss tail) (cover : Covers ns env) :
    ∃ ns', (∀ u, PrefixShape u ns ns' ss (f u)) ∧ Covers ns' out ∧ InputIn s out j d tail := by
  induction pre generalizing ns with
  | finish => exact ⟨_,fun _ => .finish,cover,loop.finish⟩
  | check tree _ ih =>
    obtain ⟨_,shape,last,ret⟩ := ih loop.check cover
    exact ⟨_,fun u => .check tree (shape u),last,ret⟩
  | bind x src tree integer _ ih =>
    obtain ⟨t,run,rest⟩ := loop.bind
    have integer := integer t run
    have bare := initializer_of_integer cover tree run integer
    rw [integer] at rest
    obtain ⟨_,shape,last,ret⟩ := ih rest (cover.push src)
    exact ⟨_,fun u => .bind x src tree bare (shape u),last,ret⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
