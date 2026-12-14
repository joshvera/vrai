import Pipeline.Surface.Tr.FragmentAnnotatedLine

/-! # Experimental F0019 / #248, nested annotated integer and Boolean blocks -/

namespace Pipeline.Surface.Tr.Fragment.Annotated
open _root_.Surface _root_.Surface.Check Mixed LocalTail Sequential
open Series (Info)
open DualTail (Kind Context push empty)
open Sorted (bindings bindingTail guardInfo)

variable {ρ : Context} {k : Kind} {ss : List SStmt} {e : SExpr} {a : Info}

def enclose (k : Kind) (sp : Span) (a : Info) : Info :=
  ⟨a.marks.mark sp (match k with | .flag => .flag | .num => .number),⟨[],[]⟩,a.height+1⟩

/-- Equality may call the inner checker at the sibling expectation. -/
theorem Chain.flagBlock {p s h stmt ss sp body} (line : Chain .flag ρ (stmt :: ss) e a)
    (loc : Syntax.Located p (.mk (.block (.mk (stmt :: ss) e body)) sp)) :
    BoolTail.ByLookup.DirectIf PlainScope s (CompareGuards.view h) (Fusion.access h ρ) (.mk (.block (.mk (stmt :: ss) e body)) sp)
      (a.marks.mark sp .flag) (a.height+1) := by
  intro st id fuel want slots plain room ctx
  obtain ⟨_,_,_,_,inside⟩ := loc.suffix
  obtain ⟨j,rfl⟩ : ∃ j, fuel = j+4 := ⟨fuel-4,by omega⟩
  obtain ⟨here,fresh⟩ := slots.mark
  obtain ⟨_,visited⟩ := line.visit inside (sc := []) fresh.2 plain fresh.1 (d := j) (by omega) ctx
  apply fresh_bool_step here (by simp [Expr.k]) ctx
  rw [exprBodyAt] <;> try solve | rcases ctx with rfl | rfl <;> simp
  simp only [Expr.k]
  exact Nested.pop visited

/-- A contextual right operand uses the inner entry after the left
operand writes. Both entries pop to the same incoming lexical scopes. -/
theorem Chain.numBlock {p s h b sp body} (ok : Chain .num ρ (b :: ss) e a)
    (loc : Syntax.Located p (.mk (.block (.mk (b :: ss) e body)) sp)) :
    Wrapped.RunIf PlainScope (Fusion.access h ρ) s (CompareGuards.view h)
      (.mk (.block (.mk (b :: ss) e body)) sp) (a.marks.mark sp .number) (a.height+1) := by
  intro st id fuel want slots plain room ctx
  obtain ⟨_,_,_,_,inside⟩ := loc.suffix
  obtain ⟨j,rfl⟩ : ∃ j, fuel = j+4 := ⟨fuel-4,by omega⟩
  obtain ⟨here,fresh⟩ := slots.mark
  obtain ⟨_,visited⟩ := ok.visit inside (sc := []) fresh.2 plain fresh.1 (d := j) (by omega) ctx
  exact ⟨none,none,(Nested.block_runs (b := body) here ctx visited).1⟩

/-- A nonempty block pops its lexical scope and clears literal flags.
The root type is recorded after all the inner writes. -/
theorem Chain.block {b body sp} (ok : Chain k ρ (b :: ss) e a) :
    ScopedValue k ρ (.mk (.block (.mk (b :: ss) e body)) sp) (enclose k sp a) where
  size := by
    intro s m depth env want t run
    obtain ⟨_,_,_,scan,_,size⟩ := Nested.inner_input_at run
    have bound := ok.size scan
    simp [enclose,size] at bound ⊢
    omega
  range := by
    intro p loc
    obtain ⟨_,_,sub,lt,inside⟩ := loc.suffix
    have fit := ok.range inside
    exact ⟨Mixed.enclose fit.1 sub (.inr lt),(widen fit sub).2⟩
  run := by
    intro p s h st id fuel want loc plain slots room ctx
    cases k with
    | flag => exact ⟨none,none,(ok.flagBlock loc slots plain room ctx).1⟩
    | num =>
      obtain ⟨_,_,run,_⟩ := ok.numBlock loc slots plain room ctx
      exact ⟨_,_,run⟩
  translate := by
    intro s h id Γ cx outer env scope unit plain scalar loc safe seen fuel room
    obtain ⟨_,_,sub,_,inside⟩ := loc.suffix
    simp only [enclose] at room
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    obtain ⟨x,visited⟩ := ok.translate env scope unit plain scalar (loc.span.trans sub)
      inside safe seen.tail j (by omega)
    refine ⟨x,?_⟩
    rw [tr,plain.want]
    exact visited

abbrev Picker := Context → SExpr → Option (Kind × Info)

def Sound (pick : Picker) := ∀ {ρ e k a}, pick ρ e = some (k,a) → ScopedValue k ρ e a

/-- A single sort-returning walk handles both result sorts. Depth is
unchanged across siblings, including dependent and shadowing bindings. -/
def scan (pick : Picker) (ρ : Context) : List SStmt → SExpr → Option (Kind × Info)
  | [], e => pick ρ e
  | b :: ss, e =>
    match b with
    | .let_ (.mk (.path ⟨[x],_⟩) _) ann v _ => do
      let (j,u) ← pick ρ v
      if agrees j ann then
        let (k,w) ← scan pick (push ρ x.text j) ss e
        return (k,Series.cons u w)
      else none
    | _ => none

theorem scan_sound {pick} (sound : Sound pick) (run : scan pick ρ ss e = some (k,a)) :
    Chain k ρ ss e a := by
  induction ss generalizing ρ a with
  | nil => exact .done (sound run)
  | cons b ss ih =>
    simp only [scan] at run
    split at run <;> try contradiction
    rename_i x path pat ann value span
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure] at run
    obtain ⟨⟨j,u⟩,l,r⟩ := run
    split at r <;> try contradiction
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at r
    obtain ⟨⟨_,_⟩,next,eq⟩ := r
    cases eq
    exact .step ⟨x,path,pat,value,span⟩ (by assumption) (sound l) (ih next)

/-- Keep the previous scalar parsers at each leaf. Only an otherwise
unrecognized nonempty block consumes another nesting level. -/
def leafPick : Picker := fun ρ e =>
  match bindings.pick (bindings.number 16) ρ e with
  | some pair => some pair
  | none => (bindingTail ρ e).map (Prod.mk .flag)

def nestedPick : Nat → Picker
  | 0 => leafPick
  | n+1 => fun ρ e =>
    match leafPick ρ e with
    | some pair => some pair
    | none =>
      match e with
      | .mk (.block (.mk (b :: ss) t _)) sp => do
        let (k,a) ← scan (nestedPick n) ρ (b :: ss) t
        return (k,enclose k sp a)
      | _ => none

variable (s : Schema) (h : Header)
include s h

theorem leaf_sound : Sound leafPick := by
  intro ρ e k a ok
  unfold leafPick at ok
  split at ok
  · cases ok
    exact .ofValue (bindings.sound (fun hit =>
      (Sorted.Initializers.number_sound (d := 16) (I := bindings) (s := s) (h := h) (by decide) hit).direct)
      (by assumption))
  · obtain ⟨_,hit,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    exact .ofValue (Sorted.bindingTail_sound hit)

theorem nested_sound (n : Nat) : Sound (nestedPick n) := by
  induction n with
  | zero => exact leaf_sound s h
  | succ n ih =>
    intro ρ e k a ok
    simp only [nestedPick] at ok
    split at ok
    · cases ok
      exact leaf_sound s h (by assumption)
    · split at ok <;> try contradiction
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
      obtain ⟨⟨_,_⟩,run,eq⟩ := ok
      cases eq
      exact (scan_sound ih run).block

end Pipeline.Surface.Tr.Fragment.Annotated
