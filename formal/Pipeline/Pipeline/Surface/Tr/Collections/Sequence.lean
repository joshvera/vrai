import Pipeline.Surface.Tr.Collections.Index

/-! Experimental F0019 / #249. A sequence literal preserves order and
multiplicity. All elements must evaluate, even for a query of the first one.
Indices start at zero. Negative indices must fail before conversion to Nat. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Collections
open _root_.Surface TypedTLA Pipeline.SymEval Std.Do Domains
variable {s : Schema} {id d k : Nat} {cx : Cx} {key : String} {Δ : TyEnv}
  {e q : SExpr} {u : Tm .empty Δ .int}
  {es : List SExpr} {ts : List (Tm .empty Δ .int)}

inductive Items (id : Nat) (cx : Cx) (key : String) (Δ : TyEnv) (d : Nat) :
    Nat → List SExpr → List (Tm .empty Δ .int) → Prop where
  | nil {n : Nat} : Items id cx key Δ d (n+1) [] []
  | cons {e : SExpr} {t : Tm .empty Δ .int} {k : Nat} {es : List SExpr}
      {ts : List (Tm .empty Δ .int)} (head : Number id cx key Δ d k e t)
      (tail : Items id cx key Δ d (k+1) es ts) :
      Items id cx key Δ d (k+2) (e :: es) (t :: ts)

def elements (s : Schema) (d : Nat) (ρ : Locals) : List SExpr → Option (List Int)
  | [] => some []
  | a :: rest => do return (← number s d a ρ) :: (← elements s d ρ rest)

def asSeq (ns : List Int) := Val.seq (ns.map Val.int)

private theorem itemsWP (layout : Layout s id cx key) (h : Items id cx key Δ d k es ts)
    (Q : PostCond (List (Tm .empty Δ .int)) (.except String .pure)) :
    Triple (trListAt k .empty Δ cx .int es) (Q.1 ts) Q := by
  induction h generalizing Q with
  | nil => rw [trListAt]; exact fun hp => hp
  | cons head _ ih =>
    have arg := numberWP head layout
    rw [trListAt.eq_def]
    mvcgen [arg,ih] <;> exact fun hp => hp

theorem sequence (layout : Layout s id cx key) (h : Items id cx key Δ d k es ts)
    {sp : Span} (site : cx.tyAt sp = .ok (.seq .int)) :
    Built key cx Δ (k+1) (.mk (.seq es) sp) (seqLit .int ts)
      (fun ρ => elements s d ρ es) asSeq where
  translate Q := by
    have spec := itemsWP layout h
    rw [tr, layout.target.plain.want]
    simp only [site]
    change Triple (do
      let vs ← trListAt k .empty Δ cx .int es
      pure (⟨.seq .int, seqLit .int vs⟩ : STm .empty Δ)) _ _
    mvcgen [spec] <;> exact fun hp => hp
  evaluate := by
    intro ρ η env
    induction h with
    | nil => rfl
    | @cons a t k rest ts head tail ih =>
      rw [seqLit, Tm.seqAppend, Tm.seqSingle, evalM, evalM, ih, readNumber (s := s) head env,
        elements]
      cases number s d a ρ <;> cases elements s d ρ rest <;> rfl

def position (xs : Option (List Int)) (q : Option Int) : Option Int := do
  let ns ← xs
  let i ← q
  if i < 0 then none else ns[i.toNat]?

theorem sequenceIndex (layout : Layout s id cx key) (h : Items id cx key Δ d k es ts)
    {sp : Span} (site : cx.tyAt sp = .ok (.seq .int)) (outer : Span)
    (query : Number id cx key Δ d k q u) :
    ∃ v : Tm .empty Δ .int,
      trAt (k+3) .empty Δ cx .int (.mk (.index (.mk (.seq es) sp) q) outer) = .ok v ∧
      ∀ {ρ η}, RelatedEnv key cx ρ η → evalM elabCfg .empty η v.e =
        result Val.int (position (elements s d ρ es) (number s d q ρ)) := by
  have a := sequence layout h site
  refine ⟨_, a.index .positional layout query outer, ?_⟩
  intro ρ η env
  rw [Tm.seqIdx, evalM, a.evaluate env, readNumber (s := s) query env]
  cases elements s d ρ es <;> cases number s d q ρ <;> try rfl
  rename_i ns i
  by_cases neg : i < 0
  · simp [result, asSeq, position, neg, Int.not_le.mpr neg]
  have pos : 0 ≤ i := by omega
  by_cases bound : i.toNat < ns.length <;> simp [result, asSeq, position, neg, pos, bound]

end Pipeline.Surface.Tr.Fragment.Preservation.Collections
