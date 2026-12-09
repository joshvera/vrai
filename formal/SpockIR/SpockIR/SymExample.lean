import SpockIR.Group

/-!
# A model with a symmetry, through the evaluator under a symmetry

A check that the theorems of `SpockIR.Equivariant` are not vacuous: on a model of three
interchangeable processes the evaluator under a symmetry answers (`ex_succ`, by kernel
evaluation), the renaming that exchanges two processes satisfies `Renaming.Ok` (`ex_ok`), and
so the plain evaluator's successors of the renamed state are the renamed successors
(`ex_renamed`). With a constant that holds permuted atoms, the quorums of two processes,
`Renaming.Ok` is a check on the renaming's table (`exQ_ok`), for the generators of the group
and so for their compositions (`exQ_ok_comp`).
-/

namespace SpockIR

open Val

def exE (k : ExprKind) : Expr := .mk k 0

/-- A model with three interchangeable processes: the state is the set of those that joined. -/
def exProg : Program where
  tys := #[.bool, .defn 0, .set 1]
  types := #[⟨"Proc", .atoms ["a", "b", "c"]⟩]
  consts := #[]
  fns := #[⟨"small", 1, [⟨"self", 2⟩, ⟨"x", 1⟩], 0,
    exE (.quant false [(1, .type 1)] (exE (.binary .or (exE (.binary .mem (exE (.local_ 1)) (exE (.local_ 0))))
      (exE (.unary .not (exE (.binary .mem (exE (.local_ 1)) (exE (.local_ 0))))))))), false⟩]
  actions := #[⟨"init", 0, [], .yield (exE (.set []))⟩,
    ⟨"next", 1, [⟨"self", 2⟩, ⟨"x", 1⟩],
      .oneOf 1 (.type 1) (.yield (exE (.binary .union (exE (.local_ 0)) (exE (.set [exE (.local_ 1)])))))⟩]
  state := 0
  model := Model.mk "join" 0 1 [] none [] [0] [] [] [] [] .null .null [0] none false none [] []

def exCtx : Ctx := ⟨exProg, #[]⟩

/-- The lists are the same, by spock's order. -/
def sameStates : M (List Val) → List Val → Bool
  | .ok l, l' => l == l'
  | .error _, _ => false

theorem ex_succ : sameStates (exCtx.successorsS (.set [.atom 0 1]))
    [.set [.atom 0 0, .atom 0 1], .set [.atom 0 1], .set [.atom 0 1, .atom 0 2]] = true := by
  decide +kernel

theorem ex_ok : swapType0.Ok exCtx := by
  refine Renaming.Ok.of_check (fun t ht i => ?_) (by simp [Ctx.constsOk, exCtx]) fun d nm names h i => ?_
  · have : t ≠ 0 := fun e => by subst e; cases ht
    simp [swapType0, this]
  · cases d with
    | succ d => simp [exCtx, exProg] at h
    | zero =>
      simp [exCtx, exProg] at h
      obtain ⟨-, rfl⟩ := h
      show swap01 i < 3 ↔ i < 3
      unfold swap01
      split
      · omega
      · split <;> omega

theorem ex_wf : WF (.set [.atom 0 1]) := ⟨rfl, rfl⟩

/-- The plain evaluator's successors of the state with `a` and `b` exchanged are the renamed
successors of the state. -/
theorem ex_renamed : ∃ l l', exCtx.successorsS (.set [.atom 0 1]) = .ok l ∧
    exCtx.successors ((Val.set [.atom 0 1]).rename swapType0) = .ok l' ∧
    ∀ t, t ∈ l' ↔ ∃ x ∈ l, t = x.rename swapType0 := by
  cases h : exCtx.successorsS (.set [.atom 0 1]) with
  | error e => have := ex_succ; rw [h] at this; cases this
  | ok l =>
    obtain ⟨l', h1, h2⟩ := successors_rename_mem ex_ok ex_wf h
    exact ⟨l, l', rfl, h1, h2⟩

/-- The model with a constant that holds permuted atoms: the quorums, every two processes. -/
def exCtxQ : Ctx := ⟨exProg, #[.set [.set [.atom 0 0, .atom 0 1], .set [.atom 0 0, .atom 0 2],
  .set [.atom 0 1, .atom 0 2]]]⟩

/-- The constants do not pass `Ctx.constsOk`, which refuses permuted atoms in them. -/
example : exCtxQ.constsOk = false := by decide +kernel

/-- The transposition and the rotation of the three processes: generators of the group. -/
def exSwap : List (TypeId × List Nat) := [(0, [1, 0, 2])]
def exRot : List (TypeId × List Nat) := [(0, [1, 2, 0])]

theorem exQ_ok : (Renaming.ofTable exSwap).Ok exCtxQ ∧ (Renaming.ofTable exRot).Ok exCtxQ :=
  ⟨.of_table (by decide), .of_table (by decide)⟩

theorem exQ_ok_comp : ((Renaming.ofTable exSwap).comp (Renaming.ofTable exRot).inv).Ok exCtxQ :=
  exQ_ok.1.comp exQ_ok.2.inv

/-- A table that is not a symmetry of the constants is refused: here another type's. -/
example : exCtxQ.renamingOk [(1, [1, 0])] = false := by decide

end SpockIR
