import Pipeline.Surface.Tr.Preservation.ActionExamples

/-! Experimental F0019 / #249. Replace the parameter return with a guarded
increment. Add a literal-argument method arm alongside the offset argument.
Both methods enter the same scope, so they share one body certificate. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Composition.Examples
open _root_.Surface TypedTLA MixedActuals ChoiceShape Cases.ChoiceList

def guardPrefix (enabled : Bool) : List SStmt :=
  [.require (.mk (.bool enabled) ⟨34,38⟩) ⟨28,39⟩]

def nextRecord :=
  Witness.ret 40 55 (.mk (.binary .add (Witness.ref "x" 47)
    (ChoiceBridge.lit 1 ⟨51,52⟩)) ⟨47,52⟩)

variable (enabled : Bool)

def increment : _root_.Surface.Block := .mk (guardPrefix enabled) nextRecord ⟨27,58⟩

theorem increment_body :
    let z := scope (increment enabled)
    (Builder.build 1 "n" z.callee z.env 16 15 (guardPrefix enabled) nextRecord).isSome = true := by
  apply Builder.complete
  refine .require _ (.flag _ enabled) (.ret _ _ rfl ?_
    (.op _ true (.read _ ?_ rfl rfl) (.lit 1 ?_) ?_ ?_))
  all_goals unfold scope; action_slot

theorem increment_leaf :
    Leaf schema (defs (increment enabled)) (context (increment enabled)) 20 call :=
  put (increment enabled) (ss := guardPrefix enabled) (e := nextRecord)
    (p := ⟨27,58⟩) rfl (increment_body enabled)

def fixed : MixedActuals.Arg := { offset with value := .literal 7 ⟨129,130⟩ }
def fixedCall := methodAt (Witness.ident "put" 116) ⟨111,115⟩ ⟨111,131⟩ [fixed]

theorem fixed_leaf :
    Leaf schema (defs (increment enabled)) (context (increment enabled)) 20 fixedCall := by
  have r := put_site (increment enabled)
  have site : Resolved (context (increment enabled)) 1 (defs (increment enabled))
      (Witness.ident "put" 116).span (helper (increment enabled)) [fixed] := by
    refine ⟨r.source,r.decl,r.found,r.ordinary,r.fresh,r.params,?_,?_⟩
    · intro a h
      obtain rfl := List.mem_singleton.mp h
      exact (show ChoiceBridge.AddSlots _ _ _ _ from r.slots offset (.head _)).rhs
    · intro a h
      obtain rfl := List.mem_singleton.mp h
      exact r.names offset (.head _)
  exact method (Witness.ident "put" 116) ⟨111,115⟩ ⟨111,131⟩ (k := 8)
    (param := ⟨.move,9,13⟩) (ss := guardPrefix enabled) (tail := nextRecord) (outer := ⟨27,58⟩)
    (layout (increment enabled)) rfl rfl site (by action_slot) rfl rfl (increment_body enabled)
    (by decide)

def extended := anyAt ⟨106,160⟩ [call,fixedCall,other]

theorem extended_choice :
    Agrees schema (defs (increment enabled)) (context (increment enabled)) 2 999 extended := by
  have shape : Forest (fun e => e = call ∨ e = fixedCall ∨ e = other) anyAt [call,fixedCall,other] :=
    .cons (.inl rfl) (.cons (.inr (.inl rfl)) (.cons (.inr (.inr rfl)) .nil))
  apply forest (b := 20) _ shape
  · rintro _ (rfl | rfl | rfl)
    · exact increment_leaf enabled
    · exact fixed_leaf enabled
    · exact reset_leaf _
  · simp [Fits,call,fixedCall,methodAt,other,freeAt,anyAt]
  · decide

def extendedStep : SFn := { step true with body := .mk [] extended ⟨92,161⟩ }

/-- At max-1 the argument fits but the helper's addition fails. A disabled
body skips that addition. At max, binding fails before the disabled body. -/
theorem boundaries :
    ∃ t, stepActOf (table (increment enabled)) .int (extendedStep,0,"S::step") Γ true = .ok t ∧
      evalActionM elabCfg (targetEnv 1) t.a =
        (if enabled then ([.int 3,.int 8,.int 7],false) else ([.int 7],false)) ∧
      evalActionM elabCfg (targetEnv 9223372036854775806) t.a =
        (if enabled then ([.int 8,.int 7],true) else ([.int 7],false)) ∧
      evalActionM elabCfg (targetEnv 9223372036854775807) t.a =
        (if enabled then ([.int 8,.int 7],true) else ([.int 7],true)) := by
  obtain ⟨t,hit,same⟩ := selected (f := extendedStep)
    (st := table (increment enabled)) (key := "S::step") (u := 0) (p := ⟨175,179⟩)
    (outer := ⟨92,161⟩) rfl rfl rfl rfl (bare (extended_choice enabled))
  refine ⟨t,hit,?_⟩
  cases enabled
  · exact ⟨observed (ns := [7]) (same 1) rfl,
      observed (ns := [7]) (same 9223372036854775806) rfl,
      observed (ns := [7]) (same 9223372036854775807) rfl⟩
  · exact ⟨observed (ns := [3,8,7]) (same 1) rfl,
      observed (ns := [8,7]) (same 9223372036854775806) rfl,
      observed (ns := [8,7]) (same 9223372036854775807) rfl⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Composition.Examples
