import Pipeline.Surface.Tr.Cx

/-! # Experimental F0019 / #249, ordered choice shapes -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.ChoiceShape

/-- A flat list threads a context from left to right. Each item contributes
one value to the result, including disabled or failing actions. -/
inductive Arms {C A B : Type} (item : C → SExpr → A → Prop)
    (next : C → SExpr → C) (zero : B) (push : A → B → B) :
    C → List SExpr → B → Prop where
  | nil (c) : Arms item next zero push c [] zero
  | cons {c e a es b} : item c e a → Arms item next zero push (next c e) es b →
      Arms item next zero push c (e :: es) (push a b)

/-- Regrouping can wrap only the target, leaving the source prefix intact. -/
inductive Frame where
  | choice (p : SSpan)
  | guard (test : SExpr) (requireSpan inner outer : SSpan)
  | group

def Frame.source (f : Frame) (cs : List SExpr) : List SExpr :=
  match f with
  | .choice p => [.mk (.any [] (.arms cs)) p]
  | .guard t r i j => [.mk (.block (.mk [.require t r] (.mk (.any [] (.arms cs)) i) j)) j]
  | .group => cs

/-- Siblings share the parent context. The node rule selects the permitted
frames and child context. The result can retain the exact sibling tree,
so no associativity law is imposed on join. -/
inductive Forest {C B : Type} (empty : C → B → Prop) (atom : C → SExpr → B → Prop)
    (node : C → Frame → List SExpr → C → B → B → Prop) (join : B → B → B) :
    C → List SExpr → B → Prop where
  | nil {c b} : empty c b → Forest empty atom node join c [] b
  | leaf {c e b} : atom c e b → Forest empty atom node join c [e] b
  | nest {c f cs k u b} : node c f cs k u b → Forest empty atom node join k cs u →
      Forest empty atom node join c (f.source cs) b
  | siblings {c xs ys u v} : Forest empty atom node join c xs u →
      Forest empty atom node join c ys v → Forest empty atom node join c (xs ++ ys) (join u v)

end Pipeline.Surface.Tr.Fragment.Preservation.ChoiceShape
