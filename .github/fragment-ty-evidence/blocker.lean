import Pipeline.Surface.Tr.FragmentBodies
open Surface.Check
#print instBEqTy
#print instBEqTy.beq
#print axioms instBEqTy.beq
#eval (Ty.bool == Ty.bool, Ty.def_ 1 == Ty.def_ 1)
#eval (compatible .bool .bool, compatible (.def_ 1) (.def_ 1))
example : (Ty.bool == Ty.bool) = true := by decide +kernel
example : (Ty.def_ 1 == Ty.def_ 1) = true := by decide +kernel
example : compatible .bool .bool = true := by decide +kernel
example : compatible (.def_ 1) (.def_ 1) = true := by decide +kernel
