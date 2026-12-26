module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# A torsion-free finite-index subgroup of `SL₃(ℤ)` without unique products

The headline theorem `SL3UP.Proved.exists_torsionFree_finiteIndex_not_uniqueProds` states that
some torsion-free subgroup of finite index in `SL₃(ℤ)` fails Mathlib's `UniqueProds`. The subgroup
is the preimage `H₀` of a Klein four-group in `Γ(2)/Γ(4)`. This file fixes the ambient group.
-/

@[expose] public section

namespace SL3UP

/-- `SL₃(ℤ)`. -/
abbrev SL3Z : Type := Matrix.SpecialLinearGroup (Fin 3) ℤ

end SL3UP
