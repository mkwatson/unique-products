module

public import Order.HigherRank.Criterion

/-!
# The principal congruence subgroup `Γ(3) ≤ SL₃(ℤ)`

Defines the level-3 principal congruence subgroup

`Gamma3 = ker (SL₃(ℤ) → SL₃(ℤ/3ℤ))`

directly from Mathlib's `Matrix.SpecialLinearGroup` and `ZMod 3`. It is the case `n = N = 3` of
`HigherRank.Gamma` (`gamma3_eq_gamma`). By Minkowski's theorem (1887) it is a torsion-free
subgroup of finite index in `SL₃(ℤ)`; see `Order.HigherRank.Gamma3Props`. An explicit ravel in it
is checked in `Order.HigherRank.NotDiffuse`.
-/

@[expose] public section
namespace HigherRank

/-- The integer special linear group `SL₃(ℤ)`. -/
abbrev SL3Z : Type := Matrix.SpecialLinearGroup (Fin 3) ℤ

/-- Reduction modulo `3` from `SL₃(ℤ)` to `SL₃(ℤ/3ℤ)`. -/
def mod3Hom : SL3Z →* Matrix.SpecialLinearGroup (Fin 3) (ZMod 3) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3))

/-- The principal congruence subgroup `Γ(3) = ker(SL₃(ℤ) → SL₃(ℤ/3ℤ))`. -/
def Gamma3 : Subgroup SL3Z :=
  mod3Hom.ker

/-- `Gamma3` is the principal congruence subgroup `Gamma 3 3`. -/
theorem gamma3_eq_gamma : Gamma3 = Gamma 3 3 :=
  rfl

end HigherRank
end
