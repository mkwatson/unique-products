module

public import Order.HigherRank.SL3UP.WitnessData

/-!
# Some torsion-free finite-index subgroup of `SL₃(ℤ)` fails unique products

The subgroup `H₀ ≤ SL₃(ℤ)` contains the principal congruence subgroup `Γ(4)`, so it has finite
index; it is torsion-free by a mod-`2` idempotence argument; and a 12-element subset `A ⊆ H₀` has
no uniquely represented product in `A * A`.
-/

@[expose] public section

namespace SL3UP.Proved

/-- Some torsion-free subgroup of finite index in `SL₃(ℤ)` fails the unique product property. -/
theorem exists_torsionFree_finiteIndex_not_uniqueProds :
    ∃ H : Subgroup SL3UP.SL3Z, H.FiniteIndex ∧ IsMulTorsionFree H ∧ ¬ UniqueProds H :=
  ⟨SL3UP.H0, SL3UP.h0_finiteIndex, SL3UP.h0_torsionFree, SL3UP.h0_not_uniqueProds⟩

end SL3UP.Proved
