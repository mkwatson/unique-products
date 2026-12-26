module

public import Order.TwoSided.Statement
public import Order.TwoSided.Barrier
public import Order.TwoSided.DirectFinite
public import Order.TwoSided.SL2C
public import Order.TwoSided.TwistedUnitary

/-!
# Two-sided unit supports, collapse barrier, and `SL₂(ℂ)` extremal theorems

Barrel module re-exporting all 17 headline theorems in `namespace TwoSided.Proved`, stated on the
definitions of `Order.TwoSided.Statement` and `Collision`:

* Strojnowski collapse barrier and torsion-free lower bound (`Order.TwoSided.Barrier`):
  `hasTrivialUnits_of_hasTwoSidedUP`, `mUnit_le_mUnit2`, `mUnit2_le_unitSupport`,
  `isTwoSidedUnitSupport_equalFactor`, `isTwoSidedUnitSupport_diffSet`,
  `hasTwoSidedUP_iff_uniqueProds`, `mUnit2_eq_top_iff_uniqueProds`,
  `two_mul_mUnit2_le_m2_two_sq`, `six_le_mUnit_of_torsionFree`.
* Direct finiteness of residually finite group rings (`Order.TwoSided.DirectFinite`):
  `isDirectlyFinite_monoidAlgebra_of_residuallyFinite`,
  `trivial_right_inverse_of_residuallyFinite_of_hasTwoSidedUP`.
* Generalized complex-linear and simultaneous two-sided trace extremal theory in `SL₂(ℂ)`
  (`Order.TwoSided.SL2C`): `sl2C_linear_extremal_trace`,
  `sl2C_shifted_frobenius_extremal_trace`, `sl2C_twoSided_trace_extremal`.
* Involutive coset-parity obstruction in `𝔽₂[G]` and Cartan-involution triviality in `SL₂(ℂ)`
  (`Order.TwoSided.TwistedUnitary`): `twistedUnitary_coset_parity`,
  `twistedUnitary_trivial_of_fix_disjoint`, `sl2C_cartan_twistedUnitary_eq_one`.
-/
