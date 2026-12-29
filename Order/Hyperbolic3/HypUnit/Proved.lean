/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.HypUnit.Statement
public import Order.Hyperbolic3.HypUnit.Obstructions
public import Order.Hyperbolic3.HypUnit.DoubleFibre
public import Order.Hyperbolic3.HypUnit.PrimeCover
public import Order.Hyperbolic3.HypUnit.Higman
public import Order.Hyperbolic3.HypUnit.WitnessM159
public import Order.Hyperbolic3.HypUnit.WitnessM46
public import Order.Hyperbolic3.HypUnit.WitnessM22

/-!
# Characteristic-Zero Unit Obstructions on Hyperbolic 3-Manifold Groups

This module collects the fifteen theorems in `namespace HypUnit.Proved`:

* `directlyFinite_of_trivialIdempotents` (classical: Kaplansky 1969, Lam),
* `unipotent_unit_trivial_of_isReduced` (folklore: Passman 1977),
* `positiveWeight_selfPaired_rootException_rigidity`,
* `bilinear_selfPaired_signedHandshake_identity`,
* `doubleFibre_divisible_oddCycle_forces_root_neg_one`,
* `doubleFibre_oddCycle_no_unit_charNeTwo`,
* `doubleFibre_leftOnly_forces_root_neg_one`,
* `primeCover_unitSupport_cauchyDavenport`,
* `higman_zmod4_hasTrivialUnits` (classical: Higman 1940),
* `integral_unit_higman_coset_balance` (folklore: Higman 1940),
* `no_twoSided_unit_translate_of_hom_rightLeft_unique` (folklore: Passman 1977),
* `m159_and_m46_witness_no_exact_twoSided_unit_all_translates`,
* `m46_witness_no_onesided_unit_or_zd_over_real_fields`,
* `m22_witness_no_exact_zd_charNeTwo`,
* `s297_integral_unit_coset_balance`.
-/

@[expose] public section

namespace HypUnit.Proved

open HypUnit

/-- Over any nontrivial semiring `R` without zero divisors, no translate `(g₀⁻¹ • A, B)` of
`(m159WitnessA, m159WitnessB)` in `M159Pres` or `(m46WitnessA, m46WitnessB)` in `M46Pres` is the
exact support pair `(supp u, supp u⁻¹)` of a unit `u : (MonoidAlgebra R G)ˣ`. -/
theorem m159_and_m46_witness_no_exact_twoSided_unit_all_translates
    {R : Type*} [Semiring R] [Nontrivial R] [NoZeroDivisors R] :
    (∀ (g₀ : M159Pres) (u : (MonoidAlgebra R M159Pres)ˣ),
      (u : MonoidAlgebra R M159Pres).coeff.support =
        m159WitnessA.map ⟨(g₀⁻¹ * ·), mul_right_injective g₀⁻¹⟩ →
      ((u⁻¹ : (MonoidAlgebra R M159Pres)ˣ) : MonoidAlgebra R M159Pres).coeff.support =
        m159WitnessB → False) ∧
    (∀ (g₀ : M46Pres) (u : (MonoidAlgebra R M46Pres)ˣ),
      (u : MonoidAlgebra R M46Pres).coeff.support =
        m46WitnessA.map ⟨(g₀⁻¹ * ·), mul_right_injective g₀⁻¹⟩ →
      ((u⁻¹ : (MonoidAlgebra R M46Pres)ˣ) : MonoidAlgebra R M46Pres).coeff.support =
        m46WitnessB → False) :=
  ⟨WitnessM159.m159_witness_no_exact_twoSided_unit_all_translates,
   WitnessM46.m46_witness_no_exact_twoSided_unit_all_translates⟩

/-- On `(m46WitnessA, m46WitnessB)` in `M46Pres`: if `-1` is not a square in a field `K`, no pair
`u, v : MonoidAlgebra K M46Pres` with exact supports `(m46WitnessA, m46WitnessB)` satisfies
`u * v = 0` or `∃ g₀, u * v = single g₀ 1`; over any field `K`, `u * v = 0` on those exact supports
forces `∃ ζ : K, ζ ^ 8 = -1`. -/
theorem m46_witness_no_onesided_unit_or_zd_over_real_fields
    {K : Type*} [Field K] :
    ((¬ IsSquare (-1 : K)) →
      ∀ u v : MonoidAlgebra K M46Pres,
        u.coeff.support = m46WitnessA → v.coeff.support = m46WitnessB →
        (u * v = 0 ∨ ∃ g₀ : M46Pres, u * v = MonoidAlgebra.single g₀ 1) → False) ∧
    (∀ u v : MonoidAlgebra K M46Pres,
      u.coeff.support = m46WitnessA → v.coeff.support = m46WitnessB →
      u * v = 0 → ∃ ζ : K, ζ ^ 8 = -1) :=
  WitnessM46.m46_witness_no_onesided_unit_or_zd_over_real_fields

/-- Over any field `K` with `(2 : K) ≠ 0`, no pair `u, v : MonoidAlgebra K M22Pres` with exact
supports `(m22WitnessA, m22WitnessB)` satisfies `u * v = 0`. -/
theorem m22_witness_no_exact_zd_charNeTwo
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (u v : MonoidAlgebra K M22Pres)
    (hA : u.coeff.support = m22WitnessA) (hB : v.coeff.support = m22WitnessB)
    (huv : u * v = 0) : False :=
  WitnessM22.m22_witness_no_exact_zd_charNeTwo h2 u v hA hB huv

end HypUnit.Proved
