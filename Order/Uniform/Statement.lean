module

public import Collision
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Definitions: Principal congruence subgroups of `SL_n(ℤ_p)` and `p`-adic quaternion orders

Defines the principal congruence subgroups `SLnPadicGammaK`, the `p`-adic quaternion orders
`QuatOrderPadic`, and the norm-one congruence subgroups `SL1QuatPadicGammaK` in
`namespace Collision.Uniform`, built on top of `Collision` and Mathlib:

* `SLnPadicGammaK n p k`: `ker(SL_n(ℤ_p) → SL_n(ℤ / p^k ℤ))`. For `p` odd with `k ≥ 1` and for
  `p = 2` with `k ≥ 2`, this is a uniform pro-`p` group (paper fact: Dixon, du Sautoy, Mann, and
  Segal, *Analytic Pro-p Groups*, Theorem 5.2 together with Proposition 4.31(ii) via the
  determinant).
* `QuatOrderPadic p a c`: the `ℤ_p`-quaternion order `QuaternionAlgebra ℤ_[p] a 0 c`. For odd `p`,
  `a` a non-square modulo `p`, and `c = p`, this is the maximal order of the `p`-adic quaternion
  division algebra `D_p`; for `p = 2` and `a = c = -1`, this is the Lipschitz order inside the
  `2`-adic Hamilton quaternion division algebra `D₂`.
* `SL1QuatPadicGammaK p k a c`: the congruence subgroup of norm-one elements congruent to `1`
  modulo `p^k` in `QuatOrderPadic p a c`.

All 13 headline theorems on these definitions are proved in the sibling modules under
`Order.Uniform.*` and re-exported in `Order.Uniform.Proved` (`namespace Collision.Uniform.Proved`).
-/

@[expose] public section

namespace Collision.Uniform

/-! ### Part 1: Principal congruence subgroups of `SL_n(ℤ_p)` -/

/-- The `k`-th principal congruence subgroup
`SL_n^k(ℤ_p) = ker(SL_n(ℤ_p) → SL_n(ℤ / p^k ℤ))`.
For `p` odd with `k ≥ 1` and for `p = 2` with `k ≥ 2`, this is an `(n² - 1)`-dimensional uniform
pro-`p` group (paper fact: Dixon, du Sautoy, Mann, and Segal, *Analytic Pro-p Groups*, Theorem 5.2
with Proposition 4.31(ii) via the determinant). -/
noncomputable def SLnPadicGammaK (n p k : ℕ) [Fact p.Prime] :
    Subgroup (Matrix.SpecialLinearGroup (Fin n) ℤ_[p]) :=
  (Matrix.SpecialLinearGroup.map (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k))).ker

/-! ### Part 2: Principal congruence subgroups of `p`-adic quaternion orders -/

/-- The `ℤ_p`-quaternion order `ℤ_p + ℤ_p i + ℤ_p j + ℤ_p k` with `i² = a`, `j² = c`, and
`ij = -ji = k`. For odd `p`, `a ∈ ℤ_p` a non-square modulo `p`, and `c = p`, this is the maximal
order `𝒪_{D_p}` of the `p`-adic quaternion division algebra `D_p = (a, p / ℚ_p)`. For `p = 2` and
`a = c = -1`, this is the Lipschitz order inside the `2`-adic Hamilton quaternion division algebra
`D₂ = (-1, -1 / ℚ₂)`. -/
abbrev QuatOrderPadic (p : ℕ) [Fact p.Prime] (a c : ℤ_[p]) : Type :=
  QuaternionAlgebra ℤ_[p] a 0 c

/-- The `k`-th principal congruence subgroup
`{ q ∈ 𝒪ˣ | q * star q = 1, q ≡ 1 (mod p^k) }` of the norm-one group of `QuatOrderPadic p a c`.
For odd `p` with non-square `a mod p` and `c = p`, these are congruence subgroups of the norm-one
group of the `p`-adic quaternion division algebra `D_p`; for `p = 2` and `a = c = -1`, these are
congruence subgroups of the norm-one group of the Lipschitz order in the `2`-adic quaternion
division algebra `D₂`. -/
noncomputable def SL1QuatPadicGammaK (p k : ℕ) [Fact p.Prime] (a c : ℤ_[p]) :
    Subgroup (QuatOrderPadic p a c)ˣ where
  carrier := { q |
    q.val * star q.val = 1 ∧
    PadicInt.toZModPow k q.val.re = 1 ∧
    PadicInt.toZModPow k q.val.imI = 0 ∧
    PadicInt.toZModPow k q.val.imJ = 0 ∧
    PadicInt.toZModPow k q.val.imK = 0 }
  one_mem' := by
    simp
  mul_mem' := by
    intro x y hx hy
    rcases hx with ⟨hxN, hxre, hxI, hxJ, hxK⟩
    rcases hy with ⟨hyN, hyre, hyI, hyJ, hyK⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Units.val_mul, star_mul, mul_assoc, ← mul_assoc y.val, hyN, one_mul, hxN]
    · simp [Units.val_mul, hxre, hyre, hxI, hyI, hxJ, hyJ, hxK, hyK]
    · simp [Units.val_mul, hxre, hyre, hxI, hyI, hxJ, hyJ, hxK, hyK]
    · simp [Units.val_mul, hxre, hyre, hxI, hyI, hxJ, hyJ, hxK, hyK]
    · simp [Units.val_mul, hxre, hyre, hxI, hyI, hxJ, hyJ, hxK, hyK]
  inv_mem' := by
    intro q hq
    rcases hq with ⟨hqN, hqre, hqI, hqJ, hqK⟩
    have hstar : (q⁻¹ : (QuatOrderPadic p a c)ˣ).val = star q.val := by
      have hinv : (q⁻¹ : (QuatOrderPadic p a c)ˣ).val * q.val = 1 :=
        congrArg Units.val (inv_mul_cancel q)
      calc
        (q⁻¹ : (QuatOrderPadic p a c)ˣ).val = (q⁻¹ : (QuatOrderPadic p a c)ˣ).val * 1 :=
          (mul_one _).symm
        _ = (q⁻¹ : (QuatOrderPadic p a c)ˣ).val * (q.val * star q.val) := by rw [hqN]
        _ = ((q⁻¹ : (QuatOrderPadic p a c)ˣ).val * q.val) * star q.val := (mul_assoc _ _ _).symm
        _ = 1 * star q.val := by rw [hinv]
        _ = star q.val := one_mul _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hstar, star_star]
      have hinv : (q⁻¹ : (QuatOrderPadic p a c)ˣ).val * q.val = 1 :=
        congrArg Units.val (inv_mul_cancel q)
      rwa [hstar] at hinv
    · rw [hstar]
      change PadicInt.toZModPow k (q.val.re + 0 * q.val.imI) = 1
      simp only [zero_mul, add_zero, hqre]
    · rw [hstar]
      change PadicInt.toZModPow k (-q.val.imI) = 0
      simp only [map_neg, hqI, neg_zero]
    · rw [hstar]
      change PadicInt.toZModPow k (-q.val.imJ) = 0
      simp only [map_neg, hqJ, neg_zero]
    · rw [hstar]
      change PadicInt.toZModPow k (-q.val.imK) = 0
      simp only [map_neg, hqK, neg_zero]

end Collision.Uniform
