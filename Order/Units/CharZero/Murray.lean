/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Units.CharZero.Statement
public import Order.Units.CharZero.Promislow
public import Order.Units.CharZero.MurrayPoly
public import Order.Units.CharZero.MurraySlices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sharp Characteristic-Zero Obstruction for Murray's 7-Polynomial Ansatz

This module proves `Units0.Proved.murray_no_nontrivial_unit_charZero`: over every field `K` of
characteristic `0` (including `ℂ`), Murray's unconstrained 7-polynomial `z`-only ansatz
(`arXiv:2106.02147`, §2) produces no nontrivial unit in `K[P]` (with any inverse in `K[P]`, and
without assuming `f₄ = z^t f₂`).

Scope: this rules out Murray's specific 7-polynomial `z`-only construction pattern in
characteristic `0`. It does not obstruct characteristic-zero units in `K[P]` in general, which
exist over `ℂ` by Gardam (`arXiv:2312.05240`) and over `ℤ` by O'Neill-Astra and
Bartholdi-Mikhailov (`arXiv:2612.05945`).
-/

@[expose] public section

namespace Units0.Proved

open Finset MonoidAlgebra LaurentPolynomial Units0

/-- Explicit expansion of `evalSlice i j a b (gardamDual (murrayElem f₁…f₇) * murrayElem f₁…f₇)`
at all coordinates needed for the obstruction. -/
private lemma murray_equations {K : Type*} [CommRing K] [Nontrivial K]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial K)
    (c : Kˣ) (j : ℤ)
    (hprod : PromislowGroup.gardamDual (PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) *
        PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇ =
      MonoidAlgebra.single (PromislowGroup.genY ^ j) (c : K)) :
    let g₁ := starZ f₁; let g₂ := starZ f₂; let g₃ := starZ f₃
    let g₄ := starZ f₄; let g₅ := starZ f₅; let g₆ := starZ f₆; let g₇ := starZ f₇
    let Wx := T (-1) * f₁ * g₆ - T (-1) * f₄ * g₂ -
      f₂ * g₄ + f₆ * g₁
    f₂ * g₂ = f₆ * g₆ ∧
    f₄ * g₄ = f₆ * g₆ ∧
    Wx = T (-1) * f₅ * g₂ ∧
    Wx = f₂ * g₅ ∧
    Wx = f₃ * g₄ ∧
    Wx = T (-1) * f₄ * g₃ ∧
    f₁ * g₁ = f₂ * g₃ + f₄ * g₅ ∧
    f₃ * g₃ = 4 * f₆ * g₆ + f₆ * g₇ + f₇ * g₆ ∧
    f₅ * g₅ = 4 * f₆ * g₆ + f₆ * g₇ + f₇ * g₆ ∧
    f₇ * g₇ = C (c : K) := by
  have hj0 : j = 0 := by
    have hCj_ne : (C (c : K) : LaurentPolynomial K) ≠ 0 := by
      intro h0
      have hzero := congrArg (fun p : LaurentPolynomial K => p.coeff 0) h0
      rw [coeff_C_eq, ite_eq_left rfl] at hzero
      exact c.ne_zero hzero
    have hval_j : evalSlice 0 j false false
        (PromislowGroup.gardamDual (PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) *
          PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) =
        C (c : K) := by
      rw [hprod, evalSlice_single_genY_zpow]; simp
    by_contra hjne
    have hlt3 : |j| < 3 := by
      by_contra hge
      have h0 := murray_slice_large f₁ f₂ f₃ f₄ f₅ f₆ f₇ j (by omega)
      rw [hval_j] at h0; exact hCj_ne h0
    have hcases : j = 1 ∨ j = -1 ∨ j = 2 ∨ j = -2 := by
      rcases abs_cases j with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have hm := congrArg (evalSlice 0 (-1) false false) hprod
      rw [evalSlice_single_genY_zpow] at hm
      simp only [show (-1 : ℤ) ≠ 1 by decide, and_false, false_and, ↓reduceIte] at hm
      rw [murray_slice_0_m1, ← murray_slice_0_1, hval_j] at hm; exact hCj_ne hm
    · have hm := congrArg (evalSlice 0 1 false false) hprod
      rw [evalSlice_single_genY_zpow] at hm
      simp only [show (1 : ℤ) ≠ -1 by decide, and_false, false_and, ↓reduceIte] at hm
      rw [murray_slice_0_1, ← murray_slice_0_m1, hval_j] at hm; exact hCj_ne hm
    · have hm := congrArg (evalSlice 0 (-2) false false) hprod
      rw [evalSlice_single_genY_zpow] at hm
      simp only [show (-2 : ℤ) ≠ 2 by decide, and_false, false_and, ↓reduceIte] at hm
      rw [murray_slice_0_m2, ← murray_slice_0_2, hval_j] at hm; exact hCj_ne hm
    · have hm := congrArg (evalSlice 0 2 false false) hprod
      rw [evalSlice_single_genY_zpow] at hm
      simp only [show (2 : ℤ) ≠ -2 by decide, and_false, false_and, ↓reduceIte] at hm
      rw [murray_slice_0_2, ← murray_slice_0_m2, hval_j] at hm; exact hCj_ne hm
  subst hj0
  have hzero : ∀ i y a b, ¬ (i = 0 ∧ y = 0 ∧ a = false ∧ b = false) →
      evalSlice i y a b
        (PromislowGroup.gardamDual (PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) *
        PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇) = 0 := by
    intro i y a b hne
    rw [hprod, evalSlice_single_genY_zpow, ite_eq_right hne]
  have heq_0_2 : f₄ * starZ f₄ = f₆ * starZ f₆ := by
    have h0 := hzero 0 2 false false (by decide)
    rw [murray_slice_0_2] at h0; linear_combination -h0
  have heq_2_0 : f₂ * starZ f₂ = f₆ * starZ f₆ := by
    have h0 := hzero 2 0 false false (by decide)
    rw [murray_slice_2_0] at h0; linear_combination -h0
  have heq_m2_m1 :
      T (-1) * f₁ * starZ f₆ - T (-1) * f₄ * starZ f₂ -
      f₂ * starZ f₄ + f₆ * starZ f₁ = T (-1) * f₅ * starZ f₂ := by
    have h0 := hzero (-2) (-1) true true (by decide)
    rw [murray_slice_TT_m2_m1] at h0; linear_combination h0
  have heq_m2_0 :
      T (-1) * f₁ * starZ f₆ - T (-1) * f₄ * starZ f₂ -
      f₂ * starZ f₄ + f₆ * starZ f₁ = f₂ * starZ f₅ := by
    have h0 := hzero (-2) 0 true true (by decide)
    rw [murray_slice_TT_m2_0] at h0; linear_combination h0
  have heq_m1_m2 :
      T (-1) * f₁ * starZ f₆ - T (-1) * f₄ * starZ f₂ -
      f₂ * starZ f₄ + f₆ * starZ f₁ = f₃ * starZ f₄ := by
    have h0 := hzero (-1) (-2) true true (by decide)
    rw [murray_slice_TT_m1_m2] at h0; linear_combination h0
  have heq_m1_1 :
      T (-1) * f₁ * starZ f₆ - T (-1) * f₄ * starZ f₂ -
      f₂ * starZ f₄ + f₆ * starZ f₁ = T (-1) * f₄ * starZ f₃ := by
    have h0 := hzero (-1) 1 true true (by decide)
    rw [murray_slice_TT_m1_1] at h0; linear_combination h0
  have heq_1_m1 : f₁ * starZ f₁ = f₂ * starZ f₃ + f₄ * starZ f₅ := by
    have h0 := hzero 1 (-1) false false (by decide)
    rw [murray_slice_1_m1] at h0; linear_combination h0 + heq_2_0 + heq_0_2
  have heq_1_1 : f₁ * starZ f₁ = f₃ * starZ f₂ + f₅ * starZ f₄ := by
    have h0 := hzero 1 1 false false (by decide)
    rw [murray_slice_1_1] at h0; linear_combination h0 + heq_2_0 + heq_0_2
  have heq_f3 : f₃ * starZ f₃ = 4 * f₆ * starZ f₆ + f₆ * starZ f₇ + f₇ * starZ f₆ := by
    have h0 := hzero 0 1 false false (by decide)
    rw [murray_slice_0_1] at h0
    linear_combination -h0 + heq_1_m1 + heq_1_1 - 2 * heq_2_0 - 2 * heq_0_2
  have heq_f5 : f₅ * starZ f₅ = 4 * f₆ * starZ f₆ + f₆ * starZ f₇ + f₇ * starZ f₆ := by
    have h0 := hzero 1 0 false false (by decide)
    rw [murray_slice_1_0] at h0
    linear_combination -h0 + heq_1_m1 + heq_1_1 - 2 * heq_2_0 - 2 * heq_0_2
  have heq_f7 : f₇ * starZ f₇ = C (c : K) := by
    have h0 := congrArg (evalSlice 0 0 false false) hprod
    rw [evalSlice_single_genY_zpow] at h0
    simp only [and_self, ↓reduceIte] at h0
    rw [murray_slice_0_0] at h0
    linear_combination h0 - 2 * heq_1_m1 - 2 * heq_1_1 + 2 * heq_2_0 + 2 * heq_0_2 +
      2 * heq_f3 + 2 * heq_f5
  exact ⟨heq_2_0, heq_0_2, heq_m2_m1, heq_m2_0, heq_m1_m2, heq_m1_1, heq_1_m1,
    heq_f3, heq_f5, heq_f7⟩

/-! ### 4. Headline theorem 3: Murray's characteristic-zero obstruction -/

/-- **Sharp characteristic-zero obstruction for Murray's 7-polynomial construction.** -/
theorem murray_no_nontrivial_unit_charZero {K : Type*} [Field K] [CharZero K]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial K)
    (hu : IsUnit (PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇)) :
    ∃ (g : PromislowGroup) (c : Kˣ),
      PromislowGroup.murrayElem f₁ f₂ f₃ f₄ f₅ f₆ f₇ = MonoidAlgebra.single g (c : K) := by
  have hsym := murrayElem_isAbSymmetric f₁ f₂ f₃ f₄ f₅ f₆ f₇
  obtain ⟨c, j, hprod⟩ := abSymmetric_unit_gardamDual_mul _ hsym hu
  obtain ⟨hf2, hf4, hX5, hX5', hX3, hX3', hf1, hf3, hf5, hf7⟩ :=
    murray_equations f₁ f₂ f₃ f₄ f₅ f₆ f₇ c j hprod
  -- Case 1: `f₆ = 0` forces `f₁ = … = f₅ = 0` and `f₇ = T k * C d`, giving a trivial unit.
  by_cases hf6 : f₆ = 0
  · have hmul_star_zero : ∀ f : LaurentPolynomial K, f * starZ f = 0 → f = 0 := fun f h0 =>
      (mul_eq_zero.mp h0).elim id (fun hs => starZ_eq_zero_iff.mp hs)
    have hf2_0 : f₂ = 0 := hmul_star_zero f₂ (by rw [hf2, hf6, zero_mul])
    have hf4_0 : f₄ = 0 := hmul_star_zero f₄ (by rw [hf4, hf6, zero_mul])
    have hf3_0 : f₃ = 0 := hmul_star_zero f₃ (by rw [hf3, hf6]; simp)
    have hf5_0 : f₅ = 0 := hmul_star_zero f₅ (by rw [hf5, hf6]; simp)
    have hf1_0 : f₁ = 0 := hmul_star_zero f₁ (by rw [hf1, hf2_0, hf4_0]; simp)
    obtain ⟨k, d, hd, hf7_eq⟩ := laurent_monomial_of_mul_starZ_eq_C f₇ (c : K) c.ne_zero hf7
    refine ⟨⟨0, 0, k, true, true⟩, Units.mk0 d hd, ?_⟩
    rw [murrayElem_eq_placeZ, hf1_0, hf2_0, hf3_0, hf4_0, hf5_0, hf6, hf7_eq]
    have hplace0 : ∀ i y a b, placeZ i y a b (0 : LaurentPolynomial K) = 0 := fun i y a b => by
      apply MonoidAlgebra.coeff_injective; ext g; rw [coeff_placeZ]; split_ifs <;> simp
    simp only [add_zero, mul_zero, zero_add, hplace0]
    apply MonoidAlgebra.coeff_injective
    ext g
    rw [coeff_placeZ, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      coeff_T_mul_eq, coeff_C_eq]
    by_cases hg : (⟨0, 0, k, true, true⟩ : PromislowGroup) = g
    · subst hg; simp
    · rw [ite_eq_right hg]
      by_cases hm : (0 : ℤ) = g.x ∧ (0 : ℤ) = g.y ∧ true = g.ca ∧ true = g.cb
      · rw [ite_eq_left hm]
        have hzne : g.z - k ≠ 0 := fun hz =>
          hg (PromislowGroup.ext hm.1 hm.2.1 (by dsimp only; omega) hm.2.2.1 hm.2.2.2)
        rw [ite_eq_right hzne]
      · rw [ite_eq_right hm]
  · -- Case 2: `f₆ ≠ 0` leads to contradiction via `murray_poly_contradiction`.
    exfalso
    have hmul_star_zero : ∀ f : LaurentPolynomial K, f * starZ f = 0 → f = 0 := fun f h0 =>
      (mul_eq_zero.mp h0).elim id (fun hs => starZ_eq_zero_iff.mp hs)
    have hf6s_ne : f₆ * starZ f₆ ≠ 0 := mul_ne_zero hf6 (fun h => hf6 (starZ_eq_zero_iff.mp h))
    have hf2_ne : f₂ ≠ 0 := fun h0 => hf6s_ne (by rw [← hf2, h0, zero_mul])
    have hf4_ne : f₄ ≠ 0 := fun h0 => hf6s_ne (by rw [← hf4, h0, zero_mul])
    have hT1m1 : T (1 : ℤ) * T (-1 : ℤ) = (1 : LaurentPolynomial K) := by
      rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
    -- Step 2.1: Prove `f₁ * f₂ * f₄ = (f₄^2 + T 1 * f₂^2) * f₆` by showing `D * starZ D = 0`.
    let Wx : LaurentPolynomial K :=
      T (-1) * f₁ * starZ f₆ - T (-1) * f₄ * starZ f₂ -
      f₂ * starZ f₄ + f₆ * starZ f₁
    have hX_f4f3 : f₄ * starZ f₃ = T 1 * Wx := by
      have h1 := congrArg (T (1 : ℤ) * ·) hX3'
      dsimp only [Wx]
      calc f₄ * starZ f₃ = (T 1 * T (-1)) * (f₄ * starZ f₃) := by
            rw [hT1m1, one_mul]
        _ = T 1 * (T (-1) * f₄ * starZ f₃) := by ring
        _ = T 1 *
              (T (-1) * f₁ * starZ f₆ - T (-1) * f₄ * starZ f₂ -
                f₂ * starZ f₄ + f₆ * starZ f₁) := h1.symm
    have hX_f2f5 : f₂ * starZ f₅ = Wx := hX5'.symm
    have hf1_X : f₂ * f₄ * (f₁ * starZ f₁) = (f₄ ^ 2 + T 1 * f₂ ^ 2) * Wx := by
      calc f₂ * f₄ * (f₁ * starZ f₁)
          = f₂ * f₄ * (f₂ * starZ f₃ + f₄ * starZ f₅) := by rw [hf1]
        _ = f₂ ^ 2 * (f₄ * starZ f₃) + f₄ ^ 2 * (f₂ * starZ f₅) := by ring
        _ = f₂ ^ 2 * (T 1 * Wx) + f₄ ^ 2 * Wx := by rw [hX_f4f3, hX_f2f5]
        _ = (f₄ ^ 2 + T 1 * f₂ ^ 2) * Wx := by ring
    let D : LaurentPolynomial K := f₁ * f₂ * f₄ - (f₄ ^ 2 + T 1 * f₂ ^ 2) * f₆
    have hD_norm : D * starZ D = 0 := by
      have hstarD : starZ D =
          starZ f₁ * starZ f₂ * starZ f₄ -
            (starZ f₄ ^ 2 + T (-1) * starZ f₂ ^ 2) * starZ f₆ := by
        dsimp only [D]
        simp only [map_sub, map_add, map_mul, map_pow, starZ_T]
      rw [hstarD]
      dsimp only [D]
      dsimp only [Wx] at hf1_X
      have hf24 : f₂ * starZ f₂ = f₄ * starZ f₄ := by rw [hf2, hf4]
      linear_combination
        (starZ f₂ * starZ f₄) * hf1_X
        - (T (-1) * f₁ * f₄ * starZ f₂ * starZ f₆) * hf24
        + (f₁ * f₂ * starZ f₄ * starZ f₆) * hf24
        + (f₁ * f₂ ^ 2 * starZ f₂ * starZ f₄ * starZ f₆) * hT1m1
        - (f₄ ^ 2 * starZ f₄ ^ 2 + T 1 * f₂ ^ 2 * starZ f₄ ^ 2) * hf2
        - (T (-1) * f₄ ^ 2 * starZ f₂ ^ 2 +
            T 1 * T (-1) * f₂ ^ 2 * starZ f₂ ^ 2) * hf4
    have hf1_eq : f₁ * f₂ * f₄ = (f₄ ^ 2 + T 1 * f₂ ^ 2) * f₆ :=
      sub_eq_zero.mp (hmul_star_zero D hD_norm)
    -- Step 2.2: Deduce `Wx = f₆ * starZ f₁`, hence `f₁ * starZ f₁ = f₃ * starZ f₃`, hence
    -- `(f₆ * starZ f₇ + f₇ * starZ f₆) * (f₄ * starZ f₄) =`
    -- `T (-1) * (f₄ * starZ f₂ - T 1 * f₂ * starZ f₄)^2`.
    have hX_eq : Wx = f₆ * starZ f₁ := by
      apply mul_left_cancel₀ (mul_ne_zero hf2_ne hf4_ne)
      dsimp only [Wx]
      linear_combination
        (T (-1) * starZ f₆) * hf1_eq
        + (f₂ ^ 2 * f₆ * starZ f₆) * hT1m1
        - (T (-1) * f₄ ^ 2) * hf2
        - (f₂ ^ 2) * hf4
    have hf3_eq_f1 : f₃ * starZ f₃ = f₁ * starZ f₁ := by
      have h1 : f₃ * starZ f₄ = f₆ * starZ f₁ := hX3.symm.trans hX_eq
      have h2 : starZ f₃ * f₄ = starZ f₆ * f₁ := by
        have := congrArg starZ h1
        simpa only [map_mul, starZ_invol] using this
      apply mul_right_cancel₀ hf6s_ne
      calc f₃ * starZ f₃ * (f₆ * starZ f₆)
          = f₃ * starZ f₃ * (f₄ * starZ f₄) := by rw [hf4]
        _ = (f₃ * starZ f₄) * (starZ f₃ * f₄) := by ring
        _ = (f₆ * starZ f₁) * (starZ f₆ * f₁) := by rw [h1, h2]
        _ = f₁ * starZ f₁ * (f₆ * starZ f₆) := by ring
    have hnorm_diff :
        (f₆ * starZ f₇ + f₇ * starZ f₆) * (f₄ * starZ f₄) =
        T (-1) * (f₄ * starZ f₂ - T 1 * f₂ * starZ f₄) ^ 2 := by
      have hstar_f1 : starZ f₁ * starZ f₂ * starZ f₄ =
          (starZ f₄ ^ 2 + T (-1) * starZ f₂ ^ 2) * starZ f₆ := by
        have := congrArg starZ hf1_eq
        simpa only [map_mul, map_add, map_pow, starZ_T] using this
      apply mul_right_cancel₀ hf6s_ne
      have h1 : (f₁ * f₂ * f₄) * (starZ f₁ * starZ f₂ * starZ f₄) =
          ((f₄ ^ 2 + T 1 * f₂ ^ 2) * f₆) *
            ((starZ f₄ ^ 2 + T (-1) * starZ f₂ ^ 2) * starZ f₆) := by
        rw [hf1_eq, hstar_f1]
      have hT2 : (T (-1 : ℤ) : LaurentPolynomial K) *
          (T (1 : ℤ) * T (1 : ℤ)) =
          T (1 : ℤ) := by
        rw [← mul_assoc, mul_comm (T (-1 : ℤ)), hT1m1, one_mul]
      have hff : (f₄ ^ 2 + T 1 * f₂ ^ 2) *
          (starZ f₄ ^ 2 + T (-1) * starZ f₂ ^ 2) -
          4 * (f₆ * starZ f₆) * (f₄ * starZ f₄) =
          T (-1) * (f₄ * starZ f₂ - T 1 * f₂ * starZ f₄) ^ 2 := by
        have h22 : f₂ ^ 2 * starZ f₂ ^ 2 = (f₆ * starZ f₆) * (f₄ * starZ f₄) := by
          calc f₂ ^ 2 * starZ f₂ ^ 2 = (f₂ * starZ f₂) * (f₂ * starZ f₂) := by ring
            _ = (f₆ * starZ f₆) * (f₄ * starZ f₄) := by rw [hf2, hf4]
        have h44 : f₄ ^ 2 * starZ f₄ ^ 2 = (f₆ * starZ f₆) * (f₄ * starZ f₄) := by
          calc f₄ ^ 2 * starZ f₄ ^ 2 = (f₄ * starZ f₄) * (f₄ * starZ f₄) := by ring
            _ = (f₆ * starZ f₆) * (f₄ * starZ f₄) := by rw [hf4]
        have h24 : f₂ * starZ f₂ * (f₄ * starZ f₄) = (f₆ * starZ f₆) * (f₄ * starZ f₄) := by
          rw [hf2]
        linear_combination
          h44 + h22 + 2 * h24
          + (f₂ ^ 2 * starZ f₂ ^ 2 + 2 * f₂ * starZ f₂ * f₄ * starZ f₄) * hT1m1
          - (f₂ ^ 2 * starZ f₄ ^ 2) * hT2
      calc (f₆ * starZ f₇ + f₇ * starZ f₆) * (f₄ * starZ f₄) * (f₆ * starZ f₆)
          = (f₃ * starZ f₃ - 4 * f₆ * starZ f₆) * (f₄ * starZ f₄) * (f₆ * starZ f₆) := by
            rw [hf3]; ring
        _ = (f₁ * starZ f₁) * (f₂ * starZ f₂) * (f₄ * starZ f₄) -
            4 * (f₆ * starZ f₆) * (f₄ * starZ f₄) * (f₆ * starZ f₆) := by
            rw [hf3_eq_f1, hf2]; ring
        _ = (f₁ * f₂ * f₄) * (starZ f₁ * starZ f₂ * starZ f₄) -
            4 * (f₆ * starZ f₆) * (f₄ * starZ f₄) * (f₆ * starZ f₆) := by ring
        _ = ((f₄ ^ 2 + T 1 * f₂ ^ 2) *
              (starZ f₄ ^ 2 + T (-1) * starZ f₂ ^ 2) -
              4 * (f₆ * starZ f₆) * (f₄ * starZ f₄)) * (f₆ * starZ f₆) := by
            rw [h1]; ring
        _ = T (-1) * (f₄ * starZ f₂ - T 1 * f₂ * starZ f₄) ^ 2 *
              (f₆ * starZ f₆) := by rw [hff]
    -- Step 2.3: Factor `f₂, f₄, f₆, f₇` into `T^k * toLaurent F`.
    obtain ⟨k₂, F₂, hF₂0, hf2_rep⟩ := exists_T_mul_toLaurent f₂ hf2_ne
    obtain ⟨k₄, F₄, hF₄0, hf4_rep⟩ := exists_T_mul_toLaurent f₄ hf4_ne
    obtain ⟨k₆, F₆, hF₆0, hf6_rep⟩ := exists_T_mul_toLaurent f₆ hf6
    obtain ⟨k₇, d₇, hd₇, hf7_rep⟩ := laurent_monomial_of_mul_starZ_eq_C f₇ (c : K) c.ne_zero hf7
    have hF₆ne : F₆ ≠ 0 := fun h0 => hF₆0 (by simp [h0])
    have hF₄₂_rev : F₄ * F₄.reverse = F₂ * F₂.reverse :=
      mul_reverse_eq_of_mul_starZ_eq F₄ F₂ k₄ k₂ hF₄0 hF₂0 (by rw [← hf4_rep, ← hf2_rep, hf4, hf2])
    obtain ⟨D₂₄, P, ε, hε, hP0, hD₂₄_ne, hcopP, hF₄_eq, hF₂_eq⟩ :=
      exists_coprime_reverse_of_mul_reverse_eq F₄ F₂ hF₄0 hF₂0 hF₄₂_rev
    have hPne : P ≠ 0 := fun h0 => hP0 (by simp [h0])
    have hPrev0 : P.reverse.coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_zero_reverse]; exact Polynomial.leadingCoeff_ne_zero.mpr hPne
    have hPrev_ne : P.reverse ≠ 0 := fun h0 => hPrev0 (by simp [h0])
    have hP_rev_deg : P.reverse.natDegree = P.natDegree := by
      rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hP0),
        Nat.sub_zero]
    have hP_rev_rev : P.reverse.reverse = P :=
      reverse_reverse_eq P hP0
    have hε_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
    have hCε_sq : Polynomial.C ε * Polynomial.C ε = (1 : Polynomial K) := by
      rw [← map_mul, hε_sq, map_one]
    -- Step 2.4: Show `P * P.reverse ∣ F₆` from `f₁ * f₂ * f₄ = (f₄^2 + T 1 * f₂^2) * f₆`.
    set k : ℤ := k₄ - k₂
    have hdivF₆ : P * P.reverse ∣ F₆ := by
      by_cases hf1_0 : f₁ = 0
      · rw [hf1_0, zero_mul, zero_mul] at hf1_eq
        have hzero : f₄ ^ 2 + T 1 * f₂ ^ 2 = 0 :=
          (mul_eq_zero.mp hf1_eq.symm).resolve_right hf6
        rw [hf4_rep, hf2_rep, hF₄_eq, hF₂_eq] at hzero
        have hD2_ne : Polynomial.toLaurent (D₂₄ ^ 2) ≠ 0 := fun h0 =>
          pow_ne_zero 2 hD₂₄_ne (toLaurent_injective (h0.trans (map_zero _).symm))
        -- `T^(2k₄) P^2 + T^(2k₂+1) P.reverse^2 = 0` is impossible by parity of `2k₄` vs `2k₂+1`!
        have hsum0 : T (2 * k₄) * Polynomial.toLaurent (P ^ 2) +
            T (2 * k₂ + 1) * Polynomial.toLaurent (P.reverse ^ 2) = 0 := by
          apply mul_left_cancel₀ hD2_ne
          have h1 : (T k₄ * Polynomial.toLaurent (D₂₄ * P)) ^ 2 =
              Polynomial.toLaurent (D₂₄ ^ 2) *
                (T (2 * k₄) * Polynomial.toLaurent (P ^ 2)) := by
            rw [mul_pow, sq (T k₄), ← LaurentPolynomial.T_add,
              show k₄ + k₄ = 2 * k₄ by ring]
            simp only [map_mul, map_pow]; ring
          have h2 : T 1 *
              (T k₂ *
                Polynomial.toLaurent (D₂₄ * (Polynomial.C ε * P.reverse))) ^ 2 =
              Polynomial.toLaurent (D₂₄ ^ 2) *
                (T (2 * k₂ + 1) * Polynomial.toLaurent (P.reverse ^ 2)) := by
            rw [mul_pow, sq (T k₂), ← mul_assoc, ← mul_assoc,
              ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add,
              show 1 + k₂ + k₂ = 2 * k₂ + 1 by ring]
            simp only [map_mul, map_pow]
            have hC2 : Polynomial.toLaurent (Polynomial.C ε) ^ 2 = 1 := by
              rw [← map_pow, sq, hCε_sq, map_one]
            rw [mul_pow, mul_pow, hC2, one_mul]; ring
          rw [mul_add, ← h1, ← h2, mul_zero]; exact hzero
        exfalso
        -- Evaluate coefficient at `min (2*k₄) (2*k₂+1)`: strictly one term contributes!
        by_cases hlt : 2 * k₄ < 2 * k₂ + 1
        · have hc := congrArg (fun q : LaurentPolynomial K => q.coeff (2 * k₄)) hsum0
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
            Finsupp.zero_apply, coeff_T_mul_eq, coeff_T_mul_eq,
            sub_self, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, toLaurent_coeff_ofNat_eq,
            toLaurent_coeff_neg_eq _ _ (by omega), add_zero, sq,
            Polynomial.mul_coeff_zero] at hc
          exact mul_ne_zero hP0 hP0 hc
        · have hgt : 2 * k₂ + 1 < 2 * k₄ := by omega
          have hc := congrArg (fun q : LaurentPolynomial K => q.coeff (2 * k₂ + 1)) hsum0
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
            Finsupp.zero_apply, coeff_T_mul_eq, coeff_T_mul_eq,
            sub_self, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, toLaurent_coeff_ofNat_eq,
            toLaurent_coeff_neg_eq _ _ (by omega), zero_add, sq,
            Polynomial.mul_coeff_zero] at hc
          exact mul_ne_zero hPrev0 hPrev0 hc
      · obtain ⟨k₁, F₁, _, hf1_rep⟩ := exists_T_mul_toLaurent f₁ hf1_0
        rw [hf1_rep, hf2_rep, hf4_rep, hf6_rep, hF₄_eq, hF₂_eq] at hf1_eq
        have hD2_ne : Polynomial.toLaurent (D₂₄ ^ 2) ≠ 0 := fun h0 =>
          pow_ne_zero 2 hD₂₄_ne (toLaurent_injective (h0.trans (map_zero _).symm))
        have hcan :
            T (k₁ + k₂ + k₄) * Polynomial.toLaurent (Polynomial.C ε * F₁ * (P * P.reverse)) =
            (T (2 * k₄ + k₆) * Polynomial.toLaurent (P ^ 2) +
              T (2 * k₂ + 1 + k₆) * Polynomial.toLaurent (P.reverse ^ 2)) *
              Polynomial.toLaurent F₆ := by
          apply mul_left_cancel₀ hD2_ne
          have hC2 : Polynomial.toLaurent (Polynomial.C ε) ^ 2 = 1 := by
            rw [← map_pow, sq, hCε_sq, map_one]
          have hT_lhs : (T k₁ : LaurentPolynomial K) *
              T k₂ * T k₄ =
              T (k₁ + k₂ + k₄) := by
            rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
          have hT_r1 : (T k₄ : LaurentPolynomial K) ^ 2 *
              T k₆ =
              T (2 * k₄ + k₆) := by
            rw [sq, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]; congr 1; ring
          have hT_r2 : (T 1 : LaurentPolynomial K) *
              T k₂ ^ 2 * T k₆ =
              T (2 * k₂ + 1 + k₆) := by
            rw [sq, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
            congr 1; ring
          simp only [map_mul, map_pow] at hf1_eq ⊢
          calc Polynomial.toLaurent D₂₄ ^ 2 *
                  (T (k₁ + k₂ + k₄) *
                    (Polynomial.toLaurent (Polynomial.C ε) * Polynomial.toLaurent F₁ *
                      (Polynomial.toLaurent P * Polynomial.toLaurent P.reverse)))
              = (T k₁ * Polynomial.toLaurent F₁) *
                  (T k₂ * (Polynomial.toLaurent D₂₄ *
                    (Polynomial.toLaurent (Polynomial.C ε) * Polynomial.toLaurent P.reverse))) *
                  (T k₄ * (Polynomial.toLaurent D₂₄ * Polynomial.toLaurent P)) := by
                rw [← hT_lhs]; ring
            _ = ((T k₄ * (Polynomial.toLaurent D₂₄ * Polynomial.toLaurent P)) ^ 2 +
                  T 1 *
                    (T k₂ * (Polynomial.toLaurent D₂₄ *
                      (Polynomial.toLaurent (Polynomial.C ε) *
                        Polynomial.toLaurent P.reverse))) ^ 2) *
                  (T k₆ * Polynomial.toLaurent F₆) := hf1_eq
            _ = Polynomial.toLaurent D₂₄ ^ 2 *
                  ((T (2 * k₄ + k₆) * Polynomial.toLaurent P ^ 2 +
                    T (2 * k₂ + 1 + k₆) * Polynomial.toLaurent P.reverse ^ 2) *
                    Polynomial.toLaurent F₆) := by
                rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hC2, one_mul, ← hT_r1, ← hT_r2]
                ring
        -- Shift all `T` exponents to nonnegative `ℕ` and pass to `K[X]`.
        let shift : ℤ := min (k₁ + k₂ + k₄) (min (2 * k₄ + k₆) (2 * k₂ + 1 + k₆))
        have hs1 : 0 ≤ k₁ + k₂ + k₄ - shift := by dsimp only [shift]; omega
        have hs2 : 0 ≤ 2 * k₄ + k₆ - shift := by dsimp only [shift]; omega
        have hs3 : 0 ≤ 2 * k₂ + 1 + k₆ - shift := by dsimp only [shift]; omega
        let a₁ : ℕ := (k₁ + k₂ + k₄ - shift).toNat
        let a₂ : ℕ := (2 * k₄ + k₆ - shift).toNat
        let a₃ : ℕ := (2 * k₂ + 1 + k₆ - shift).toNat
        have hpoly : Polynomial.X ^ a₁ * (Polynomial.C ε * F₁ * (P * P.reverse)) =
            (Polynomial.X ^ a₂ * P ^ 2 + Polynomial.X ^ a₃ * P.reverse ^ 2) * F₆ := by
          apply toLaurent_injective
          have hT_toL : ∀ n : ℕ, Polynomial.toLaurent (Polynomial.X ^ n : Polynomial K) =
              T (n : ℤ) := fun n => by
            rw [map_pow, Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one]
          have hmul := congrArg (T (-shift) * ·) hcan
          simp only [map_mul, map_add, hT_toL, ← mul_assoc, ← LaurentPolynomial.T_add] at hmul ⊢
          have he1 : -shift + (k₁ + k₂ + k₄) = (a₁ : ℤ) := by dsimp only [a₁]; omega
          have he2 : -shift + (2 * k₄ + k₆) = (a₂ : ℤ) := by dsimp only [a₂]; omega
          have he3 : -shift + (2 * k₂ + 1 + k₆) = (a₃ : ℤ) := by dsimp only [a₃]; omega
          rw [mul_add, add_mul] at hmul
          simp only [← mul_assoc, ← LaurentPolynomial.T_add] at hmul
          rw [he1, he2, he3] at hmul
          simpa only [add_mul, mul_assoc] using hmul
        have hcop_XP : IsCoprime Polynomial.X P := by
          obtain ⟨q, hq⟩ : Polynomial.X ∣ (P - Polynomial.C (P.coeff 0)) := by
            rw [Polynomial.X_dvd_iff]; simp
          refine ⟨-Polynomial.C (P.coeff 0)⁻¹ * q, Polynomial.C (P.coeff 0)⁻¹, ?_⟩
          calc -Polynomial.C (P.coeff 0)⁻¹ * q * Polynomial.X + Polynomial.C (P.coeff 0)⁻¹ * P
              = Polynomial.C (P.coeff 0)⁻¹ * (P - Polynomial.X * q) := by ring
            _ = Polynomial.C (P.coeff 0)⁻¹ * Polynomial.C (P.coeff 0) := by rw [← hq]; ring
            _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hP0, map_one]
        have hcop_XPrev : IsCoprime Polynomial.X P.reverse := by
          obtain ⟨q, hq⟩ : Polynomial.X ∣ (P.reverse - Polynomial.C (P.reverse.coeff 0)) := by
            rw [Polynomial.X_dvd_iff]; simp
          refine ⟨-Polynomial.C (P.reverse.coeff 0)⁻¹ * q, Polynomial.C (P.reverse.coeff 0)⁻¹, ?_⟩
          calc -Polynomial.C (P.reverse.coeff 0)⁻¹ * q * Polynomial.X +
                  Polynomial.C (P.reverse.coeff 0)⁻¹ * P.reverse
              = Polynomial.C (P.reverse.coeff 0)⁻¹ * (P.reverse - Polynomial.X * q) := by ring
            _ = Polynomial.C (P.reverse.coeff 0)⁻¹ * Polynomial.C (P.reverse.coeff 0) := by
                rw [← hq]; ring
            _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hPrev0, map_one]
        have hcop_sum_P :
            IsCoprime (Polynomial.X ^ a₂ * P ^ 2 + Polynomial.X ^ a₃ * P.reverse ^ 2) P := by
          have h1 : IsCoprime (Polynomial.X ^ a₃ * P.reverse ^ 2) P :=
            (hcop_XP.pow_left).mul_left (hcopP.symm.pow_left)
          convert h1.add_mul_left_left (Polynomial.X ^ a₂ * P) using 1
          ring
        have hcop_sum_Prev :
            IsCoprime (Polynomial.X ^ a₂ * P ^ 2 + Polynomial.X ^ a₃ * P.reverse ^ 2)
              P.reverse := by
          have h1 : IsCoprime (Polynomial.X ^ a₂ * P ^ 2) P.reverse :=
            (hcop_XPrev.pow_left).mul_left (hcopP.pow_left)
          convert h1.add_mul_left_left (Polynomial.X ^ a₃ * P.reverse) using 1
          ring
        have hcop_sum :
            IsCoprime (P * P.reverse)
              (Polynomial.X ^ a₂ * P ^ 2 + Polynomial.X ^ a₃ * P.reverse ^ 2) :=
          hcop_sum_P.symm.mul_left hcop_sum_Prev.symm
        exact hcop_sum.dvd_of_dvd_mul_left ⟨Polynomial.X ^ a₁ * Polynomial.C ε * F₁, by
          linear_combination hpoly.symm⟩
    -- Step 2.5: Express `hnorm_diff` in terms of `Q` and construct `L = f₇ B_laur - f₆ A_laur`.
    let M : ℕ := if 0 < 2 * k - 1 then (2 * k - 1).toNat else (1 - 2 * k).toNat
    let Q : Polynomial K :=
      if 0 < 2 * k - 1 then Polynomial.X ^ M * P ^ 2 - P.reverse ^ 2
      else P ^ 2 - Polynomial.X ^ M * P.reverse ^ 2
    set d : ℕ := P.natDegree
    let N_D : LaurentPolynomial K := Polynomial.toLaurent D₂₄ * starZ (Polynomial.toLaurent D₂₄)
    have hND_ne : N_D ≠ 0 := by
      have hD_toL : Polynomial.toLaurent D₂₄ ≠ 0 := fun h0 =>
        hD₂₄_ne (toLaurent_injective (h0.trans (map_zero _).symm))
      exact mul_ne_zero hD_toL (fun h => hD_toL (starZ_eq_zero_iff.mp h))
    have hf4_norm : f₄ * starZ f₄ =
        N_D * T (-(d : ℤ)) * Polynomial.toLaurent (P * P.reverse) := by
      rw [hf4_rep, hF₄_eq, map_mul, map_mul, starZ_T, map_mul, starZ_toLaurent P]
      dsimp only [N_D, d]
      rw [map_mul]
      calc T k₄ * (Polynomial.toLaurent D₂₄ * Polynomial.toLaurent P) *
              (T (-k₄) *
                (starZ (Polynomial.toLaurent D₂₄) *
                  (T (-(P.natDegree : ℤ)) * Polynomial.toLaurent P.reverse)))
          = (T k₄ * T (-k₄)) *
              (Polynomial.toLaurent D₂₄ * starZ (Polynomial.toLaurent D₂₄)) *
              T (-(P.natDegree : ℤ)) *
              (Polynomial.toLaurent P * Polynomial.toLaurent P.reverse) := by ring
        _ = Polynomial.toLaurent D₂₄ * starZ (Polynomial.toLaurent D₂₄) *
              T (-(P.natDegree : ℤ)) *
              (Polynomial.toLaurent P * Polynomial.toLaurent P.reverse) := by
            rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, one_mul]
    have hdiff_eq :
        T (-1) * (f₄ * starZ f₂ - T 1 * f₂ * starZ f₄) ^ 2 =
        N_D ^ 2 * T (-(2 * (d : ℤ)) - (M : ℤ)) * Polynomial.toLaurent (Q ^ 2) := by
      have hstar_P : starZ (Polynomial.toLaurent P) =
          T (-(d : ℤ)) * Polynomial.toLaurent P.reverse := starZ_toLaurent P
      have hstar_Prev : starZ (Polynomial.toLaurent P.reverse) =
          T (-(d : ℤ)) * Polynomial.toLaurent P := by
        rw [starZ_toLaurent, hP_rev_deg, hP_rev_rev]
      have hsub_eq : f₄ * starZ f₂ - T 1 * f₂ * starZ f₄ =
          Polynomial.toLaurent (Polynomial.C ε) * N_D * T (-(d : ℤ)) *
            (T k * Polynomial.toLaurent (P ^ 2) -
              T (1 - k) * Polynomial.toLaurent (P.reverse ^ 2)) := by
        rw [hf4_rep, hf2_rep, hF₄_eq, hF₂_eq]
        simp only [map_mul, map_pow, starZ_T, hstar_P, hstar_Prev]
        have hT1 : (T k₄ : LaurentPolynomial K) * T (-k₂) = T k := by
          rw [← LaurentPolynomial.T_add]; congr 1
        have hT2 : (T 1 : LaurentPolynomial K) * T k₂ * T (-k₄) = T (1 - k) := by
          rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]; congr 1; dsimp only [k]; omega
        have hC_star : starZ (Polynomial.toLaurent (Polynomial.C ε)) =
            Polynomial.toLaurent (Polynomial.C ε) := by
          rw [Polynomial.toLaurent_C, starZ_C]
        rw [hC_star]
        dsimp only [N_D]
        rw [← hT1, ← hT2]; ring
      have hQ_laur :
          T (-1) *
            (T k * Polynomial.toLaurent (P ^ 2) -
              T (1 - k) * Polynomial.toLaurent (P.reverse ^ 2)) ^ 2 =
          T (-(M : ℤ)) * Polynomial.toLaurent (Q ^ 2) := by
        have hT_toL : ∀ n : ℕ, Polynomial.toLaurent (Polynomial.X ^ n : Polynomial K) =
            T (n : ℤ) := fun n => by
          rw [map_pow, Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one]
        dsimp only [Q, M]
        split_ifs with hk
        · have hM_eq : (((2 * k - 1).toNat : ℕ) : ℤ) = 2 * k - 1 := by omega
          have hfac : T k * Polynomial.toLaurent (P ^ 2) -
              T (1 - k) * Polynomial.toLaurent (P.reverse ^ 2) =
              T (1 - k) *
                Polynomial.toLaurent
                  (Polynomial.X ^ (2 * k - 1).toNat * P ^ 2 - P.reverse ^ 2) := by
            simp only [map_sub, map_mul, hT_toL, hM_eq, mul_sub, ← mul_assoc,
              ← LaurentPolynomial.T_add]
            congr 2; congr 1; ring
          rw [hfac, mul_pow, map_pow, sq (T (1 - k)), ← mul_assoc, ← mul_assoc,
            ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
          congr 2; omega
        · have hM_eq : (((1 - 2 * k).toNat : ℕ) : ℤ) = 1 - 2 * k := by omega
          have hfac : T k * Polynomial.toLaurent (P ^ 2) -
              T (1 - k) * Polynomial.toLaurent (P.reverse ^ 2) =
              T k *
                Polynomial.toLaurent
                  (P ^ 2 - Polynomial.X ^ (1 - 2 * k).toNat * P.reverse ^ 2) := by
            simp only [map_sub, map_mul, hT_toL, hM_eq, mul_sub, ← mul_assoc,
              ← LaurentPolynomial.T_add]
            congr 2; congr 1; ring
          rw [hfac, mul_pow, map_pow, sq (T k), ← mul_assoc, ← mul_assoc,
            ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
          congr 2; omega
      have hC2 : Polynomial.toLaurent (Polynomial.C ε) ^ 2 = 1 := by
        rw [← map_pow, sq, hCε_sq, map_one]
      rw [hsub_eq, mul_pow, mul_pow, mul_pow, hC2, one_mul]
      calc T (-1) *
              (N_D ^ 2 * T (-(d : ℤ)) ^ 2 *
                (T k * Polynomial.toLaurent (P ^ 2) -
                  T (1 - k) * Polynomial.toLaurent (P.reverse ^ 2)) ^ 2)
          = N_D ^ 2 * T (-(d : ℤ)) ^ 2 *
              (T (-1) *
                (T k * Polynomial.toLaurent (P ^ 2) -
                  T (1 - k) * Polynomial.toLaurent (P.reverse ^ 2)) ^ 2) := by ring
        _ = N_D ^ 2 * T (-(d : ℤ)) ^ 2 *
              (T (-(M : ℤ)) * Polynomial.toLaurent (Q ^ 2)) := by rw [hQ_laur]
        _ = N_D ^ 2 * T (-(2 * (d : ℤ)) - (M : ℤ)) *
              Polynomial.toLaurent (Q ^ 2) := by
            rw [sq (T (-(d : ℤ))), ← mul_assoc, mul_assoc (N_D ^ 2),
              ← LaurentPolynomial.T_add, ← mul_assoc, mul_assoc (N_D ^ 2),
              ← LaurentPolynomial.T_add]
            congr 2; congr 1; ring
    -- Deduce `(f₆ * starZ f₇ + f₇ * starZ f₆) * B_laur = (f₆ * starZ f₆) * A_laur`.
    let B_laur : LaurentPolynomial K := Polynomial.toLaurent (P ^ 2 * P.reverse ^ 2)
    let A_laur : LaurentPolynomial K := T (-(M : ℤ)) * Polynomial.toLaurent (Q ^ 2)
    have hAB_rel : (f₆ * starZ f₇ + f₇ * starZ f₆) * B_laur = (f₆ * starZ f₆) * A_laur := by
      have h1 := congrArg (· * Polynomial.toLaurent (P * P.reverse)) hnorm_diff
      rw [hdiff_eq] at h1
      apply mul_left_cancel₀ hND_ne
      apply mul_left_cancel₀ (show T (-(d : ℤ)) ≠ 0 from by
        intro h0
        have := congrArg (T (d : ℤ) * ·) h0
        rw [mul_zero, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero] at this
        exact one_ne_zero this)
      have hB_sq :
          Polynomial.toLaurent (P * P.reverse) * Polynomial.toLaurent (P * P.reverse) = B_laur := by
        dsimp only [B_laur]; rw [← map_mul]; congr 1; ring
      have hT_split : (T (-(2 * (d : ℤ)) - (M : ℤ)) : LaurentPolynomial K) =
          T (-(d : ℤ)) * T (-(d : ℤ)) * T (-(M : ℤ)) := by
        rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]; congr 1; ring
      dsimp only [A_laur]
      calc T (-(d : ℤ)) * (N_D * ((f₆ * starZ f₇ + f₇ * starZ f₆) * B_laur))
          = (f₆ * starZ f₇ + f₇ * starZ f₆) *
              (N_D * T (-(d : ℤ)) * Polynomial.toLaurent (P * P.reverse)) *
              Polynomial.toLaurent (P * P.reverse) := by rw [← hB_sq]; ring
        _ = (f₆ * starZ f₇ + f₇ * starZ f₆) * (f₄ * starZ f₄) *
              Polynomial.toLaurent (P * P.reverse) := by rw [← hf4_norm]
        _ = N_D ^ 2 * T (-(2 * (d : ℤ)) - (M : ℤ)) *
              Polynomial.toLaurent (Q ^ 2) * Polynomial.toLaurent (P * P.reverse) := h1
        _ = T (-(d : ℤ)) *
              (N_D * ((N_D * T (-(d : ℤ)) * Polynomial.toLaurent (P * P.reverse)) *
                (T (-(M : ℤ)) * Polynomial.toLaurent (Q ^ 2)))) := by
            rw [hT_split]; ring
        _ = T (-(d : ℤ)) *
              (N_D * ((f₆ * starZ f₆) * (T (-(M : ℤ)) * Polynomial.toLaurent (Q ^ 2)))) := by
            rw [← hf4_norm, hf4]
    -- Step 2.6: Define `L = f₇ * B_laur - f₆ * A_laur` and prove
    -- `L * starZ L = (f₇ * B_laur) * starZ (f₇ * B_laur)`.
    let L : LaurentPolynomial K := f₇ * B_laur - f₆ * A_laur
    have hstarB : starZ B_laur = T (-(4 * (d : ℤ))) * B_laur := by
      dsimp only [B_laur]
      simp only [map_mul, map_pow, starZ_toLaurent, hP_rev_deg, hP_rev_rev]
      dsimp only [d]
      calc (T (-(P.natDegree : ℤ)) * Polynomial.toLaurent P.reverse) ^ 2 *
              (T (-(P.natDegree : ℤ)) * Polynomial.toLaurent P) ^ 2
          = (T (-(P.natDegree : ℤ)) ^ 2 * T (-(P.natDegree : ℤ)) ^ 2) *
              (Polynomial.toLaurent P ^ 2 * Polynomial.toLaurent P.reverse ^ 2) := by ring
        _ = T (-(4 * (P.natDegree : ℤ))) *
              (Polynomial.toLaurent P ^ 2 * Polynomial.toLaurent P.reverse ^ 2) := by
            rw [sq (T (-(P.natDegree : ℤ))), ← LaurentPolynomial.T_add,
              ← LaurentPolynomial.T_add]
            congr 1; congr 1; ring
    have hstarA : starZ A_laur = T (-(4 * (d : ℤ))) * A_laur := by
      have hstarQ : starZ (Polynomial.toLaurent Q) =
          -T (-(M : ℤ) - 2 * (d : ℤ)) * Polynomial.toLaurent Q := by
        have hT_toL : ∀ n : ℕ, Polynomial.toLaurent (Polynomial.X ^ n : Polynomial K) =
            T (n : ℤ) := fun n => by
          rw [map_pow, Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one]
        dsimp only [Q, M]
        split_ifs
        · simp only [map_sub, map_mul, map_pow, hT_toL, starZ_T, starZ_toLaurent,
            hP_rev_deg, hP_rev_rev]
          dsimp only [d]
          set nM : ℕ := (2 * k - 1).toNat
          have h1 : -(nM : ℤ) - 2 * (P.natDegree : ℤ) + (nM : ℤ) =
              -(P.natDegree : ℤ) + -(P.natDegree : ℤ) := by ring
          have h2 : -(nM : ℤ) + (-(P.natDegree : ℤ) + -(P.natDegree : ℤ)) =
              -(nM : ℤ) - 2 * (P.natDegree : ℤ) := by ring
          rw [mul_pow, mul_pow, sq (T (-(P.natDegree : ℤ))),
            ← LaurentPolynomial.T_add, ← mul_assoc, ← LaurentPolynomial.T_add, h2,
            neg_mul, mul_sub, ← mul_assoc, ← LaurentPolynomial.T_add, h1]
          ring
        · simp only [map_sub, map_mul, map_pow, hT_toL, starZ_T, starZ_toLaurent,
            hP_rev_deg, hP_rev_rev]
          dsimp only [d]
          set nM : ℕ := (1 - 2 * k).toNat
          have h1 : -(nM : ℤ) - 2 * (P.natDegree : ℤ) + (nM : ℤ) =
              -(P.natDegree : ℤ) + -(P.natDegree : ℤ) := by ring
          have h2 : -(nM : ℤ) + (-(P.natDegree : ℤ) + -(P.natDegree : ℤ)) =
              -(nM : ℤ) - 2 * (P.natDegree : ℤ) := by ring
          rw [mul_pow, mul_pow, sq (T (-(P.natDegree : ℤ))),
            ← LaurentPolynomial.T_add, ← mul_assoc, ← LaurentPolynomial.T_add, h2,
            neg_mul, mul_sub, ← mul_assoc, ← LaurentPolynomial.T_add, h1]
          ring
      dsimp only [A_laur]
      rw [map_mul, starZ_T, map_pow, map_pow, hstarQ]
      calc T (-(-(M : ℤ))) *
              (-T (-(M : ℤ) - 2 * (d : ℤ)) * Polynomial.toLaurent Q) ^ 2
          = (T (M : ℤ) * T (-(M : ℤ) - 2 * (d : ℤ)) ^ 2) *
              Polynomial.toLaurent Q ^ 2 := by rw [neg_neg]; ring
        _ = T (-(4 * (d : ℤ))) *
              (T (-(M : ℤ)) * Polynomial.toLaurent Q ^ 2) := by
            rw [sq, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, ← mul_assoc,
              ← LaurentPolynomial.T_add]
            congr 1; congr 1; ring
    have hL_norm : L * starZ L = (f₇ * B_laur) * starZ (f₇ * B_laur) := by
      dsimp only [L]
      rw [map_sub, map_mul, map_mul, hstarB, hstarA]
      linear_combination -(T (-(4 * (d : ℤ))) * A_laur) * hAB_rel
    -- Step 2.7: Factor `(L, f₇ * B_laur)` to get coprime `(R, R.reverse)` and invoke
    -- `murray_poly_contradiction`.
    let G_B : Polynomial K := Polynomial.C d₇ * (P ^ 2 * P.reverse ^ 2)
    have hGB0 : G_B.coeff 0 ≠ 0 := by
      dsimp only [G_B]
      simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero, sq]
      exact mul_ne_zero hd₇ (mul_ne_zero (mul_ne_zero hP0 hP0) (mul_ne_zero hPrev0 hPrev0))
    have hf7B_eq : f₇ * B_laur = T k₇ * Polynomial.toLaurent G_B := by
      rw [hf7_rep]
      dsimp only [B_laur, G_B]
      rw [← Polynomial.toLaurent_C, mul_assoc, ← map_mul]
    have hL_ne : L ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hL_norm
      have hf7B_ne : f₇ * B_laur ≠ 0 := by
        rw [hf7B_eq]
        refine mul_ne_zero ?_ (fun h => hGB0 (by
          have := toLaurent_injective (h.trans (map_zero _).symm); simp [this]))
        intro ht
        have := congrArg (T (-k₇) * ·) ht
        rw [mul_zero, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero] at this
        exact one_ne_zero this
      exact mul_ne_zero hf7B_ne (fun h => hf7B_ne (starZ_eq_zero_iff.mp h)) hL_norm.symm
    obtain ⟨k_L, F_L, hFL0, hL_rep⟩ := exists_T_mul_toLaurent L hL_ne
    have hFL_GB_rev : F_L * F_L.reverse = G_B * G_B.reverse :=
      mul_reverse_eq_of_mul_starZ_eq F_L G_B k_L k₇ hFL0 hGB0 (by rw [← hL_rep, ← hf7B_eq, hL_norm])
    obtain ⟨D_L, R, η, hη, hR0, _, hcopR, hFL_eq, hGB_eq⟩ :=
      exists_coprime_reverse_of_mul_reverse_eq F_L G_B hFL0 hGB0 hFL_GB_rev
    have hη_sq : η * η = 1 := by rcases hη with rfl | rfl <;> ring
    -- Apply `murray_poly_contradiction`!
    refine murray_poly_contradiction P R F₆ k (k_L - k₇) ε η d₇
      hP0 hR0 hF₆ne hd₇ hε hη hcopP hcopR hdivF₆ ?_
    intro A_num hA_num
    have hQ2_eq : A_num = Q ^ 2 := by
      rw [hA_num]; dsimp only [Q, M]; split_ifs <;> rfl
    rw [hQ2_eq]
    have hDL_Rrev : Polynomial.C η * (D_L * R.reverse) = G_B := by
      rw [hGB_eq]; ring
    -- From `f₇ * B_laur - L = f₆ * A_laur`, multiply by `C η * toLaurent R.reverse`.
    have hsub_laur : f₇ * B_laur - L = f₆ * A_laur := by dsimp only [L]; ring
    have hkey :
        (T k₇ * Polynomial.toLaurent R.reverse -
          T k_L * Polynomial.toLaurent (Polynomial.C η * R)) *
          Polynomial.toLaurent (P ^ 2 * P.reverse ^ 2) =
        Polynomial.toLaurent (Polynomial.C d₇⁻¹) * T (k₆ - (M : ℤ)) *
          Polynomial.toLaurent (R.reverse * Q ^ 2 * F₆) := by
      have hC_eta :
          Polynomial.toLaurent (Polynomial.C η) * Polynomial.toLaurent (Polynomial.C η) = 1 := by
        rw [← map_mul, ← map_mul, hη_sq, map_one, map_one]
      have hC_d7 :
          Polynomial.toLaurent (Polynomial.C d₇⁻¹) * Polynomial.toLaurent (Polynomial.C d₇) =
            1 := by
        rw [← map_mul, ← map_mul, inv_mul_cancel₀ hd₇, map_one, map_one]
      have hDL_eq :
          Polynomial.toLaurent (Polynomial.C d₇⁻¹) * Polynomial.toLaurent (Polynomial.C η) *
          Polynomial.toLaurent D_L * Polynomial.toLaurent R.reverse =
          Polynomial.toLaurent (P ^ 2 * P.reverse ^ 2) := by
        have h1 : Polynomial.toLaurent (Polynomial.C η) * Polynomial.toLaurent D_L *
            Polynomial.toLaurent R.reverse =
            Polynomial.toLaurent (Polynomial.C d₇) *
              Polynomial.toLaurent (P ^ 2 * P.reverse ^ 2) := by
          rw [← map_mul, ← map_mul, ← map_mul]
          congr 1
          calc Polynomial.C η * D_L * R.reverse = G_B := by rw [hGB_eq]; ring
            _ = Polynomial.C d₇ * (P ^ 2 * P.reverse ^ 2) := rfl
        calc Polynomial.toLaurent (Polynomial.C d₇⁻¹) * Polynomial.toLaurent (Polynomial.C η) *
                Polynomial.toLaurent D_L * Polynomial.toLaurent R.reverse
            = Polynomial.toLaurent (Polynomial.C d₇⁻¹) *
                (Polynomial.toLaurent (Polynomial.C η) * Polynomial.toLaurent D_L *
                  Polynomial.toLaurent R.reverse) := by ring
          _ = Polynomial.toLaurent (Polynomial.C d₇⁻¹) *
                (Polynomial.toLaurent (Polynomial.C d₇) *
                  Polynomial.toLaurent (P ^ 2 * P.reverse ^ 2)) := by
              rw [h1]
          _ = (Polynomial.toLaurent (Polynomial.C d₇⁻¹) * Polynomial.toLaurent (Polynomial.C d₇)) *
                Polynomial.toLaurent (P ^ 2 * P.reverse ^ 2) := by ring
          _ = Polynomial.toLaurent (P ^ 2 * P.reverse ^ 2) := by rw [hC_d7, one_mul]
      simp only [map_mul]
      have hmul2 := congrArg
        (fun q => Polynomial.toLaurent (Polynomial.C d₇⁻¹ * R.reverse) * q) hsub_laur
      rw [hf7B_eq, hL_rep, hf6_rep, hFL_eq, hGB_eq] at hmul2
      dsimp only [A_laur] at hmul2
      simp only [map_mul] at hmul2
      have hT_rhs : (T k₆ : LaurentPolynomial K) * T (-(M : ℤ)) = T (k₆ - (M : ℤ)) := by
        rw [← LaurentPolynomial.T_add]; congr 1
      have hGB_toL : Polynomial.toLaurent (Polynomial.C d₇⁻¹) *
          (Polynomial.toLaurent D_L *
            (Polynomial.toLaurent (Polynomial.C η) * Polynomial.toLaurent R.reverse)) =
          Polynomial.toLaurent (P ^ 2 * P.reverse ^ 2) := by
        rw [← hDL_eq]; ring
      have hDL_no_eta : Polynomial.toLaurent (Polynomial.C d₇⁻¹) *
          Polynomial.toLaurent D_L * Polynomial.toLaurent R.reverse =
          Polynomial.toLaurent (Polynomial.C η) * Polynomial.toLaurent (P ^ 2 * P.reverse ^ 2) := by
        calc Polynomial.toLaurent (Polynomial.C d₇⁻¹) * Polynomial.toLaurent D_L *
                Polynomial.toLaurent R.reverse
            = Polynomial.toLaurent (Polynomial.C η) *
                (Polynomial.toLaurent (Polynomial.C η) *
                  (Polynomial.toLaurent (Polynomial.C d₇⁻¹) * Polynomial.toLaurent D_L *
                    Polynomial.toLaurent R.reverse)) := by
              rw [← mul_assoc, hC_eta, one_mul]
          _ = Polynomial.toLaurent (Polynomial.C η) *
                (Polynomial.toLaurent (Polynomial.C d₇⁻¹) * Polynomial.toLaurent (Polynomial.C η) *
                  Polynomial.toLaurent D_L * Polynomial.toLaurent R.reverse) := by ring
          _ = Polynomial.toLaurent (Polynomial.C η) *
                Polynomial.toLaurent (P ^ 2 * P.reverse ^ 2) := by
              rw [hDL_eq]
      calc (T k₇ * Polynomial.toLaurent R.reverse -
              T k_L * (Polynomial.toLaurent (Polynomial.C η) * Polynomial.toLaurent R)) *
              (Polynomial.toLaurent (P ^ 2) * Polynomial.toLaurent (P.reverse ^ 2))
          = T k₇ * Polynomial.toLaurent R.reverse *
              (Polynomial.toLaurent (Polynomial.C d₇⁻¹) *
                (Polynomial.toLaurent D_L *
                  (Polynomial.toLaurent (Polynomial.C η) * Polynomial.toLaurent R.reverse))) -
            T k_L * Polynomial.toLaurent R *
              (Polynomial.toLaurent (Polynomial.C d₇⁻¹) * Polynomial.toLaurent D_L *
                Polynomial.toLaurent R.reverse) := by
              rw [hGB_toL, hDL_no_eta, map_mul]; ring
        _ = Polynomial.toLaurent (Polynomial.C d₇⁻¹) * Polynomial.toLaurent R.reverse *
              (T k₇ *
                  (Polynomial.toLaurent D_L *
                    (Polynomial.toLaurent (Polynomial.C η) * Polynomial.toLaurent R.reverse)) -
                T k_L * (Polynomial.toLaurent D_L * Polynomial.toLaurent R)) := by ring
        _ = Polynomial.toLaurent (Polynomial.C d₇⁻¹) * Polynomial.toLaurent R.reverse *
              (T k₆ * Polynomial.toLaurent F₆ *
                (T (-(M : ℤ)) * Polynomial.toLaurent (Q ^ 2))) := hmul2
        _ = Polynomial.toLaurent (Polynomial.C d₇⁻¹) * T (k₆ - (M : ℤ)) *
              (Polynomial.toLaurent R.reverse * Polynomial.toLaurent (Q ^ 2) *
                Polynomial.toLaurent F₆) := by
              rw [← hT_rhs]; ring
    -- Convert `hkey` to `K[X]` by multiplying by `T^shift`.
    have hT_toL : ∀ n : ℕ, Polynomial.toLaurent (Polynomial.X ^ n : Polynomial K) =
        T (n : ℤ) := fun n => by
      rw [map_pow, Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one]
    split_ifs with hs
    · let shift : ℤ := min k₇ (k₆ - (M : ℤ))
      refine ⟨(k₇ - shift).toNat, (k₆ - (M : ℤ) - shift).toNat, ?_⟩
      apply toLaurent_injective
      have hmul := congrArg (T (-shift) * ·) hkey
      simp only [map_mul, map_sub, hT_toL]
      have he1 : ((k₇ - shift).toNat : ℤ) = k₇ - shift := by dsimp only [shift]; omega
      have he2 : ((k₆ - (M : ℤ) - shift).toNat : ℤ) = k₆ - (M : ℤ) - shift := by
        dsimp only [shift]; omega
      have hes : ((k_L - k₇).toNat : ℤ) = k_L - k₇ := by omega
      rw [he1, he2, hes]
      have hT1 : (T (k₇ - shift) : LaurentPolynomial K) = T (-shift) * T k₇ := by
        rw [← LaurentPolynomial.T_add]; congr 1; ring
      have hT2 : (T (k₇ - shift) : LaurentPolynomial K) * T (k_L - k₇) =
          T (-shift) * T k_L := by
        rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]; congr 1; ring
      have hT3 : (T (k₆ - (M : ℤ) - shift) : LaurentPolynomial K) =
          T (-shift) * T (k₆ - (M : ℤ)) := by
        rw [← LaurentPolynomial.T_add]; congr 1; ring
      calc T (k₇ - shift) *
              (Polynomial.toLaurent R.reverse -
                Polynomial.toLaurent (Polynomial.C η) * T (k_L - k₇) *
                  Polynomial.toLaurent R) *
              (Polynomial.toLaurent (P ^ 2) * Polynomial.toLaurent (P.reverse ^ 2))
          = T (-shift) *
              ((T k₇ * Polynomial.toLaurent R.reverse -
                T k_L * Polynomial.toLaurent (Polynomial.C η * R)) *
                Polynomial.toLaurent (P ^ 2 * P.reverse ^ 2)) := by
              rw [map_mul, map_mul, mul_sub]
              calc (T (k₇ - shift) * Polynomial.toLaurent R.reverse -
                      T (k₇ - shift) *
                        (Polynomial.toLaurent (Polynomial.C η) * T (k_L - k₇) *
                          Polynomial.toLaurent R)) *
                      (Polynomial.toLaurent (P ^ 2) * Polynomial.toLaurent (P.reverse ^ 2))
                  = (T (-shift) * T k₇ * Polynomial.toLaurent R.reverse -
                      T (-shift) * T k_L *
                        (Polynomial.toLaurent (Polynomial.C η) * Polynomial.toLaurent R)) *
                      (Polynomial.toLaurent (P ^ 2) * Polynomial.toLaurent (P.reverse ^ 2)) := by
                    rw [← hT1, ← hT2]; ring
                _ = _ := by ring
        _ = T (-shift) *
              (Polynomial.toLaurent (Polynomial.C d₇⁻¹) * T (k₆ - (M : ℤ)) *
                Polynomial.toLaurent (R.reverse * Q ^ 2 * F₆)) := hmul
        _ = Polynomial.toLaurent (Polynomial.C d₇⁻¹) * T (k₆ - (M : ℤ) - shift) *
              Polynomial.toLaurent R.reverse * Polynomial.toLaurent (Q ^ 2) *
              Polynomial.toLaurent F₆ := by
              rw [hT3, map_mul, map_mul]; ring
    · let shift : ℤ := min k_L (k₆ - (M : ℤ))
      refine ⟨(k_L - shift).toNat, (k₆ - (M : ℤ) - shift).toNat, ?_⟩
      apply toLaurent_injective
      have hmul := congrArg (T (-shift) * ·) hkey
      simp only [map_mul, map_sub, hT_toL]
      have he1 : ((k_L - shift).toNat : ℤ) = k_L - shift := by dsimp only [shift]; omega
      have he2 : ((k₆ - (M : ℤ) - shift).toNat : ℤ) = k₆ - (M : ℤ) - shift := by
        dsimp only [shift]; omega
      have hes : ((-(k_L - k₇)).toNat : ℤ) = k₇ - k_L := by omega
      rw [he1, he2, hes]
      have hT1 : (T (k_L - shift) : LaurentPolynomial K) * T (k₇ - k_L) =
          T (-shift) * T k₇ := by
        rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]; congr 1; ring
      have hT2 : (T (k_L - shift) : LaurentPolynomial K) =
          T (-shift) * T k_L := by
        rw [← LaurentPolynomial.T_add]; congr 1; ring
      have hT3 : (T (k₆ - (M : ℤ) - shift) : LaurentPolynomial K) =
          T (-shift) * T (k₆ - (M : ℤ)) := by
        rw [← LaurentPolynomial.T_add]; congr 1; ring
      calc T (k_L - shift) *
              (T (k₇ - k_L) * Polynomial.toLaurent R.reverse -
                Polynomial.toLaurent (Polynomial.C η) * Polynomial.toLaurent R) *
              (Polynomial.toLaurent (P ^ 2) * Polynomial.toLaurent (P.reverse ^ 2))
          = T (-shift) *
              ((T k₇ * Polynomial.toLaurent R.reverse -
                T k_L * Polynomial.toLaurent (Polynomial.C η * R)) *
                Polynomial.toLaurent (P ^ 2 * P.reverse ^ 2)) := by
              rw [map_mul, map_mul, mul_sub]
              calc (T (k_L - shift) *
                      (T (k₇ - k_L) * Polynomial.toLaurent R.reverse) -
                      T (k_L - shift) *
                        (Polynomial.toLaurent (Polynomial.C η) * Polynomial.toLaurent R)) *
                      (Polynomial.toLaurent (P ^ 2) * Polynomial.toLaurent (P.reverse ^ 2))
                  = (T (-shift) * T k₇ * Polynomial.toLaurent R.reverse -
                      T (-shift) * T k_L *
                        (Polynomial.toLaurent (Polynomial.C η) * Polynomial.toLaurent R)) *
                      (Polynomial.toLaurent (P ^ 2) * Polynomial.toLaurent (P.reverse ^ 2)) := by
                    rw [← hT1, ← hT2]; ring
                _ = _ := by ring
        _ = T (-shift) *
              (Polynomial.toLaurent (Polynomial.C d₇⁻¹) * T (k₆ - (M : ℤ)) *
                Polynomial.toLaurent (R.reverse * Q ^ 2 * F₆)) := hmul
        _ = Polynomial.toLaurent (Polynomial.C d₇⁻¹) * T (k₆ - (M : ℤ) - shift) *
              Polynomial.toLaurent R.reverse * Polynomial.toLaurent (Q ^ 2) *
              Polynomial.toLaurent F₆ := by
              rw [hT3, map_mul, map_mul]; ring

end Units0.Proved
