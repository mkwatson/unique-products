module

public import Collision
public import Order.Kappa.Geom.SL2C
public import Order.Kappa.Geom.Statement

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cocompact finiteness of the sub-2 trace-clique number in `SL₂(ℂ)`

This file proves the two cocompact finiteness theorems on the definitions of `Order.Kappa.Geom.Statement`:

* `KappaGeom.Proved.traceCliqueNumber_lt_top_of_cocompact`: every discrete, purely loxodromic
  subgroup `G ≤ SL₂(ℂ)` with finitely many conjugacy classes of trace norm `< 2` has finite
  sub-2 trace-clique number `traceCliqueNumber G < ⊤`.
* `KappaGeom.Proved.collisionCapacity_lt_top_of_cocompact`: consequently `collisionCapacity G < ⊤`.

For any sub-2 trace clique `S` of size at least `2`, right-translating and conjugating places `1`
and a representative `γ ∈ C \ {1}` in `S`. Diagonalizing `γ` as `diag(λ, λ⁻¹)` (`‖λ‖ > 1`) bounds
the diagonal entries `a, d` and off-diagonal product `b * c` of every `v ∈ S \ {1, γ}`. Pure
loxodromicity rules out nontrivial upper/lower-triangular elements (via the parabolic commutator
`[γ, v]`), while conjugating by a power `γ ^ k` balances one off-diagonal element `v₁'` into a
fixed finite Frobenius ball `F₁(γ)`. The pairwise trace bound `‖trace (v₁' * v₂⁻¹)‖ < 2` then
forces every remaining element `v₂` into a single uniform Frobenius ball depending only on `γ`.
-/

@[expose] public section

namespace KappaGeom.Proved

open Collision Finset
open scoped Pointwise

/-! ### Frobenius norm submultiplicativity and explicit `2 × 2` diagonalization -/

/-- Squared Frobenius norm of an arbitrary `2 × 2` complex matrix. -/
noncomputable def frobNormSqMat (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ ^ 2

lemma frobNormSqMat_nonneg (A : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ frobNormSqMat A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma frobNormSq_eq_mat (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    frobNormSq g = frobNormSqMat g.1 := rfl

/-- Two-term Cauchy–Schwarz inequality in `ℂ`. -/
lemma norm_add_mul_sq_le (x₁ x₂ y₁ y₂ : ℂ) :
    ‖x₁ * y₁ + x₂ * y₂‖ ^ 2 ≤ (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) * (‖y₁‖ ^ 2 + ‖y₂‖ ^ 2) := by
  have htri : ‖x₁ * y₁ + x₂ * y₂‖ ≤ ‖x₁‖ * ‖y₁‖ + ‖x₂‖ * ‖y₂‖ := by
    calc
      ‖x₁ * y₁ + x₂ * y₂‖ ≤ ‖x₁ * y₁‖ + ‖x₂ * y₂‖ := norm_add_le _ _
      _ = ‖x₁‖ * ‖y₁‖ + ‖x₂‖ * ‖y₂‖ := by rw [norm_mul, norm_mul]
  have hnn : 0 ≤ ‖x₁ * y₁ + x₂ * y₂‖ := norm_nonneg _
  have hsq : ‖x₁ * y₁ + x₂ * y₂‖ ^ 2 ≤ (‖x₁‖ * ‖y₁‖ + ‖x₂‖ * ‖y₂‖) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (‖x₁‖ * ‖y₂‖ - ‖x₂‖ * ‖y₁‖)]

/-- Entrywise squared Frobenius bound for a `2 × 2` matrix with diagonal norms `≤ M` and
off-diagonal norms `≤ K`. -/
lemma frobNormSqMat_le_of_entry_bounds (A : Matrix (Fin 2) (Fin 2) ℂ) {M K : ℝ}
    (h00 : ‖A 0 0‖ ≤ M) (h01 : ‖A 0 1‖ ≤ K) (h10 : ‖A 1 0‖ ≤ K) (h11 : ‖A 1 1‖ ≤ M) :
    frobNormSqMat A ≤ 2 * M ^ 2 + 2 * K ^ 2 := by
  unfold frobNormSqMat
  simp only [Fin.sum_univ_two]
  nlinarith [norm_nonneg (A 0 0), norm_nonneg (A 0 1), norm_nonneg (A 1 0), norm_nonneg (A 1 1)]

/-- Entrywise squared Frobenius bound for a `2 × 2` matrix with diagonal norms `≤ M` and squared
off-diagonal norms `≤ B`. -/
lemma frobNormSqMat_le_of_sq_bounds (A : Matrix (Fin 2) (Fin 2) ℂ) {M B : ℝ}
    (h00 : ‖A 0 0‖ ≤ M) (h01 : ‖A 0 1‖ ^ 2 ≤ B) (h10 : ‖A 1 0‖ ^ 2 ≤ B) (h11 : ‖A 1 1‖ ≤ M) :
    frobNormSqMat A ≤ 2 * M ^ 2 + 2 * B := by
  unfold frobNormSqMat
  simp only [Fin.sum_univ_two]
  nlinarith [norm_nonneg (A 0 0), norm_nonneg (A 1 1)]

/-- Submultiplicativity of squared Frobenius norm on `2 × 2` complex matrices. -/
lemma frobNormSqMat_mul_le (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    frobNormSqMat (A * B) ≤ frobNormSqMat A * frobNormSqMat B := by
  unfold frobNormSqMat
  simp only [Fin.sum_univ_two, Matrix.mul_apply]
  have h00 := norm_add_mul_sq_le (A 0 0) (A 0 1) (B 0 0) (B 1 0)
  have h01 := norm_add_mul_sq_le (A 0 0) (A 0 1) (B 0 1) (B 1 1)
  have h10 := norm_add_mul_sq_le (A 1 0) (A 1 1) (B 0 0) (B 1 0)
  have h11 := norm_add_mul_sq_le (A 1 0) (A 1 1) (B 0 1) (B 1 1)
  nlinarith

/-- Every complex number has a square root. -/
lemma complex_exists_sq (w : ℂ) : ∃ z : ℂ, z ^ 2 = w := by
  set r : ℝ := ‖w‖
  have hr_ge_re : |w.re| ≤ r := Complex.abs_re_le_norm w
  have hr_sq : r ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hpos1 : 0 ≤ (r + w.re) / 2 := by linarith [neg_abs_le w.re, hr_ge_re]
  have hpos2 : 0 ≤ (r - w.re) / 2 := by linarith [le_abs_self w.re, hr_ge_re]
  set x : ℝ := Real.sqrt ((r + w.re) / 2)
  set y : ℝ := (if 0 ≤ w.im then (1 : ℝ) else -1) * Real.sqrt ((r - w.re) / 2)
  refine ⟨⟨x, y⟩, ?_⟩
  have hx2 : x ^ 2 = (r + w.re) / 2 := Real.sq_sqrt hpos1
  have hy2 : y ^ 2 = (r - w.re) / 2 := by
    have hs : (if 0 ≤ w.im then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
    calc
      y ^ 2 = (if 0 ≤ w.im then (1 : ℝ) else -1) ^ 2 * (Real.sqrt ((r - w.re) / 2)) ^ 2 := by
        ring
      _ = 1 * ((r - w.re) / 2) := by rw [hs, Real.sq_sqrt hpos2]
      _ = (r - w.re) / 2 := one_mul _
  have hxy_sq : (2 * x * y) ^ 2 = w.im ^ 2 := by
    calc
      (2 * x * y) ^ 2 = 4 * x ^ 2 * y ^ 2 := by ring
      _ = 4 * ((r + w.re) / 2) * ((r - w.re) / 2) := by rw [hx2, hy2]
      _ = r ^ 2 - w.re ^ 2 := by ring
      _ = w.im ^ 2 := by linarith [hr_sq]
  have h2xy : 2 * x * y = w.im := by
    have hx_nn : 0 ≤ x := Real.sqrt_nonneg _
    have hsr_nn : 0 ≤ Real.sqrt ((r - w.re) / 2) := Real.sqrt_nonneg _
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxy_sq with h | h
    · exact h
    · by_cases him : 0 ≤ w.im
      · have hy_nn : 0 ≤ y := by simp only [y, him, ↓reduceIte, one_mul]; exact hsr_nn
        have hprod_nn : 0 ≤ 2 * x * y := by positivity
        linarith
      · have hy_np : y ≤ 0 := by simp only [y, him, ↓reduceIte, neg_mul, one_mul]; linarith
        have hprod_np : 2 * x * y ≤ 0 := by nlinarith
        linarith
  apply Complex.ext
  · simp only [sq, Complex.mul_re]
    nlinarith [hx2, hy2]
  · simp only [sq, Complex.mul_im]
    linarith [h2xy]

/-- Every loxodromic element `γ ∈ SL₂(ℂ)` (whose trace does not lie in `[-2, 2] ⊂ ℝ`) is
conjugate over `GL₂(ℂ)` to `diag(λ, λ⁻¹)` with `1 < ‖λ‖`. -/
lemma exists_diag_of_loxodromic (γ : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hlox : ¬ ((Matrix.trace γ.1).im = 0 ∧ |(Matrix.trace γ.1).re| ≤ 2)) :
    ∃ (lam : ℂ) (P Pinv : Matrix (Fin 2) (Fin 2) ℂ),
      1 < ‖lam‖ ∧
      P * Pinv = 1 ∧
      Pinv * P = 1 ∧
      Pinv * γ.1 * P = !![lam, 0; 0, lam⁻¹] := by
  set τ : ℂ := Matrix.trace γ.1
  obtain ⟨δ, hδ⟩ := complex_exists_sq (τ ^ 2 - 4)
  set μ₁ : ℂ := (τ + δ) / 2
  set μ₂ : ℂ := (τ - δ) / 2
  have hsum_μ : μ₁ + μ₂ = τ := by ring
  have hprod_μ : μ₁ * μ₂ = 1 := by
    have : μ₁ * μ₂ = (τ ^ 2 - δ ^ 2) / 4 := by ring
    rw [this, hδ]; ring
  have hμ1_ne : μ₁ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hprod_μ; exact zero_ne_one hprod_μ
  have hμ2_eq : μ₂ = μ₁⁻¹ := eq_inv_of_mul_eq_one_right hprod_μ
  have hnorm_ne_one : ‖μ₁‖ ≠ 1 := by
    intro h1
    have hns : Complex.normSq μ₁ = 1 := by
      rw [Complex.normSq_eq_norm_sq, h1]; norm_num
    have hinv_conj : μ₁⁻¹ = starRingEnd ℂ μ₁ := by
      rw [Complex.inv_def, hns]; simp
    have hτ_eq : τ = μ₁ + starRingEnd ℂ μ₁ := by rw [← hsum_μ, hμ2_eq, hinv_conj]
    apply hlox
    refine ⟨?_, ?_⟩
    · rw [hτ_eq]; simp
    · have hre : τ.re = 2 * μ₁.re := by rw [hτ_eq]; simp; ring
      rw [hre, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hle := Complex.abs_re_le_norm μ₁
      linarith
  have hlam_ex : ∃ lam : ℂ, 1 < ‖lam‖ ∧ lam + lam⁻¹ = τ := by
    rcases lt_or_gt_of_ne hnorm_ne_one with hlt | hgt
    · refine ⟨μ₁⁻¹, ?_, ?_⟩
      · rw [norm_inv]
        have hpos : 0 < ‖μ₁‖ := norm_pos_iff.mpr hμ1_ne
        exact (one_lt_inv₀ hpos).mpr hlt
      · rw [inv_inv, add_comm, ← hμ2_eq, hsum_μ]
    · exact ⟨μ₁, hgt, by rw [← hμ2_eq, hsum_μ]⟩
  obtain ⟨lam, hlam_gt, hlam_sum⟩ := hlam_ex
  have hlam_ne0 : lam ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hlam_gt; linarith
  have hlam_ne_inv : lam ≠ lam⁻¹ := by
    intro heq
    have h1 : ‖lam‖ = ‖lam⁻¹‖ := congrArg norm heq
    rw [norm_inv] at h1
    have hpos : 0 < ‖lam‖ := by linarith
    have hsq : ‖lam‖ * ‖lam‖ = 1 := by
      have := mul_inv_cancel₀ (ne_of_gt hpos)
      rwa [← h1] at this
    nlinarith
  set p := γ.1 0 0
  set q := γ.1 0 1
  set r := γ.1 1 0
  set s := γ.1 1 1
  have hdet : p * s - q * r = 1 := by
    have := γ.2; rwa [Matrix.det_fin_two] at this
  have htr : p + s = lam + lam⁻¹ := by
    have : τ = p + s := by simp [τ, Matrix.trace, Matrix.diag, Fin.sum_univ_two, p, s]
    exact this.symm.trans hlam_sum.symm
  have hlam2 : lam ^ 2 - (p + s) * lam + 1 = 0 := by
    have hmul : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam_ne0
    linear_combination -lam * htr - hmul
  have hlaminv2 : (lam⁻¹) ^ 2 - (p + s) * lam⁻¹ + 1 = 0 := by
    have hmul : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam_ne0
    linear_combination -lam⁻¹ * htr - hmul
  have mk_from_P : ∀ P : Matrix (Fin 2) (Fin 2) ℂ, P.det ≠ 0 →
      γ.1 * P = P * !![lam, 0; 0, lam⁻¹] →
      ∃ Pinv : Matrix (Fin 2) (Fin 2) ℂ,
        P * Pinv = 1 ∧ Pinv * P = 1 ∧ Pinv * γ.1 * P = !![lam, 0; 0, lam⁻¹] := by
    intro P hPdet hγP
    set Pinv : Matrix (Fin 2) (Fin 2) ℂ := P.det⁻¹ • P.adjugate
    have hPP : P * Pinv = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hPdet, one_smul]
    have hPinvP : Pinv * P = 1 := by
      rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hPdet, one_smul]
    refine ⟨Pinv, hPP, hPinvP, ?_⟩
    calc
      Pinv * γ.1 * P = Pinv * (γ.1 * P) := Matrix.mul_assoc _ _ _
      _ = Pinv * (P * !![lam, 0; 0, lam⁻¹]) := by rw [hγP]
      _ = (Pinv * P) * !![lam, 0; 0, lam⁻¹] := (Matrix.mul_assoc _ _ _).symm
      _ = !![lam, 0; 0, lam⁻¹] := by rw [hPinvP, Matrix.one_mul]
  by_cases hq : q ≠ 0
  · set P : Matrix (Fin 2) (Fin 2) ℂ := !![q, q; lam - p, lam⁻¹ - p]
    have hPdet : P.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp only [P, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsub : lam⁻¹ - lam ≠ 0 := sub_ne_zero.mpr hlam_ne_inv.symm
      have heq : q * (lam⁻¹ - p) - q * (lam - p) = q * (lam⁻¹ - lam) := by ring
      rw [heq]
      exact mul_ne_zero hq hsub
    have hγP : γ.1 * P = P * !![lam, 0; 0, lam⁻¹] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two, p, q]
      · ring
      · ring
      · linear_combination -hdet - hlam2
      · linear_combination -hdet - hlaminv2
    obtain ⟨Pinv, h1, h2, h3⟩ := mk_from_P P hPdet hγP
    exact ⟨lam, P, Pinv, hlam_gt, h1, h2, h3⟩
  push Not at hq
  by_cases hr : r ≠ 0
  · set P : Matrix (Fin 2) (Fin 2) ℂ := !![lam - s, lam⁻¹ - s; r, r]
    have hPdet : P.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp only [P, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsub : lam - lam⁻¹ ≠ 0 := sub_ne_zero.mpr hlam_ne_inv
      have heq : (lam - s) * r - (lam⁻¹ - s) * r = (lam - lam⁻¹) * r := by ring
      rw [heq]
      exact mul_ne_zero hsub hr
    have hγP : γ.1 * P = P * !![lam, 0; 0, lam⁻¹] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two, r, s]
      · linear_combination -hdet - hlam2
      · linear_combination -hdet - hlaminv2
      · ring
      · ring
    obtain ⟨Pinv, h1, h2, h3⟩ := mk_from_P P hPdet hγP
    exact ⟨lam, P, Pinv, hlam_gt, h1, h2, h3⟩
  push Not at hr
  have hps : p * s = 1 := by
    rw [hq, zero_mul, sub_zero] at hdet
    exact hdet
  have hfac : (p - lam) * (p - lam⁻¹) = 0 := by
    have : p * (p + s) - p * s = p ^ 2 := by ring
    rw [htr, hps] at this
    have hmul : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam_ne0
    linear_combination -this + hmul
  rcases mul_eq_zero.mp hfac with hp1 | hp2
  · have hp_eq : p = lam := sub_eq_zero.mp hp1
    have hs_eq : s = lam⁻¹ := by linear_combination htr - hp_eq
    refine ⟨lam, 1, 1, hlam_gt, Matrix.one_mul 1, Matrix.one_mul 1, ?_⟩
    rw [Matrix.one_mul, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [p, q, r, s, hp_eq, hs_eq, hq, hr]
  · have hp_eq : p = lam⁻¹ := sub_eq_zero.mp hp2
    have hs_eq : s = lam := by linear_combination htr - hp_eq
    set P : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    have hP2 : P * P = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨lam, P, P, hlam_gt, hP2, hP2, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, p, q, r, s,
        hp_eq, hs_eq, hq, hr]

/-! ### Balancing and off-diagonal bounds in a diagonalized basis -/

/-- Given `‖lam‖ > 1` and positive reals `b, c > 0` with `b * c ≤ M ^ 2 + 1`, there exists `k : ℤ`
such that `‖lam‖ ^ (2k) * b` and `‖lam‖ ^ (-2k) * c` are both at most `‖lam‖ * √(M ^ 2 + 1)`. -/
lemma exists_balanced_zpow {r b c Bsq : ℝ} (hr : 1 < r) (hb : 0 < b) (hc : 0 < c)
    (hprod : b * c ≤ Bsq) :
    ∃ k : ℤ, (r ^ (2 * k) * b) ^ 2 ≤ r ^ 2 * Bsq ∧ (r ^ (-(2 * k)) * c) ^ 2 ≤ r ^ 2 * Bsq := by
  have hr_pos : 0 < r := by linarith
  have hlog_pos : 0 < Real.log r := Real.log_pos hr
  have h4pos : 0 < 4 * Real.log r := by linarith
  set k : ℤ := ⌊Real.log (r ^ 2 * c / b) / (4 * Real.log r)⌋
  refine ⟨k, ?_, ?_⟩
  · have hk_le : (k : ℝ) ≤ Real.log (r ^ 2 * c / b) / (4 * Real.log r) := Int.floor_le _
    have hmul_le : (4 * (k : ℝ)) * Real.log r ≤ Real.log (r ^ 2 * c / b) := by
      have := (le_div_iff₀ h4pos).mp hk_le
      linarith
    have hexp_eq : Real.exp ((4 * (k : ℝ)) * Real.log r) = r ^ (4 * k) := by
      rw [show (4 * (k : ℝ)) * Real.log r = Real.log r * ((4 * k : ℤ) : ℝ) by push_cast; ring,
        ← Real.rpow_def_of_pos hr_pos, Real.rpow_intCast]
    have hbal_hi : r ^ (4 * k) ≤ r ^ 2 * c / b := by
      rw [← hexp_eq, ← Real.exp_log (show 0 < r ^ 2 * c / b by positivity)]
      exact Real.exp_le_exp.mpr hmul_le
    have hpow : (r ^ (2 * k)) ^ 2 = r ^ (4 * k) := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
    have hstep : r ^ (4 * k) * b ^ 2 ≤ r ^ 2 * (b * c) := by
      have h := mul_le_mul_of_nonneg_right hbal_hi (sq_nonneg b)
      have heq : (r ^ 2 * c / b) * b ^ 2 = r ^ 2 * (b * c) := by
        field_simp [ne_of_gt hb]
      rwa [heq] at h
    calc
      (r ^ (2 * k) * b) ^ 2 = r ^ (4 * k) * b ^ 2 := by rw [mul_pow, hpow]
      _ ≤ r ^ 2 * (b * c) := hstep
      _ ≤ r ^ 2 * Bsq := by nlinarith
  · have hk_gt : Real.log (r ^ 2 * c / b) / (4 * Real.log r) < (k : ℝ) + 1 := by
      have := Int.sub_one_lt_floor (Real.log (r ^ 2 * c / b) / (4 * Real.log r))
      linarith
    have hmul_gt : Real.log (r ^ 2 * c / b) - 4 * Real.log r < (4 * (k : ℝ)) * Real.log r := by
      have := (div_lt_iff₀ h4pos).mp hk_gt
      linarith
    have hexp_eq : Real.exp ((4 * (k : ℝ)) * Real.log r) = r ^ (4 * k) := by
      rw [show (4 * (k : ℝ)) * Real.log r = Real.log r * ((4 * k : ℤ) : ℝ) by push_cast; ring,
        ← Real.rpow_def_of_pos hr_pos, Real.rpow_intCast]
    have hlog_lo : Real.log (c / (r ^ 2 * b)) = Real.log (r ^ 2 * c / b) - 4 * Real.log r := by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow]
      push_cast; ring
    have hbal_lo : c / (r ^ 2 * b) ≤ r ^ (4 * k) := by
      rw [← hexp_eq, ← Real.exp_log (show 0 < c / (r ^ 2 * b) by positivity), hlog_lo]
      exact (Real.exp_lt_exp.mpr hmul_gt).le
    have hpow : (r ^ (-(2 * k))) ^ 2 = (r ^ (4 * k))⁻¹ := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_neg]; congr 1; omega
    have hinv_le : (r ^ (4 * k))⁻¹ ≤ r ^ 2 * b / c := by
      have h := inv_anti₀ (by positivity) hbal_lo
      rwa [inv_div] at h
    have hstep : (r ^ (4 * k))⁻¹ * c ^ 2 ≤ r ^ 2 * (b * c) := by
      have h := mul_le_mul_of_nonneg_right hinv_le (sq_nonneg c)
      have heq : (r ^ 2 * b / c) * c ^ 2 = r ^ 2 * (b * c) := by
        field_simp [ne_of_gt hc]
      rwa [heq] at h
    calc
      (r ^ (-(2 * k)) * c) ^ 2 = (r ^ (4 * k))⁻¹ * c ^ 2 := by rw [mul_pow, hpow]
      _ ≤ r ^ 2 * (b * c) := hstep
      _ ≤ r ^ 2 * Bsq := by nlinarith

/-- Off-diagonal norm bound from a pairwise sub-2 trace condition against a fixed balanced
matrix with off-diagonal entries bounded below by `δ > 0` and above by `B`. -/
lemma offdiag_bound_of_cross_trace {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ} {M δ B : ℝ}
    (hδ : 0 < δ)
    (ha₁ : ‖a₁‖ ≤ M) (hd₁ : ‖d₁‖ ≤ M) (ha₂ : ‖a₂‖ ≤ M) (hd₂ : ‖d₂‖ ≤ M)
    (hb₁_lo : δ ≤ ‖b₁‖) (hc₁_lo : δ ≤ ‖c₁‖)
    (hb₁_hi : ‖b₁‖ ≤ B) (hc₁_hi : ‖c₁‖ ≤ B)
    (hbc₂ : ‖b₂ * c₂‖ ≤ M ^ 2 + 1)
    (htr : ‖a₁ * d₂ + d₁ * a₂ - (b₁ * c₂ + c₁ * b₂)‖ < 2) :
    ‖b₂‖ ≤ max 1 ((B * (M ^ 2 + 1) + 2 * M ^ 2 + 2) / δ) ∧
    ‖c₂‖ ≤ max 1 ((B * (M ^ 2 + 1) + 2 * M ^ 2 + 2) / δ) := by
  have hcross : ‖b₁ * c₂ + c₁ * b₂‖ ≤ 2 * M ^ 2 + 2 := by
    have heq : b₁ * c₂ + c₁ * b₂ =
        (a₁ * d₂ + d₁ * a₂) - (a₁ * d₂ + d₁ * a₂ - (b₁ * c₂ + c₁ * b₂)) := by ring
    have hsub := norm_sub_le (a₁ * d₂ + d₁ * a₂) (a₁ * d₂ + d₁ * a₂ - (b₁ * c₂ + c₁ * b₂))
    rw [← heq] at hsub
    have hadd := norm_add_le (a₁ * d₂) (d₁ * a₂)
    rw [norm_mul, norm_mul] at hadd
    nlinarith [norm_nonneg a₁, norm_nonneg d₁, norm_nonneg a₂, norm_nonneg d₂]
  have hbc2_prod : ‖b₂‖ * ‖c₂‖ ≤ M ^ 2 + 1 := by rwa [← norm_mul]
  constructor
  · by_cases h1 : ‖b₂‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    push Not at h1
    have hc2_le : ‖c₂‖ ≤ M ^ 2 + 1 := by nlinarith [norm_nonneg c₂]
    have hrev : ‖c₁‖ * ‖b₂‖ - ‖b₁‖ * ‖c₂‖ ≤ ‖b₁ * c₂ + c₁ * b₂‖ := by
      have h := norm_add_le (b₁ * c₂ + c₁ * b₂) (-(b₁ * c₂))
      have hsimp : (b₁ * c₂ + c₁ * b₂) + -(b₁ * c₂) = c₁ * b₂ := by ring
      rw [hsimp, norm_neg, norm_mul, norm_mul] at h
      linarith
    have hδb : δ * ‖b₂‖ ≤ B * (M ^ 2 + 1) + 2 * M ^ 2 + 2 := by
      nlinarith [norm_nonneg b₂, norm_nonneg c₂]
    exact ((le_div_iff₀' hδ).mpr hδb).trans (le_max_right _ _)
  · by_cases h1 : ‖c₂‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    push Not at h1
    have hb2_le : ‖b₂‖ ≤ M ^ 2 + 1 := by nlinarith [norm_nonneg b₂]
    have hrev : ‖b₁‖ * ‖c₂‖ - ‖c₁‖ * ‖b₂‖ ≤ ‖b₁ * c₂ + c₁ * b₂‖ := by
      have h := norm_add_le (b₁ * c₂ + c₁ * b₂) (-(c₁ * b₂))
      have hsimp : (b₁ * c₂ + c₁ * b₂) + -(c₁ * b₂) = b₁ * c₂ := by ring
      rw [hsimp, norm_neg, norm_mul, norm_mul] at h
      linarith
    have hδc : δ * ‖c₂‖ ≤ B * (M ^ 2 + 1) + 2 * M ^ 2 + 2 := by
      nlinarith [norm_nonneg b₂, norm_nonneg c₂]
    exact ((le_div_iff₀' hδ).mpr hδc).trans (le_max_right _ _)

/-! ### Uniform clique bound for a fixed loxodromic representative `γ` -/

/-- For a fixed nontrivial `γ ∈ G` in a discrete purely loxodromic subgroup `G ≤ SL₂(ℂ)`, every
finite sub-2 trace clique `S ⊆ G` containing `1` and `γ` has cardinality bounded by a constant
depending only on `G` and `γ`. -/
lemma exists_card_bound_of_fixed_loxodromic
    (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hdisc : IsDiscreteSL2C G)
    (hlox : IsPurelyLoxodromic G)
    (γ : G) (hγ_ne : γ ≠ 1) :
    ∃ N : ℕ, ∀ S : Finset G, IsSubTwoTraceClique G S → (1 : G) ∈ S → γ ∈ S → S.card ≤ N := by
  classical
  obtain ⟨lam, P, Pinv, hlam_gt, hPPinv, hPinvP, hγ_diag⟩ :=
    exists_diag_of_loxodromic γ.1 (hlox γ hγ_ne)
  have hlam_pos : 0 < ‖lam‖ := by linarith
  have hlam_ne0 : lam ≠ 0 := norm_pos_iff.mp hlam_pos
  have hlam_sub_pos : 0 < ‖lam - lam⁻¹‖ := by
    apply norm_pos_iff.mpr
    intro h0
    have heq : lam = lam⁻¹ := sub_eq_zero.mp h0
    have h1 : ‖lam‖ = ‖lam⁻¹‖ := congrArg norm heq
    rw [norm_inv] at h1
    have hsq : ‖lam‖ * ‖lam‖ = 1 := by
      have := mul_inv_cancel₀ (ne_of_gt hlam_pos)
      rwa [← h1] at this
    nlinarith
  let conjP : G → Matrix (Fin 2) (Fin 2) ℂ := fun u ↦ Pinv * u.1.1 * P
  have hconjP_γ : conjP γ = !![lam, 0; 0, lam⁻¹] := hγ_diag
  have hconjP_mul : ∀ u v : G, conjP (u * v) = conjP u * conjP v := fun u v ↦ by
    change Pinv * (u.1.1 * v.1.1) * P = (Pinv * u.1.1 * P) * (Pinv * v.1.1 * P)
    calc
      Pinv * (u.1.1 * v.1.1) * P
          = Pinv * u.1.1 * 1 * v.1.1 * P := by simp [Matrix.mul_assoc]
      _ = Pinv * u.1.1 * (P * Pinv) * v.1.1 * P := by rw [hPPinv]
      _ = (Pinv * u.1.1 * P) * (Pinv * v.1.1 * P) := by simp [Matrix.mul_assoc]
  have hconjP_one : conjP 1 = 1 := by
    change Pinv * (1 : Matrix (Fin 2) (Fin 2) ℂ) * P = 1
    rw [Matrix.mul_one, hPinvP]
  have hconjP_det : ∀ u : G, (conjP u).det = 1 := fun u ↦ by
    have hdetP : Pinv.det * P.det = 1 := by
      rw [← Matrix.det_mul, hPinvP, Matrix.det_one]
    calc
      (conjP u).det = Pinv.det * u.1.1.det * P.det := by simp [conjP, Matrix.det_mul]
      _ = Pinv.det * 1 * P.det := by rw [u.1.2]
      _ = 1 := by rw [mul_one, hdetP]
  have hconjP_tr : ∀ u : G, Matrix.trace (conjP u) = Matrix.trace u.1.1 := fun u ↦ by
    calc
      Matrix.trace (Pinv * u.1.1 * P) = Matrix.trace (P * (Pinv * u.1.1)) :=
        Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((P * Pinv) * u.1.1) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace u.1.1 := by rw [hPPinv, Matrix.one_mul]
  have hconjP_inv : ∀ u : G, conjP u⁻¹ = (conjP u).adjugate := fun u ↦ by
    have hmul : conjP u * conjP u⁻¹ = 1 := by rw [← hconjP_mul, mul_inv_cancel, hconjP_one]
    have hadj : (conjP u).adjugate * conjP u = 1 := by
      rw [Matrix.adjugate_mul, hconjP_det u, one_smul]
    calc
      conjP u⁻¹ = 1 * conjP u⁻¹ := (Matrix.one_mul _).symm
      _ = ((conjP u).adjugate * conjP u) * conjP u⁻¹ := by rw [hadj]
      _ = (conjP u).adjugate * (conjP u * conjP u⁻¹) := Matrix.mul_assoc _ _ _
      _ = (conjP u).adjugate := by rw [hmul, Matrix.mul_one]
  have hconjP_pow_γ : ∀ n : ℕ, conjP (γ ^ n) = !![lam ^ n, 0; 0, (lam⁻¹) ^ n] := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, hconjP_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ, hconjP_mul, ih, hconjP_γ]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
  have hconjP_zpow_γ : ∀ k : ℤ, conjP (γ ^ k) = !![lam ^ k, 0; 0, lam ^ (-k)] := by
    intro k
    cases k with
    | ofNat n =>
      simpa [zpow_neg, inv_pow] using hconjP_pow_γ n
    | negSucc n =>
      have h1 : γ ^ Int.negSucc n = (γ ^ (n + 1))⁻¹ := zpow_negSucc γ n
      rw [h1, hconjP_inv, hconjP_pow_γ (n + 1)]
      ext i j; fin_cases i <;> fin_cases j
      · simp [Matrix.adjugate_fin_two, zpow_negSucc, inv_pow]
      · simp [Matrix.adjugate_fin_two]
      · simp [Matrix.adjugate_fin_two]
      · simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_one, Matrix.cons_val_fin_one, zpow_negSucc, Int.neg_negSucc,
          Nat.cast_add, Nat.cast_one]
        exact_mod_cast (zpow_natCast lam (n + 1)).symm
  have hconjP_conj_γ : ∀ (k : ℤ) (u : G),
      conjP (γ ^ k * u * γ ^ (-k)) =
        !![conjP u 0 0, lam ^ (2 * k) * conjP u 0 1;
           lam ^ (-(2 * k)) * conjP u 1 0, conjP u 1 1] := by
    intro k u
    rw [hconjP_mul, hconjP_mul, hconjP_zpow_γ k, hconjP_zpow_γ (-k)]
    ext i j; fin_cases i <;> fin_cases j
    · calc
        (!![lam ^ k, 0; 0, lam ^ (-k)] * conjP u * !![lam ^ (-k), 0; 0, lam ^ (- -k)]) 0 0
            = lam ^ k * conjP u 0 0 * (lam ^ k)⁻¹ := by
                simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        _ = (lam ^ k * (lam ^ k)⁻¹) * conjP u 0 0 := by ring
        _ = conjP u 0 0 := by rw [mul_inv_cancel₀ (zpow_ne_zero k hlam_ne0), one_mul]
    · calc
        (!![lam ^ k, 0; 0, lam ^ (-k)] * conjP u * !![lam ^ (-k), 0; 0, lam ^ (- -k)]) 0 1
            = lam ^ k * conjP u 0 1 * lam ^ k := by
                simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        _ = (lam ^ k * lam ^ k) * conjP u 0 1 := by ring
        _ = lam ^ (2 * k) * conjP u 0 1 := by rw [← zpow_add₀ hlam_ne0, ← two_mul]
    · calc
        (!![lam ^ k, 0; 0, lam ^ (-k)] * conjP u * !![lam ^ (-k), 0; 0, lam ^ (- -k)]) 1 0
            = (lam ^ k)⁻¹ * conjP u 1 0 * (lam ^ k)⁻¹ := by
                simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        _ = ((lam ^ k)⁻¹ * (lam ^ k)⁻¹) * conjP u 1 0 := by ring
        _ = lam ^ (-(2 * k)) * conjP u 1 0 := by
              rw [← zpow_neg, ← zpow_add₀ hlam_ne0]; congr 2; omega
    · calc
        (!![lam ^ k, 0; 0, lam ^ (-k)] * conjP u * !![lam ^ (-k), 0; 0, lam ^ (- -k)]) 1 1
            = (lam ^ k)⁻¹ * conjP u 1 1 * lam ^ k := by
                simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        _ = ((lam ^ k)⁻¹ * lam ^ k) * conjP u 1 1 := by ring
        _ = conjP u 1 1 := by rw [inv_mul_cancel₀ (zpow_ne_zero k hlam_ne0), one_mul]
  let C_P : ℝ := frobNormSqMat P * frobNormSqMat Pinv
  have hCP_nonneg : 0 ≤ C_P := mul_nonneg (frobNormSqMat_nonneg P) (frobNormSqMat_nonneg Pinv)
  have hfrob_le : ∀ u : G, frobNormSq u.1 ≤ C_P * frobNormSqMat (conjP u) := by
    intro u
    have hu : u.1.1 = P * conjP u * Pinv := by
      simp only [conjP]
      calc
        u.1.1 = 1 * u.1.1 * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (P * Pinv) * u.1.1 * (P * Pinv) := by rw [hPPinv]
        _ = P * (Pinv * u.1.1 * P) * Pinv := by simp [Matrix.mul_assoc]
    rw [frobNormSq_eq_mat, hu]
    have h1 := frobNormSqMat_mul_le (P * conjP u) Pinv
    have h2 := frobNormSqMat_mul_le P (conjP u)
    have h3 : frobNormSqMat (P * conjP u) * frobNormSqMat Pinv ≤
        (frobNormSqMat P * frobNormSqMat (conjP u)) * frobNormSqMat Pinv :=
      mul_le_mul_of_nonneg_right h2 (frobNormSqMat_nonneg Pinv)
    linarith
  let M : ℝ := 2 * (‖lam‖ + 1) / ‖lam - lam⁻¹‖
  have hdiag_bound : ∀ v : G, ‖Matrix.trace v.1.1‖ < 2 → ‖Matrix.trace (v * γ⁻¹ : G).1.1‖ < 2 →
      ‖conjP v 0 0‖ ≤ M ∧ ‖conjP v 1 1‖ ≤ M ∧ ‖conjP v 0 1 * conjP v 1 0‖ ≤ M ^ 2 + 1 := by
    intro v hv1 hv2
    set a := conjP v 0 0
    set b := conjP v 0 1
    set c := conjP v 1 0
    set d := conjP v 1 1
    have htr1 : a + d = Matrix.trace v.1.1 := by
      rw [← hconjP_tr v]; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, a, d]
    have htr2 : lam⁻¹ * a + lam * d = Matrix.trace (v * γ⁻¹ : G).1.1 := by
      rw [← hconjP_tr (v * γ⁻¹), hconjP_mul, hconjP_inv, hconjP_γ]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.adjugate_fin_two, Fin.sum_univ_two,
        a, d]
      ring
    have ha_le : ‖a‖ ≤ M := by
      have helim : (lam - lam⁻¹) * a = lam * (a + d) - (lam⁻¹ * a + lam * d) := by ring
      have hnorm : ‖lam - lam⁻¹‖ * ‖a‖ ≤ ‖lam‖ * ‖a + d‖ + ‖lam⁻¹ * a + lam * d‖ := by
        calc
          ‖lam - lam⁻¹‖ * ‖a‖ = ‖(lam - lam⁻¹) * a‖ := (norm_mul _ _).symm
          _ = ‖lam * (a + d) - (lam⁻¹ * a + lam * d)‖ := by rw [helim]
          _ ≤ ‖lam * (a + d)‖ + ‖lam⁻¹ * a + lam * d‖ := norm_sub_le _ _
          _ = ‖lam‖ * ‖a + d‖ + ‖lam⁻¹ * a + lam * d‖ := by rw [norm_mul]
      rw [htr1, htr2] at hnorm
      have hbound : ‖lam - lam⁻¹‖ * ‖a‖ ≤ 2 * (‖lam‖ + 1) := by nlinarith
      exact (le_div_iff₀' hlam_sub_pos).mpr hbound
    have hd_le : ‖d‖ ≤ M := by
      have helim : (lam - lam⁻¹) * d = (lam⁻¹ * a + lam * d) - lam⁻¹ * (a + d) := by ring
      have hnorm : ‖lam - lam⁻¹‖ * ‖d‖ ≤ ‖lam⁻¹ * a + lam * d‖ + ‖lam⁻¹‖ * ‖a + d‖ := by
        calc
          ‖lam - lam⁻¹‖ * ‖d‖ = ‖(lam - lam⁻¹) * d‖ := (norm_mul _ _).symm
          _ = ‖(lam⁻¹ * a + lam * d) - lam⁻¹ * (a + d)‖ := by rw [helim]
          _ ≤ ‖lam⁻¹ * a + lam * d‖ + ‖lam⁻¹ * (a + d)‖ := norm_sub_le _ _
          _ = ‖lam⁻¹ * a + lam * d‖ + ‖lam⁻¹‖ * ‖a + d‖ := by rw [norm_mul]
      rw [htr1, htr2, norm_inv] at hnorm
      have hinv_le : ‖lam‖⁻¹ ≤ ‖lam‖ := by
        have h1 : ‖lam‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam_gt.le
        linarith
      have hbound : ‖lam - lam⁻¹‖ * ‖d‖ ≤ 2 * (‖lam‖ + 1) := by
        nlinarith [norm_nonneg (Matrix.trace v.1.1)]
      exact (le_div_iff₀' hlam_sub_pos).mpr hbound
    have hbc_le : ‖b * c‖ ≤ M ^ 2 + 1 := by
      have hdet_v : a * d - b * c = 1 := by
        have := hconjP_det v; rwa [Matrix.det_fin_two] at this
      have hbc_eq : b * c = a * d - 1 := by linear_combination -hdet_v
      calc
        ‖b * c‖ = ‖a * d - 1‖ := by rw [hbc_eq]
        _ ≤ ‖a * d‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖a‖ * ‖d‖ + 1 := by rw [norm_mul, norm_one]
        _ ≤ M * M + 1 := by nlinarith [norm_nonneg a, norm_nonneg d]
        _ = M ^ 2 + 1 := by ring
    exact ⟨ha_le, hd_le, hbc_le⟩
  have hbc_zero_diag : ∀ v : G, conjP v 0 1 * conjP v 1 0 = 0 →
      conjP v 0 1 = 0 ∧ conjP v 1 0 = 0 := by
    intro v hbc
    set a := conjP v 0 0
    set b := conjP v 0 1
    set c := conjP v 1 0
    set d := conjP v 1 1
    have hdet_v : a * d - b * c = 1 := by
      have := hconjP_det v; rwa [Matrix.det_fin_two] at this
    have had : a * d = 1 := by linear_combination hdet_v + hbc
    have ha_ne0 : a ≠ 0 := by intro h0; rw [h0, zero_mul] at had; exact zero_ne_one had
    have hd_ne0 : d ≠ 0 := by intro h0; rw [h0, mul_zero] at had; exact zero_ne_one had
    have hlam2_ne1 : lam ^ 2 ≠ 1 := by
      intro h1
      have : ‖lam ^ 2‖ = 1 := by rw [h1, norm_one]
      rw [norm_pow] at this
      nlinarith
    set comm : G := γ * v * γ⁻¹ * v⁻¹
    have hcomm_conj : conjP comm =
        conjP (γ ^ (1 : ℤ) * v * γ ^ (-(1 : ℤ))) * (conjP v).adjugate := by
      have heq : comm = (γ ^ (1 : ℤ) * v * γ ^ (-(1 : ℤ))) * v⁻¹ := by simp [comm]
      rw [heq, hconjP_mul, hconjP_inv]
    rcases mul_eq_zero.mp hbc with hb0 | hc0
    · refine ⟨hb0, ?_⟩
      by_contra hc_ne
      have hcomm_mat : conjP comm = !![1, 0; d * c * (lam ^ (-(2 : ℤ)) - 1), 1] := by
        rw [hcomm_conj, hconjP_conj_γ 1 v]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, b, c, d, hb0]
        · linear_combination had
        · ring
        · linear_combination had
      have hcomm_ne1 : comm ≠ 1 := by
        intro h1
        have heq := congrFun (congrFun (hcomm_mat.symm.trans (by rw [h1, hconjP_one])) 1) 0
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at heq
        have hlam_m2 : lam ^ (-(2 : ℤ)) - 1 ≠ 0 := by
          intro h0
          have hinv2 : lam ^ (-(2 : ℤ)) = 1 := sub_eq_zero.mp h0
          rw [zpow_neg, zpow_two, inv_eq_one] at hinv2
          exact hlam2_ne1 (by simpa [sq] using hinv2)
        exact mul_ne_zero (mul_ne_zero hd_ne0 hc_ne) hlam_m2 heq
      have htr2 : Matrix.trace comm.1.1 = 2 := by
        rw [← hconjP_tr comm, hcomm_mat]
        simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
      exact hlox comm hcomm_ne1 (by rw [htr2]; norm_num)
    · refine ⟨?_, hc0⟩
      by_contra hb_ne
      have hcomm_mat : conjP comm = !![1, a * b * (lam ^ (2 : ℤ) - 1); 0, 1] := by
        rw [hcomm_conj, hconjP_conj_γ 1 v]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, a, b, c, hc0]
        · linear_combination had
        · ring
        · linear_combination had
      have hcomm_ne1 : comm ≠ 1 := by
        intro h1
        have heq := congrFun (congrFun (hcomm_mat.symm.trans (by rw [h1, hconjP_one])) 0) 1
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at heq
        have hlam_p2 : lam ^ (2 : ℤ) - 1 ≠ 0 := by
          intro h0
          exact hlam2_ne1 (by simpa [zpow_two, sq] using sub_eq_zero.mp h0)
        exact mul_ne_zero (mul_ne_zero ha_ne0 hb_ne) hlam_p2 heq
      have htr2 : Matrix.trace comm.1.1 = 2 := by
        rw [← hconjP_tr comm, hcomm_mat]
        simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
      exact hlox comm hcomm_ne1 (by rw [htr2]; norm_num)
  -- Fixed Frobenius ball `F₁` capturing a balanced off-diagonal element `v₁'`.
  let R₁ : ℝ := C_P * (2 * M ^ 2 + 2 * ‖lam‖ ^ 2 * (M ^ 2 + 1))
  let F₁ : Finset G := (hdisc R₁).toFinset
  let F₁_off : Finset G := F₁.filter fun u ↦ conjP u 0 1 ≠ 0 ∧ conjP u 1 0 ≠ 0
  let R_base : ℝ := max (frobNormSq (1 : G).1) (max (frobNormSq γ.1)
    (max R₁ (C_P * (2 * M ^ 2))))
  let R₂ : ℝ :=
    if hne : F₁_off.Nonempty then
      let δ : ℝ := (F₁_off.image fun u ↦ min ‖conjP u 0 1‖ ‖conjP u 1 0‖).min' (hne.image _)
      let B : ℝ := (F₁_off.image fun u ↦ max ‖conjP u 0 1‖ ‖conjP u 1 0‖).max' (hne.image _)
      let K : ℝ := max 1 ((B * (M ^ 2 + 1) + 2 * M ^ 2 + 2) / δ)
      max R_base (C_P * (2 * M ^ 2 + 2 * K ^ 2))
    else R_base
  let F₂ : Finset G := (hdisc R₂).toFinset
  refine ⟨F₂.card, fun S hS h1S hγS ↦ ?_⟩
  have card_le_of_conj : ∀ k : ℤ,
      (∀ v ∈ S, frobNormSq (γ ^ k * v * γ ^ (-k) : G).1 ≤ R₂) → S.card ≤ F₂.card := by
    intro k hk
    let f : G → G := fun v ↦ γ ^ k * v * γ ^ (-k)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro v hv
      exact Finset.mem_coe.mpr ((Set.Finite.mem_toFinset (hdisc R₂)).mpr (hk v hv))
    · intro u _ v _ heq
      dsimp only [f] at heq
      exact mul_left_cancel (mul_right_cancel heq)
  have hR_base_le : R_base ≤ R₂ := by
    simp only [R₂]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have h1_le_R2 : frobNormSq (1 : G).1 ≤ R₂ := (le_max_left _ _).trans hR_base_le
  have hγ_le_R2 : frobNormSq γ.1 ≤ R₂ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hR_base_le
  have hR1_le_R2 : R₁ ≤ R₂ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hR_base_le
  have hdiag_le_R2 : C_P * (2 * M ^ 2) ≤ R₂ :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hR_base_le
  by_cases hoff : ∃ v₁ ∈ S, v₁ ≠ 1 ∧ v₁ ≠ γ ∧ conjP v₁ 0 1 ≠ 0 ∧ conjP v₁ 1 0 ≠ 0
  · obtain ⟨v₁, hv₁S, hv₁_ne1, hv₁_neγ, hb₁_ne, hc₁_ne⟩ := hoff
    have htr_v1 : ‖Matrix.trace v₁.1.1‖ < 2 := by
      simpa using hS v₁ hv₁S 1 h1S hv₁_ne1
    have htr_v1γ : ‖Matrix.trace (v₁ * γ⁻¹ : G).1.1‖ < 2 := hS v₁ hv₁S γ hγS hv₁_neγ
    obtain ⟨ha₁_le, hd₁_le, hbc₁_le⟩ := hdiag_bound v₁ htr_v1 htr_v1γ
    have hbc1_prod : ‖conjP v₁ 0 1‖ * ‖conjP v₁ 1 0‖ ≤ M ^ 2 + 1 := by rwa [← norm_mul]
    obtain ⟨k, hb1'_sq_raw, hc1'_sq_raw⟩ :=
      exists_balanced_zpow hlam_gt (norm_pos_iff.mpr hb₁_ne) (norm_pos_iff.mpr hc₁_ne) hbc1_prod
    set v₁' : G := γ ^ k * v₁ * γ ^ (-k)
    have hv1'_mat := hconjP_conj_γ k v₁
    have ha1'_norm : ‖conjP v₁' 0 0‖ ≤ M := by rw [hv1'_mat]; simpa using ha₁_le
    have hd1'_norm : ‖conjP v₁' 1 1‖ ≤ M := by rw [hv1'_mat]; simpa using hd₁_le
    have hb1'_sq : ‖conjP v₁' 0 1‖ ^ 2 ≤ ‖lam‖ ^ 2 * (M ^ 2 + 1) := by
      have h : ‖conjP v₁' 0 1‖ = ‖lam‖ ^ (2 * k) * ‖conjP v₁ 0 1‖ := by
        rw [hv1'_mat]; simp [norm_zpow]
      rwa [h]
    have hc1'_sq : ‖conjP v₁' 1 0‖ ^ 2 ≤ ‖lam‖ ^ 2 * (M ^ 2 + 1) := by
      have h : ‖conjP v₁' 1 0‖ = ‖lam‖ ^ (-(2 * k)) * ‖conjP v₁ 1 0‖ := by
        rw [hv1'_mat]; simp [norm_zpow]
      rwa [h]
    have hv1'_frob : frobNormSq v₁'.1 ≤ R₁ := by
      have hmat : frobNormSqMat (conjP v₁') ≤ 2 * M ^ 2 + 2 * (‖lam‖ ^ 2 * (M ^ 2 + 1)) :=
        frobNormSqMat_le_of_sq_bounds (conjP v₁') ha1'_norm hb1'_sq hc1'_sq hd1'_norm
      have hmat' : frobNormSqMat (conjP v₁') ≤ 2 * M ^ 2 + 2 * ‖lam‖ ^ 2 * (M ^ 2 + 1) := by
        linarith
      exact (hfrob_le v₁').trans (mul_le_mul_of_nonneg_left hmat' hCP_nonneg)
    have hv1'_mem_off : v₁' ∈ F₁_off := by
      refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset (hdisc R₁)).mpr hv1'_frob, ?_, ?_⟩
      · rw [hv1'_mat]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
        exact mul_ne_zero (zpow_ne_zero _ hlam_ne0) hb₁_ne
      · rw [hv1'_mat]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
        exact mul_ne_zero (zpow_ne_zero _ hlam_ne0) hc₁_ne
    have hF1_off_ne : F₁_off.Nonempty := ⟨v₁', hv1'_mem_off⟩
    let δ : ℝ := (F₁_off.image fun u ↦ min ‖conjP u 0 1‖ ‖conjP u 1 0‖).min' (hF1_off_ne.image _)
    let B : ℝ := (F₁_off.image fun u ↦ max ‖conjP u 0 1‖ ‖conjP u 1 0‖).max' (hF1_off_ne.image _)
    let K : ℝ := max 1 ((B * (M ^ 2 + 1) + 2 * M ^ 2 + 2) / δ)
    have hR₂_eq : R₂ = max R_base (C_P * (2 * M ^ 2 + 2 * K ^ 2)) := by
      simp only [R₂, dite_eq_left hF1_off_ne, δ, B, K]
    have hδ_pos : 0 < δ := by
      have hmem := Finset.min'_mem (F₁_off.image fun u ↦ min ‖conjP u 0 1‖ ‖conjP u 1 0‖)
        (hF1_off_ne.image _)
      obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp hmem
      have hu' := (Finset.mem_filter.mp hu).2
      change 0 < (F₁_off.image fun u ↦ min ‖conjP u 0 1‖ ‖conjP u 1 0‖).min' (hF1_off_ne.image _)
      rw [← hu_eq]
      exact lt_min (norm_pos_iff.mpr hu'.1) (norm_pos_iff.mpr hu'.2)
    have hδ_le_b1' : δ ≤ ‖conjP v₁' 0 1‖ :=
      (Finset.min'_le (F₁_off.image fun u ↦ min ‖conjP u 0 1‖ ‖conjP u 1 0‖) _
        (Finset.mem_image_of_mem _ hv1'_mem_off)).trans (min_le_left _ _)
    have hδ_le_c1' : δ ≤ ‖conjP v₁' 1 0‖ :=
      (Finset.min'_le (F₁_off.image fun u ↦ min ‖conjP u 0 1‖ ‖conjP u 1 0‖) _
        (Finset.mem_image_of_mem _ hv1'_mem_off)).trans (min_le_right _ _)
    have hb1'_le_B : ‖conjP v₁' 0 1‖ ≤ B :=
      (le_max_left _ _).trans (Finset.le_max' (F₁_off.image fun u ↦ max ‖conjP u 0 1‖ ‖conjP u 1 0‖)
        _ (Finset.mem_image_of_mem _ hv1'_mem_off))
    have hc1'_le_B : ‖conjP v₁' 1 0‖ ≤ B :=
      (le_max_right _ _).trans
        (Finset.le_max' (F₁_off.image fun u ↦ max ‖conjP u 0 1‖ ‖conjP u 1 0‖)
          _ (Finset.mem_image_of_mem _ hv1'_mem_off))
    apply card_le_of_conj k
    intro v hvS
    by_cases hv1_eq : v = 1
    · rw [hv1_eq]
      have : (γ ^ k * (1 : G) * γ ^ (-k)) = 1 := by group
      rw [this]; exact h1_le_R2
    by_cases hvγ_eq : v = γ
    · rw [hvγ_eq]
      have : (γ ^ k * γ * γ ^ (-k)) = γ := by group
      rw [this]; exact hγ_le_R2
    by_cases hvv1 : v = v₁
    · rw [hvv1]
      exact hv1'_frob.trans hR1_le_R2
    set v₂' : G := γ ^ k * v * γ ^ (-k)
    have htr_conj : ∀ x : G, Matrix.trace (γ ^ k * x * γ ^ (-k) : G).1.1 = Matrix.trace x.1.1 := by
      intro x
      rw [← hconjP_tr (γ ^ k * x * γ ^ (-k)), hconjP_conj_γ k x, ← hconjP_tr x]
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hv2'_tr1 : ‖Matrix.trace v₂'.1.1‖ < 2 := by
      rw [htr_conj v]; simpa using hS v hvS 1 h1S hv1_eq
    have hv2'_trγ : ‖Matrix.trace (v₂' * γ⁻¹ : G).1.1‖ < 2 := by
      have heq : v₂' * γ⁻¹ = γ ^ k * (v * γ⁻¹) * γ ^ (-k) := by simp [v₂']; group
      rw [heq, htr_conj (v * γ⁻¹)]
      exact hS v hvS γ hγS hvγ_eq
    have hv12_tr : ‖Matrix.trace (v₁' * v₂'⁻¹ : G).1.1‖ < 2 := by
      have heq : v₁' * v₂'⁻¹ = γ ^ k * (v₁ * v⁻¹) * γ ^ (-k) := by simp [v₁', v₂']; group
      rw [heq, htr_conj (v₁ * v⁻¹)]
      exact hS v₁ hv₁S v hvS (Ne.symm hvv1)
    obtain ⟨ha₂_le, hd₂_le, hbc₂_le⟩ := hdiag_bound v₂' hv2'_tr1 hv2'_trγ
    have htr_exp : Matrix.trace (v₁' * v₂'⁻¹ : G).1.1 =
        conjP v₁' 0 0 * conjP v₂' 1 1 + conjP v₁' 1 1 * conjP v₂' 0 0 -
          (conjP v₁' 0 1 * conjP v₂' 1 0 + conjP v₁' 1 0 * conjP v₂' 0 1) := by
      rw [← hconjP_tr (v₁' * v₂'⁻¹), hconjP_mul, hconjP_inv]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.adjugate_fin_two, Fin.sum_univ_two]
      ring
    rw [htr_exp] at hv12_tr
    obtain ⟨hb2_le_K, hc2_le_K⟩ := offdiag_bound_of_cross_trace hδ_pos ha1'_norm hd1'_norm
      ha₂_le hd₂_le hδ_le_b1' hδ_le_c1' hb1'_le_B hc1'_le_B hbc₂_le hv12_tr
    have hmat_le : frobNormSqMat (conjP v₂') ≤ 2 * M ^ 2 + 2 * K ^ 2 :=
      frobNormSqMat_le_of_entry_bounds (conjP v₂') ha₂_le hb2_le_K hc2_le_K hd₂_le
    have hK_le : C_P * (2 * M ^ 2 + 2 * K ^ 2) ≤ R₂ := by
      rw [hR₂_eq]; exact le_max_right _ _
    exact ((hfrob_le v₂').trans (mul_le_mul_of_nonneg_left hmat_le hCP_nonneg)).trans hK_le
  · push Not at hoff
    apply card_le_of_conj 0
    intro v hvS
    have hconj0 : γ ^ (0 : ℤ) * v * γ ^ (-(0 : ℤ)) = v := by simp
    rw [hconj0]
    by_cases hv1_eq : v = 1
    · rw [hv1_eq]; exact h1_le_R2
    by_cases hvγ_eq : v = γ
    · rw [hvγ_eq]; exact hγ_le_R2
    have hbc0 : conjP v 0 1 * conjP v 1 0 = 0 := by
      by_cases hb0 : conjP v 0 1 = 0
      · simp [hb0]
      · simp [hoff v hvS hv1_eq hvγ_eq hb0]
    obtain ⟨hb0, hc0⟩ := hbc_zero_diag v hbc0
    have htr1 : ‖Matrix.trace v.1.1‖ < 2 := by simpa using hS v hvS 1 h1S hv1_eq
    have htrγ : ‖Matrix.trace (v * γ⁻¹ : G).1.1‖ < 2 := hS v hvS γ hγS hvγ_eq
    obtain ⟨ha_le, hd_le, _⟩ := hdiag_bound v htr1 htrγ
    have hmat_le : frobNormSqMat (conjP v) ≤ 2 * M ^ 2 := by
      have h := frobNormSqMat_le_of_entry_bounds (conjP v) (M := M) (K := 0) ha_le
        (by rw [hb0, norm_zero]) (by rw [hc0, norm_zero]) hd_le
      simpa using h
    exact ((hfrob_le v).trans (mul_le_mul_of_nonneg_left hmat_le hCP_nonneg)).trans hdiag_le_R2

/-! ### Headline cocompact finiteness theorems -/

/-- **Cocompact trace-clique finiteness**: every discrete purely loxodromic subgroup `G ≤ SL₂(ℂ)`
with finitely many conjugacy classes of trace norm `< 2` has finite sub-2 trace-clique number. -/
theorem traceCliqueNumber_lt_top_of_cocompact
    (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hdisc : IsDiscreteSL2C G)
    (hlox : IsPurelyLoxodromic G)
    (hconj : HasFinitelyManyShortClasses G) :
    traceCliqueNumber G < ⊤ := by
  classical
  obtain ⟨C, hC⟩ := hconj
  let boundOf : G → ℕ := fun γ ↦
    if hγ : γ ≠ 1 then (exists_card_bound_of_fixed_loxodromic G hdisc hlox γ hγ).choose else 1
  let N : ℕ := max 1 (C.sup boundOf)
  have hle_N : traceCliqueNumber G ≤ (N : ℕ∞) := by
    refine sSup_le ?_
    rintro _ ⟨S, hS, rfl⟩
    suffices hcard : S.card ≤ N from Nat.cast_le.mpr hcard
    by_cases hle1 : S.card ≤ 1
    · exact hle1.trans (le_max_left _ _)
    push Not at hle1
    obtain ⟨u₀, hu₀, u₁, hu₁, hne01⟩ := Finset.one_lt_card.mp hle1
    have hshort : ‖Matrix.trace (u₁ * u₀⁻¹ : G).1.1‖ < 2 := hS u₁ hu₁ u₀ hu₀ (Ne.symm hne01)
    have hne_ratio : (u₁ * u₀⁻¹ : G) ≠ 1 := by
      intro h1; exact hne01 (mul_inv_eq_one.mp h1).symm
    obtain ⟨γ, hγC, x, hx_eq⟩ := hC (u₁ * u₀⁻¹) hne_ratio hshort
    have hγ_ne1 : γ ≠ 1 := by
      intro h1
      apply hne_ratio
      rw [hx_eq, h1]; group
    let f : G → G := fun u ↦ x⁻¹ * (u * u₀⁻¹) * x
    have hf_inj : Function.Injective f := fun a b h ↦ by
      dsimp only [f] at h
      exact mul_right_cancel (mul_left_cancel (mul_right_cancel h))
    let S' : Finset G := S.image f
    have hS'_card : S'.card = S.card := Finset.card_image_of_injective S hf_inj
    have h1_mem : (1 : G) ∈ S' := by
      refine Finset.mem_image.mpr ⟨u₀, hu₀, ?_⟩
      simp [f]
    have hγ_mem : γ ∈ S' := by
      refine Finset.mem_image.mpr ⟨u₁, hu₁, ?_⟩
      simp only [f, hx_eq]; group
    have hS'_clique : IsSubTwoTraceClique G S' := by
      intro a ha b hb hab
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
      have huv : u ≠ v := fun h ↦ hab (congrArg f h)
      have hconj_ratio : (f u * (f v)⁻¹ : G) = x⁻¹ * (u * v⁻¹) * x := by
        simp only [f]; group
      have htr_eq : Matrix.trace (f u * (f v)⁻¹ : G).1.1 = Matrix.trace (u * v⁻¹ : G).1.1 := by
        rw [hconj_ratio]
        change Matrix.trace ((x⁻¹).1.1 * (u * v⁻¹ : G).1.1 * x.1.1) = _
        calc
          Matrix.trace ((x⁻¹).1.1 * (u * v⁻¹ : G).1.1 * x.1.1)
              = Matrix.trace (x.1.1 * ((x⁻¹).1.1 * (u * v⁻¹ : G).1.1)) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace ((x.1.1 * (x⁻¹).1.1) * (u * v⁻¹ : G).1.1) := by rw [Matrix.mul_assoc]
          _ = Matrix.trace (u * v⁻¹ : G).1.1 := by
                have hxx : x.1.1 * (x⁻¹).1.1 = 1 := by
                  change x.1.1 * (x.1⁻¹).1 = 1
                  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_adjugate, x.1.2, one_smul]
                rw [hxx, Matrix.one_mul]
      rw [htr_eq]
      exact hS u hu v hv huv
    have hbound_spec := (exists_card_bound_of_fixed_loxodromic G hdisc hlox γ hγ_ne1).choose_spec
    have hcard_le : S'.card ≤ boundOf γ := by
      simpa only [boundOf, dite_eq_left hγ_ne1] using hbound_spec S' hS'_clique h1_mem hγ_mem
    rw [← hS'_card]
    exact hcard_le.trans ((Finset.le_sup (f := boundOf) hγC).trans (le_max_right _ _))
  exact lt_of_le_of_lt hle_N (WithTop.coe_lt_top N)

/-- **Direct capacity finiteness for closed hyperbolic 3-manifold groups**: every discrete purely
loxodromic subgroup `G ≤ SL₂(ℂ)` with finitely many conjugacy classes of trace norm `< 2` has
finite collision capacity (proved directly from `SL₂(ℂ)` matrix compactness, without virtual
diffuseness). -/
theorem collisionCapacity_lt_top_of_cocompact
    (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hdisc : IsDiscreteSL2C G)
    (hlox : IsPurelyLoxodromic G)
    (hconj : HasFinitelyManyShortClasses G) :
    Collision.collisionCapacity G < ⊤ := by
  have hneg : ∀ g : G, g.1.1 ≠ -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro g hg
    have hne1 : g ≠ 1 := by
      intro h1
      have hval : g.1.1 = 1 := by rw [h1]; rfl
      have h00 := congrFun (congrFun (hg.symm.trans hval) 0) 0
      norm_num at h00
    have htr : Matrix.trace g.1.1 = -2 := by
      rw [hg]; simp [Matrix.trace, Matrix.diag]
    exact hlox g hne1 (by rw [htr]; norm_num)
  exact lt_of_le_of_lt (collisionCapacity_le_traceCliqueNumber G hneg)
    (traceCliqueNumber_lt_top_of_cocompact G hdisc hlox hconj)

end KappaGeom.Proved
