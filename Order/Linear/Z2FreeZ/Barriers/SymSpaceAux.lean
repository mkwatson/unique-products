/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Linear.Z2FreeZ.Barriers.LatticeUtil
public import Order.Linear.Z2FreeZ.Barriers.Statement

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary lemmas for the `SL₃(ℝ)/SO(3)` symmetric space barrier (Theorem 7)

Provides Euclidean norm and `SO(3)` frame completions, uniform boundedness of powers of `2 × 2`
real matrices with spectral radius `≤ 1` and simple unit eigenvalues, the Busemann-to-Dirichlet
asymptotic `eventually_symDistSq_lt_of_busemann_neg`, and the `Δ'` Busemann divergence lemmas.
-/

@[expose] public section

namespace Z2Z2.SymSpaceAux

open Matrix Polynomial Z2Z Z2Z.Dichotomy Z2Z.RankOne Z2Z2 Z2Z2.LatticeUtil

/-! ### Euclidean norm, cross product, and `SO(3)` frame completion -/

lemma euclidNorm_sq (v : Fin 3 → ℝ) :
    euclidNorm v ^ 2 = dotProduct v v := by
  dsimp only [euclidNorm, dotProduct]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (v i))]
  apply Finset.sum_congr rfl; intro i _; ring

lemma euclidNorm_pos_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    0 < euclidNorm v := by
  apply Real.sqrt_pos.mpr
  have hnn : 0 ≤ ∑ i : Fin 3, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (v i)
  refine lt_of_le_of_ne hnn fun h0 => hv ?_
  rw [Fin.sum_univ_three] at h0
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply] <;>
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

lemma euclidNorm_smul (c : ℝ) (v : Fin 3 → ℝ) :
    euclidNorm (c • v) = |c| * euclidNorm v := by
  dsimp only [euclidNorm]
  have hsum : ∑ i : Fin 3, ((c • v) i) ^ 2 = c ^ 2 * ∑ i : Fin 3, (v i) ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Cross product of two vectors in `ℝ³`. -/
def crossR (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Given a vector `u` in `ℝ³`, there exists a unit vector `w ⊥ u` with at least one zero
coordinate. -/
lemma exists_unit_perp_with_zero_coord (u : Fin 3 → ℝ) :
    ∃ (w : Fin 3 → ℝ) (k : Fin 3), dotProduct w w = 1 ∧ dotProduct u w = 0 ∧ w k = 0 := by
  by_cases h0 : u 0 = 0
  · refine ⟨![1, 0, 0], 1, ?_, ?_, rfl⟩ <;> simp [dotProduct, Fin.sum_univ_three, h0]
  · by_cases h1 : u 1 = 0
    · refine ⟨![0, 1, 0], 0, ?_, ?_, rfl⟩ <;> simp [dotProduct, Fin.sum_univ_three, h1]
    · set r : ℝ := Real.sqrt (u 0 ^ 2 + u 1 ^ 2)
      have hr2_pos : 0 < u 0 ^ 2 + u 1 ^ 2 := by positivity
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
      have hr_sq : r ^ 2 = u 0 ^ 2 + u 1 ^ 2 := Real.sq_sqrt hr2_pos.le
      refine ⟨![u 1 / r, -u 0 / r, 0], 2, ?_, ?_, rfl⟩
      · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
        have hr_ne : r ≠ 0 := hr_pos.ne'
        field_simp [hr_ne]
        linarith
      · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
        ring

/-- Complete an orthonormal pair `(q0, q2)` in `ℝ³` to `Q ∈ SO(3)` (`Qᵀ Q = 1`, `det Q = 1`)
with columns `q0, q2 × q0, q2`. -/
lemma complete_so3_frame {q0 q2 : Fin 3 → ℝ}
    (h0 : dotProduct q0 q0 = 1) (h2 : dotProduct q2 q2 = 1) (h02 : dotProduct q0 q2 = 0) :
    let q1 := crossR q2 q0
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ![q0, q1, q2] j i
    Qᵀ * Q = 1 ∧ Q.det = 1 ∧ (fun i => Q i 0) = q0 ∧ (fun i => Q i 2) = q2 := by
  intro q1 Q
  have h0' : q0 0 ^ 2 + q0 1 ^ 2 + q0 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using h0
  have h2' : q2 0 ^ 2 + q2 1 ^ 2 + q2 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using h2
  have h02' : q0 0 * q2 0 + q0 1 * q2 1 + q0 2 * q2 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using h02
  have h11 : dotProduct q1 q1 = 1 := by
    simp only [q1, crossR, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hlag : (q2 1 * q0 2 - q2 2 * q0 1) * (q2 1 * q0 2 - q2 2 * q0 1) +
        (q2 2 * q0 0 - q2 0 * q0 2) * (q2 2 * q0 0 - q2 0 * q0 2) +
        (q2 0 * q0 1 - q2 1 * q0 0) * (q2 0 * q0 1 - q2 1 * q0 0) =
        (q0 0 ^ 2 + q0 1 ^ 2 + q0 2 ^ 2) * (q2 0 ^ 2 + q2 1 ^ 2 + q2 2 ^ 2) -
        (q0 0 * q2 0 + q0 1 * q2 1 + q0 2 * q2 2) ^ 2 := by ring
    rw [hlag, h0', h2', h02']; ring
  have h01 : dotProduct q0 q1 = 0 := by
    simp only [q1, crossR, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  have h12 : dotProduct q1 q2 = 0 := by
    simp only [q1, crossR, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  refine ⟨?_, ?_, rfl, rfl⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Matrix.one_apply, ↓reduceIte, Fin.reduceEq]
    · exact h0
    · exact h01
    · exact h02
    · exact (dotProduct_comm q1 q0).trans h01
    · exact h11
    · exact h12
    · exact (dotProduct_comm q2 q0).trans h02
    · exact (dotProduct_comm q2 q1).trans h12
    · exact h2
  · rw [Matrix.det_fin_three]
    simp only [Q, q1, crossR, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hdet_id :
        q0 0 * (q2 2 * q0 0 - q2 0 * q0 2) * q2 2 - q0 0 * q2 1 * (q2 0 * q0 1 - q2 1 * q0 0) -
        (q2 1 * q0 2 - q2 2 * q0 1) * q0 1 * q2 2 + (q2 1 * q0 2 - q2 2 * q0 1) * q2 1 * q0 2 +
        q2 0 * q0 1 * (q2 0 * q0 1 - q2 1 * q0 0) - q2 0 * (q2 2 * q0 0 - q2 0 * q0 2) * q0 2 =
        (q0 0 ^ 2 + q0 1 ^ 2 + q0 2 ^ 2) * (q2 0 ^ 2 + q2 1 ^ 2 + q2 2 ^ 2) -
        (q0 0 * q2 0 + q0 1 * q2 1 + q0 2 * q2 2) ^ 2 := by ring
    rw [hdet_id, h0', h2', h02']; ring

/-! ### Boundedness of powers of `2 × 2` real matrices with spectral radius `≤ 1` and simple unit roots -/

lemma pow_entries_bounded_fin2 (M : Matrix (Fin 2) (Fin 2) ℝ) (z₁ z₂ : ℂ)
    (htr : ((M 0 0 + M 1 1 : ℝ) : ℂ) = z₁ + z₂)
    (hdet : ((M 0 0 * M 1 1 - M 0 1 * M 1 0 : ℝ) : ℂ) = z₁ * z₂)
    (hz1 : ‖z₁‖ ≤ 1) (hz2 : ‖z₂‖ ≤ 1)
    (hsimple : z₁ = z₂ → ‖z₁‖ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (i j : Fin 2), |(M ^ n) i j| ≤ C := by
  let MC : Matrix (Fin 2) (Fin 2) ℂ := M.map (algebraMap ℝ ℂ)
  have hCH : MC * MC = (z₁ + z₂) • MC - (z₁ * z₂) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    simp only [MC, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one, Matrix.one_apply,
      Fin.sum_univ_two, smul_eq_mul]
    rw [← htr, ← hdet]
    fin_cases i <;> fin_cases j <;> push_cast <;> ring
  have hMC_pow : ∀ n : ℕ, (MC ^ n) = (M ^ n).map (algebraMap ℝ ℂ) := by
    intro n; induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [MC]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      ext i j; simp [MC, Matrix.mul_apply, Fin.sum_univ_two]
  let a : ℕ → ℂ := fun n => if z₁ = z₂ then (n : ℂ) * z₁ ^ (n - 1) else
    (z₁ ^ n - z₂ ^ n) / (z₁ - z₂)
  let b : ℕ → ℂ := fun n => match n with
    | 0 => 1
    | k + 1 => -(z₁ * z₂) * a k
  have hab_step : ∀ k : ℕ, a (k + 1) = (z₁ + z₂) * a k + b k := by
    intro k
    cases k with
    | zero =>
      dsimp only [a, b]
      by_cases h : z₁ = z₂
      · simp [h]
      · simp only [h, ↓reduceIte, pow_zero, sub_self, zero_div, mul_zero, zero_add, pow_one]
        exact div_self (sub_ne_zero.mpr h)
    | succ k =>
      dsimp only [a, b]
      by_cases h : z₁ = z₂
      · subst h
        simp only [↓reduceIte, Nat.add_sub_cancel]
        cases k with
        | zero => simp; ring
        | succ k =>
          simp only [Nat.add_sub_cancel, pow_succ]
          push_cast; ring
      · simp only [h, ↓reduceIte]
        have hne : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr h
        field_simp [hne]; ring
  have hpow_lin : ∀ n : ℕ, MC ^ n = a n • MC + b n • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro n
    induction n with
    | zero =>
      dsimp only [a, b]; split_ifs <;> simp
    | succ n ih =>
      rw [pow_succ, ih, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, hCH]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        hab_step n, b]
      ring
  have ha_bdd : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ‖a n‖ ≤ K := by
    by_cases h : z₁ = z₂
    · have hlt1 : ‖z₁‖ < 1 := hsimple h
      have htend : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ‖z₁‖ ^ n)
          Filter.atTop (nhds 0) := by
        have h1 := tendsto_pow_const_mul_const_pow_of_lt_one (k := 1) (norm_nonneg z₁) hlt1
        have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z₁) hlt1
        have hsum := h1.add h2
        simpa [pow_one, add_mul, one_mul] using hsum
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend) 1 (by norm_num)
      let S : Finset ℕ := Finset.range (N₀ + 1)
      let K0 : ℝ := S.sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun n => ‖a n‖)
      refine ⟨max K0 1, le_trans (by norm_num) (le_max_right _ _), fun n => ?_⟩
      by_cases hn : n ≤ N₀
      · exact (Finset.le_sup' (fun m => ‖a m‖)
          (Finset.mem_range.mpr (by omega))).trans (le_max_left _ _)
      · have hn1 : N₀ ≤ n - 1 := by omega
        have hdist := hN₀ (n - 1) hn1
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
        have hnorm : ‖a n‖ = (n : ℝ) * ‖z₁‖ ^ (n - 1) := by
          simp only [a, h, ↓reduceIte, norm_mul, Complex.norm_natCast, norm_pow]
        have hcast : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast (by omega : n - 1 + 1 = n)
        rw [hcast] at hdist
        exact (hnorm ▸ hdist.le).trans (le_max_right _ _)
    · refine ⟨2 / ‖z₁ - z₂‖, by positivity, fun n => ?_⟩
      simp only [a, h, ↓reduceIte, norm_div]
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      calc ‖z₁ ^ n - z₂ ^ n‖ ≤ ‖z₁ ^ n‖ + ‖z₂ ^ n‖ := norm_sub_le _ _
        _ = ‖z₁‖ ^ n + ‖z₂‖ ^ n := by rw [norm_pow, norm_pow]
        _ ≤ 1 ^ n + 1 ^ n := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hz1 n)
            (pow_le_pow_left₀ (norm_nonneg _) hz2 n)
        _ = 2 := by norm_num
  obtain ⟨K, hK_nn, hK⟩ := ha_bdd
  have hb_bdd : ∀ n : ℕ, ‖b n‖ ≤ max K 1 := by
    intro n; cases n with
    | zero => simp [b]
    | succ k =>
      simp only [b, norm_mul, norm_neg]
      have h12 : ‖z₁‖ * ‖z₂‖ ≤ 1 := by nlinarith [norm_nonneg z₁, norm_nonneg z₂]
      calc ‖z₁‖ * ‖z₂‖ * ‖a k‖ ≤ 1 * K := mul_le_mul h12 (hK k) (norm_nonneg _) (by positivity)
        _ = K := one_mul K
        _ ≤ max K 1 := le_max_left _ _
  set Mmax : ℝ := max (max |M 0 0| |M 0 1|) (max |M 1 0| |M 1 1|) + 1
  have hMmax : ∀ i j : Fin 2, |M i j| ≤ Mmax := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Mmax]
    · exact ((le_max_left _ _).trans (le_max_left _ _)).trans (by linarith)
    · exact ((le_max_right _ _).trans (le_max_left _ _)).trans (by linarith)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (by linarith)
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (by linarith)
  refine ⟨K * Mmax + max K 1 + 1, by positivity, fun n i j => ?_⟩
  have hentry : (((M ^ n) i j : ℝ) : ℂ) =
      a n * (M i j : ℂ) + b n * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
    have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X i j)
      ((hMC_pow n).symm.trans (hpow_lin n))
    dsimp only [MC] at h
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.coe_algebraMap] at h
    exact h
  have hnorm : |(M ^ n) i j| = ‖(((M ^ n) i j : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
  rw [hnorm, hentry]
  have h1le : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ 1 := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  calc ‖a n * (M i j : ℂ) + b n * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖
      ≤ ‖a n * (M i j : ℂ)‖ + ‖b n * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ := norm_add_le _ _
    _ = ‖a n‖ * |M i j| + ‖b n‖ * ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ K * Mmax + max K 1 * 1 :=
        add_le_add (mul_le_mul (hK n) (hMmax i j) (abs_nonneg _) hK_nn)
          (mul_le_mul (hb_bdd n) h1le (norm_nonneg _)
            (le_trans (by norm_num) (le_max_right _ _)))
    _ ≤ K * Mmax + max K 1 + 1 := by linarith

/-! ### Geodesic ray `x_t = Q * diag(exp(t μ))` and `symDistSq` spectral helpers -/

/-- The geodesic ray point `Q * diag(exp(t μ)) ∈ SL₃(ℝ)`. -/
noncomputable def rayPoint (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQdet : Q.det = 1)
    (μ : Fin 3 → ℝ) (hμ0 : μ 0 + μ 1 + μ 2 = 0) (t : ℝ) :
    Matrix.SpecialLinearGroup (Fin 3) ℝ :=
  ⟨Q * Matrix.diagonal (fun i => Real.exp (t * μ i)), by
    rw [Matrix.det_mul, hQdet, one_mul, Matrix.det_diagonal, Fin.prod_univ_three,
      ← Real.exp_add, ← Real.exp_add]
    have : t * μ 0 + t * μ 1 + t * μ 2 = 0 := by linear_combination t * hμ0
    rw [this, Real.exp_zero]⟩

private lemma rayPoint_inv (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Qᵀ * Q = 1) (hQdet : Q.det = 1)
    (μ : Fin 3 → ℝ) (hμ0 : μ 0 + μ 1 + μ 2 = 0) (t : ℝ) :
    (((rayPoint Q hQdet μ hμ0 t)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal (fun i => Real.exp (-t * μ i)) * Qᵀ := by
  let x := rayPoint Q hQdet μ hμ0 t
  have hmul : (Matrix.diagonal (fun i => Real.exp (-t * μ i)) * Qᵀ) *
      (x : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    dsimp only [x, rayPoint]
    calc Matrix.diagonal (fun i => Real.exp (-t * μ i)) * Qᵀ *
          (Q * Matrix.diagonal (fun i => Real.exp (t * μ i)))
        = Matrix.diagonal (fun i => Real.exp (-t * μ i)) * (Qᵀ * Q) *
            Matrix.diagonal (fun i => Real.exp (t * μ i)) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hQ, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · subst hij; simp [← Real.exp_add]
          · simp [hij]
  have hx_right : (x : Matrix (Fin 3) (Fin 3) ℝ) *
      ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    congrArg Subtype.val (mul_inv_cancel x)
  calc ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
      = ((Matrix.diagonal (fun i => Real.exp (-t * μ i)) * Qᵀ) * (x : Matrix (Fin 3) (Fin 3) ℝ)) *
        ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
        rw [hmul, Matrix.one_mul]
    _ = Matrix.diagonal (fun i => Real.exp (-t * μ i)) * Qᵀ := by
        rw [Matrix.mul_assoc, hx_right, Matrix.mul_one]

lemma symDistSq_ray_one (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Qᵀ * Q = 1) (hQdet : Q.det = 1)
    (μ : Fin 3 → ℝ) (hμ0 : μ 0 + μ 1 + μ 2 = 0) (t : ℝ) :
    symDistSq (rayPoint Q hQdet μ hμ0 t) 1 = t ^ 2 * (μ 0 ^ 2 + μ 1 ^ 2 + μ 2 ^ 2) := by
  let x := rayPoint Q hQdet μ hμ0 t
  have hxinv := rayPoint_inv Q hQ hQdet μ hμ0 t
  have hgram : symGram x 1 = Matrix.diagonal (fun i => Real.exp (-2 * t * μ i)) := by
    simp only [symGram, mul_one, x, hxinv, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose]
    calc Matrix.diagonal (fun i => Real.exp (-t * μ i)) * Qᵀ *
          (Q * Matrix.diagonal (fun i => Real.exp (-t * μ i)))
        = Matrix.diagonal (fun i => Real.exp (-t * μ i)) * (Qᵀ * Q) *
            Matrix.diagonal (fun i => Real.exp (-t * μ i)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => Real.exp (-2 * t * μ i)) := by
          rw [hQ, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 1; ext i; rw [← Real.exp_add]; congr 1; ring
  let hH := symGram_isHermitian x 1
  have hchar_eq : (Matrix.diagonal hH.eigenvalues).charpoly =
      (Matrix.diagonal (fun i => Real.exp (-2 * t * μ i))).charpoly := by
    have h1 : (symGram x 1).charpoly = (Matrix.diagonal hH.eigenvalues).charpoly := by
      have hspec' : symGram x 1 =
          (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) *
            Matrix.diagonal hH.eigenvalues *
          (star (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)) := by
        simpa [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hH.spectral_theorem
      conv_lhs => rw [hspec']
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
      have hU2 : (star (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)) *
          (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
        Unitary.coe_star_mul_self hH.eigenvectorUnitary
      rw [hU2, Matrix.one_mul]
    exact h1.symm.trans (congrArg Matrix.charpoly hgram)
  have hroots_eq : ({hH.eigenvalues 0, hH.eigenvalues 1, hH.eigenvalues 2} : Multiset ℝ) =
      {Real.exp (-2 * t * μ 0), Real.exp (-2 * t * μ 1), Real.exp (-2 * t * μ 2)} := by
    have hdiag_roots : ∀ d : Fin 3 → ℝ,
        (Matrix.diagonal d).charpoly.roots = {d 0, d 1, d 2} := by
      intro d
      have hch : (Matrix.diagonal d).charpoly =
          (X - C (d 0)) * (X - C (d 1)) * (X - C (d 2)) := by
        rw [Matrix.charpoly, Matrix.det_fin_three]
        simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, Matrix.diagonal_apply,
          Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, ↓reduceIte, map_zero, neg_zero,
          mul_zero, zero_mul, sub_zero, add_zero]
      rw [hch, Polynomial.roots_mul, Polynomial.roots_mul, Polynomial.roots_X_sub_C,
        Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      · rfl
      · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
      · exact mul_ne_zero
          (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))
          (Polynomial.X_sub_C_ne_zero _)
    rw [← hdiag_roots hH.eigenvalues, hchar_eq, hdiag_roots]
  have hsum_eq : ∑ i : Fin 3, (Real.log (hH.eigenvalues i)) ^ 2 =
      ∑ i : Fin 3, (Real.log (Real.exp (-2 * t * μ i))) ^ 2 := by
    have hmap := congrArg (fun s : Multiset ℝ => (s.map (fun r => (Real.log r) ^ 2)).sum) hroots_eq
    simpa [Fin.sum_univ_three, add_assoc] using hmap
  dsimp only [symDistSq]
  rw [hsum_eq, Fin.sum_univ_three]
  simp only [Real.log_exp]
  ring

private lemma symGram_eigenvalues_pos (x g : Matrix.SpecialLinearGroup (Fin 3) ℝ) (i : Fin 3) :
    0 < (symGram_isHermitian x g).eigenvalues i := by
  let H := symGram x g
  let hH := symGram_isHermitian x g
  let u : Fin 3 → ℝ := fun j => (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) j i
  have hH_mul : H.mulVec u = hH.eigenvalues i • u := by
    simpa [u, H, hH] using hH.mulVec_eigenvectorBasis i
  have hu_norm : dotProduct u u = 1 := by
    have hU := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i i) hU
    simpa [u, Matrix.mul_apply, Matrix.star_apply, dotProduct] using this
  let X : Matrix (Fin 3) (Fin 3) ℝ := (x⁻¹ * g : Matrix.SpecialLinearGroup (Fin 3) ℝ)
  have hXdet : X.det = 1 := (x⁻¹ * g).2
  have hXu_ne : Xᵀ.mulVec u ≠ 0 := by
    intro h0
    have hdet0 : Xᵀ.det = 0 := det_eq_zero_of_exists_mulVec_eq_zero (fun hu0 => by
      rw [hu0, dotProduct_zero] at hu_norm; norm_num at hu_norm) h0
    rw [Matrix.det_transpose, hXdet] at hdet0; norm_num at hdet0
  have hray : hH.eigenvalues i = dotProduct (Xᵀ.mulVec u) (Xᵀ.mulVec u) := by
    have h1 : dotProduct u (H.mulVec u) = hH.eigenvalues i := by
      rw [hH_mul, dotProduct_smul, hu_norm, smul_eq_mul, mul_one]
    rw [← h1]
    change dotProduct u ((X * Xᵀ).mulVec u) = _
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hray, ← euclidNorm_sq]
  exact sq_pos_of_pos (euclidNorm_pos_of_ne_zero hXu_ne)

private lemma symGram_spectral_facts (x g : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
    let hH := symGram_isHermitian x g
    let ev := hH.eigenvalues
    let H := symGram x g
    let Y : Matrix (Fin 3) (Fin 3) ℝ := (g⁻¹ * x : Matrix.SpecialLinearGroup (Fin 3) ℝ)
    ev 0 * ev 1 * ev 2 = 1 ∧
    ev 0 + ev 1 + ev 2 = H 0 0 + H 1 1 + H 2 2 ∧
    (ev 0)⁻¹ + (ev 1)⁻¹ + (ev 2)⁻¹ = (Yᵀ * Y) 0 0 + (Yᵀ * Y) 1 1 + (Yᵀ * Y) 2 2 ∧
    H 2 2 ≤ max (ev 0) (max (ev 1) (ev 2)) ∧
    (Yᵀ * Y) 0 0 ≤ (min (ev 0) (min (ev 1) (ev 2)))⁻¹ := by
  intro hH ev H Y
  have hev_pos : ∀ i : Fin 3, 0 < ev i := symGram_eigenvalues_pos x g
  let U : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hU1 : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU2 : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal ev * star U := by
    simpa [H, hH, ev, U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using
      hH.spectral_theorem
  have hprod : ev 0 * ev 1 * ev 2 = 1 := by
    have hdetH : H.det = 1 := by
      simp only [H, symGram, Matrix.det_mul, Matrix.det_transpose, (x⁻¹ * g).2, mul_one]
    have hdet_diag : (Matrix.diagonal ev).det = 1 := by
      calc (Matrix.diagonal ev).det = H.det := by
            rw [hspec, Matrix.det_mul, Matrix.det_mul, mul_comm _ (Matrix.det (star U)),
              ← mul_assoc, ← Matrix.det_mul, hU2, Matrix.det_one, one_mul]
        _ = 1 := hdetH
    rw [Matrix.det_diagonal] at hdet_diag
    simpa [Fin.prod_univ_three] using hdet_diag
  have htrH : ev 0 + ev 1 + ev 2 = H 0 0 + H 1 1 + H 2 2 := by
    have htr : H.trace = (Matrix.diagonal ev).trace := by
      rw [hspec, Matrix.trace_mul_cycle, hU2, Matrix.one_mul]
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using htr.symm
  have hHinv : Yᵀ * Y = U * Matrix.diagonal (fun i => (ev i)⁻¹) * star U := by
    let X : Matrix (Fin 3) (Fin 3) ℝ := (x⁻¹ * g : Matrix.SpecialLinearGroup (Fin 3) ℝ)
    have hXY : X * Y = 1 := by rw [← Matrix.SpecialLinearGroup.coe_mul]; simp
    have hYX : Y * X = 1 := by rw [← Matrix.SpecialLinearGroup.coe_mul]; simp
    have hHY : H * (Yᵀ * Y) = 1 := by
      have h1 : Xᵀ * Yᵀ = 1 := by rw [← Matrix.transpose_mul, hYX, Matrix.transpose_one]
      change (X * Xᵀ) * (Yᵀ * Y) = 1
      calc X * Xᵀ * (Yᵀ * Y) = X * (Xᵀ * Yᵀ) * Y := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h1, Matrix.mul_one, hXY]
    have hLmul : (U * Matrix.diagonal (fun i => (ev i)⁻¹) * star U) * H = 1 := by
      rw [hspec]
      calc U * Matrix.diagonal (fun i => (ev i)⁻¹) * star U * (U * Matrix.diagonal ev * star U)
          = U * (Matrix.diagonal (fun i => (ev i)⁻¹) * (star U * U) * Matrix.diagonal ev) *
              star U := by simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            have hd1 : Matrix.diagonal (fun i => (ev i)⁻¹ * ev i) = 1 := by
              ext i j; by_cases hij : i = j
              · subst hij; simp [inv_mul_cancel₀ (hev_pos i).ne']
              · simp [hij]
            rw [hd1, Matrix.mul_one, hU1]
    calc Yᵀ * Y = ((U * Matrix.diagonal (fun i => (ev i)⁻¹) * star U) * H) * (Yᵀ * Y) := by
          rw [hLmul, Matrix.one_mul]
      _ = U * Matrix.diagonal (fun i => (ev i)⁻¹) * star U := by
          rw [Matrix.mul_assoc, hHY, Matrix.mul_one]
  have htrHinv : (ev 0)⁻¹ + (ev 1)⁻¹ + (ev 2)⁻¹ = (Yᵀ * Y) 0 0 + (Yᵀ * Y) 1 1 + (Yᵀ * Y) 2 2 := by
    have htr : (Yᵀ * Y).trace = (Matrix.diagonal (fun i => (ev i)⁻¹)).trace := by
      rw [hHinv, Matrix.trace_mul_cycle, hU2, Matrix.one_mul]
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using htr.symm
  set emax : ℝ := max (ev 0) (max (ev 1) (ev 2))
  set emin : ℝ := min (ev 0) (min (ev 1) (ev 2))
  have hemin_pos : 0 < emin := lt_min (hev_pos 0) (lt_min (hev_pos 1) (hev_pos 2))
  have hev_le_max : ∀ i : Fin 3, ev i ≤ emax := by
    intro i; fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hemin_le_ev : ∀ i : Fin 3, emin ≤ ev i := by
    intro i; fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hH22 : H 2 2 ≤ emax := by
    have hU22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 2) hU1
    have hsum1 : ∑ j : Fin 3, (U 2 j) ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Matrix.star_apply, sq] using hU22
    have hval : H 2 2 = ∑ j : Fin 3, (U 2 j) ^ 2 * ev j := by
      rw [hspec, Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro j _
      rw [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        star_trivial]
      ring
    rw [hval]
    calc ∑ j : Fin 3, (U 2 j) ^ 2 * ev j
        ≤ ∑ j : Fin 3, (U 2 j) ^ 2 * emax :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hev_le_max j) (sq_nonneg _)
      _ = (∑ j : Fin 3, (U 2 j) ^ 2) * emax := (Finset.sum_mul _ _ _).symm
      _ = emax := by rw [hsum1, one_mul]
  have hY00 : (Yᵀ * Y) 0 0 ≤ emin⁻¹ := by
    have hU00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) hU1
    have hsum1 : ∑ j : Fin 3, (U 0 j) ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Matrix.star_apply, sq] using hU00
    have hval : (Yᵀ * Y) 0 0 = ∑ j : Fin 3, (U 0 j) ^ 2 * (ev j)⁻¹ := by
      rw [hHinv, Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro j _
      rw [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        star_trivial]
      ring
    rw [hval]
    calc ∑ j : Fin 3, (U 0 j) ^ 2 * (ev j)⁻¹
        ≤ ∑ j : Fin 3, (U 0 j) ^ 2 * emin⁻¹ :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (inv_anti₀ hemin_pos (hemin_le_ev j)) (sq_nonneg _)
      _ = (∑ j : Fin 3, (U 0 j) ^ 2) * emin⁻¹ := (Finset.sum_mul _ _ _).symm
      _ = emin⁻¹ := by rw [hsum1, one_mul]
  exact ⟨hprod, htrH, htrHinv, hH22, hY00⟩

private lemma symGram_diag_ray (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Qᵀ * Q = 1) (hQdet : Q.det = 1)
    (μ : Fin 3 → ℝ) (hμ0 : μ 0 + μ 1 + μ 2 = 0) (t : ℝ) (g : Matrix.SpecialLinearGroup (Fin 3) ℝ)
    (k : Fin 3) :
    let x := rayPoint Q hQdet μ hμ0 t
    symGram x g k k = Real.exp (-2 * t * μ k) *
      euclidNorm ((g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec (fun i => Q i k)) ^ 2 := by
  intro x
  rw [euclidNorm_sq]
  have hxinv := rayPoint_inv Q hQ hQdet μ hμ0 t
  have hX : ((x⁻¹ * g : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal (fun i => Real.exp (-t * μ i)) * (Qᵀ * (g : Matrix (Fin 3) (Fin 3) ℝ)) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, hxinv, Matrix.mul_assoc]
  have hcol : ∀ j : Fin 3, (Qᵀ * (g : Matrix (Fin 3) (Fin 3) ℝ)) k j =
      ((g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec (fun i => Q i k)) j := by
    intro j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl; intro i _; ring
  have hXentry : ∀ j : Fin 3,
      ((x⁻¹ * g : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) k j =
      Real.exp (-t * μ k) * ((g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec (fun i => Q i k)) j := by
    intro j
    rw [hX, Matrix.diagonal_mul, hcol]
  simp only [symGram, Matrix.mul_apply, Matrix.transpose_apply, hXentry, dotProduct]
  have hexp : Real.exp (-t * μ k) * Real.exp (-t * μ k) = Real.exp (-2 * t * μ k) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← hexp, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; ring

private lemma symGram_inv_diag_ray (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQdet : Q.det = 1)
    (μ : Fin 3 → ℝ) (hμ0 : μ 0 + μ 1 + μ 2 = 0) (t : ℝ) (g : Matrix.SpecialLinearGroup (Fin 3) ℝ)
    (k : Fin 3) :
    let x := rayPoint Q hQdet μ hμ0 t
    let Y : Matrix (Fin 3) (Fin 3) ℝ := (g⁻¹ * x : Matrix.SpecialLinearGroup (Fin 3) ℝ)
    (Yᵀ * Y) k k = Real.exp (2 * t * μ k) *
      euclidNorm (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ).mulVec (fun i => Q i k)) ^ 2 := by
  intro x Y
  rw [euclidNorm_sq]
  have hY : Y = (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) * Q) *
      Matrix.diagonal (fun i => Real.exp (t * μ i)) := by
    simp only [Y, x, rayPoint, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
  have hcol : ∀ i : Fin 3,
      (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) * Q) i k =
      (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ).mulVec (fun j => Q j k)) i := by
    intro i; simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hYentry : ∀ i : Fin 3, Y i k =
      (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ).mulVec (fun j => Q j k)) i * Real.exp (t * μ k) := by
    intro i
    rw [hY, Matrix.mul_diagonal, hcol]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hYentry, dotProduct]
  have hexp : Real.exp (t * μ k) * Real.exp (t * μ k) = Real.exp (2 * t * μ k) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← hexp, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

private lemma sum_log_sq_three (ev : Fin 3 → ℝ) (hpos : ∀ i, 0 < ev i)
    (hprod : ev 0 * ev 1 * ev 2 = 1) :
    let emax := max (ev 0) (max (ev 1) (ev 2))
    let emin := min (ev 0) (min (ev 1) (ev 2))
    ∑ i : Fin 3, (Real.log (ev i)) ^ 2 =
      (Real.log emax) ^ 2 + (Real.log emin) ^ 2 + (-(Real.log emax + Real.log emin)) ^ 2 := by
  intro emax emin
  have hsum0 : Real.log (ev 0) + Real.log (ev 1) + Real.log (ev 2) = 0 := by
    rw [← Real.log_mul (hpos 0).ne' (hpos 1).ne',
      ← Real.log_mul (mul_pos (hpos 0) (hpos 1)).ne' (hpos 2).ne', hprod, Real.log_one]
  rw [Fin.sum_univ_three]
  have hfin : ∀ a b c : ℝ, a + b + c = 0 →
      a ^ 2 + b ^ 2 + c ^ 2 = a ^ 2 + c ^ 2 + (-(a + c)) ^ 2 := by
    intro a b c h; have hb : b = -(a + c) := by linarith
    rw [hb]; ring
  rcases le_total (ev 0) (ev 1) with h01 | h10 <;>
  rcases le_total (ev 1) (ev 2) with h12 | h21 <;>
  rcases le_total (ev 0) (ev 2) with h02 | h20
  · have hM : emax = ev 2 := by dsimp only [emax]; rw [max_eq_right h12, max_eq_right h02]
    have hm : emin = ev 0 := by dsimp only [emin]; rw [min_eq_left h12, min_eq_left h01]
    rw [hM, hm]; linarith [hfin (Real.log (ev 2)) (Real.log (ev 1)) (Real.log (ev 0)) (by linarith)]
  · have hM : emax = ev 2 := by dsimp only [emax]; rw [max_eq_right h12, max_eq_right (h01.trans h12)]
    have hm : emin = ev 0 := by dsimp only [emin]; rw [min_eq_left h12, min_eq_left h01]
    rw [hM, hm]; linarith [hfin (Real.log (ev 2)) (Real.log (ev 1)) (Real.log (ev 0)) (by linarith)]
  · have hM : emax = ev 1 := by dsimp only [emax]; rw [max_eq_left h21, max_eq_right h01]
    have hm : emin = ev 0 := by dsimp only [emin]; rw [min_eq_right h21, min_eq_left h02]
    rw [hM, hm]; linarith [hfin (Real.log (ev 1)) (Real.log (ev 2)) (Real.log (ev 0)) (by linarith)]
  · have hM : emax = ev 1 := by dsimp only [emax]; rw [max_eq_left h21, max_eq_right h01]
    have hm : emin = ev 2 := by dsimp only [emin]; rw [min_eq_right h21, min_eq_right h20]
    rw [hM, hm]; linarith [hfin (Real.log (ev 1)) (Real.log (ev 0)) (Real.log (ev 2)) (by linarith)]
  · have hM : emax = ev 2 := by dsimp only [emax]; rw [max_eq_right h12, max_eq_right h02]
    have hm : emin = ev 1 := by dsimp only [emin]; rw [min_eq_left h12, min_eq_right h10]
    rw [hM, hm]; linarith [hfin (Real.log (ev 2)) (Real.log (ev 0)) (Real.log (ev 1)) (by linarith)]
  · have hM : emax = ev 0 := by dsimp only [emax]; rw [max_eq_right h12, max_eq_left h20]
    have hm : emin = ev 1 := by dsimp only [emin]; rw [min_eq_left h12, min_eq_right h10]
    rw [hM, hm]; linarith [hfin (Real.log (ev 0)) (Real.log (ev 2)) (Real.log (ev 1)) (by linarith)]
  · have hM : emax = ev 0 := by dsimp only [emax]; rw [max_eq_left h21, max_eq_left h10]
    have hm : emin = ev 2 := by dsimp only [emin]; rw [min_eq_right h21, min_eq_right (h21.trans h10)]
    rw [hM, hm]; linarith [hfin (Real.log (ev 0)) (Real.log (ev 1)) (Real.log (ev 2)) (by linarith)]
  · have hM : emax = ev 0 := by dsimp only [emax]; rw [max_eq_left h21, max_eq_left h10]
    have hm : emin = ev 2 := by dsimp only [emin]; rw [min_eq_right h21, min_eq_right h20]
    rw [hM, hm]; linarith [hfin (Real.log (ev 0)) (Real.log (ev 1)) (Real.log (ev 2)) (by linarith)]

/-- Pure arithmetic final inequality for `eventually_symDistSq_lt_of_busemann_neg`. -/
private lemma busemann_ray_arith {t μ0 μ1 μ2 la0 lb2 ea eb δ Bval M_μ A_c C₂ : ℝ}
    (hμ21 : μ2 < μ1) (hμ10 : μ1 < μ0) (hBval : Bval < 0)
    (hBval_eq : Bval = 2 * (μ0 - μ1) * la0 + 2 * (μ1 - μ2) * lb2)
    (hMμ : M_μ = |μ0| + |μ1| + |μ2| + 1) (hδ : δ = (-Bval) / (4 * M_μ))
    (hAc : A_c = |la0| + |lb2| + δ + 1) (hC₂ : C₂ = 16 * A_c ^ 2)
    (ht_nn : 0 ≤ t) (ht_T2 : C₂ / (-Bval / 2) + 1 ≤ t)
    (hea_nn : 0 ≤ ea) (hea_le : ea ≤ δ / 2) (heb_nn : 0 ≤ eb) (heb_le : eb ≤ δ / 2) :
    (1 / 4 : ℝ) * ((2 * (-t * μ2 + lb2 + eb)) ^ 2 +
      (2 * (-t * μ0 - la0 - ea)) ^ 2 +
      (2 * (-t * μ1 + (la0 + ea) - (lb2 + eb))) ^ 2) <
    t ^ 2 * (μ0 ^ 2 + μ1 ^ 2 + μ2 ^ 2) := by
  have hMμ_pos : 0 < M_μ := by rw [hMμ]; positivity
  have hδ_pos : 0 < δ := by rw [hδ]; exact div_pos (by linarith) (by positivity)
  have hexp_diff :
      (1 / 4 : ℝ) * ((2 * (-t * μ2 + lb2 + eb)) ^ 2 +
        (2 * (-t * μ0 - la0 - ea)) ^ 2 +
        (2 * (-t * μ1 + (la0 + ea) - (lb2 + eb))) ^ 2) -
      t ^ 2 * (μ0 ^ 2 + μ1 ^ 2 + μ2 ^ 2) =
      t * (Bval + 2 * (μ0 - μ1) * ea + 2 * (μ1 - μ2) * eb) +
      ((lb2 + eb) ^ 2 + (la0 + ea) ^ 2 + ((la0 + ea) - (lb2 + eb)) ^ 2) := by
    rw [hBval_eq]; ring
  have hlin_neg : Bval + 2 * (μ0 - μ1) * ea + 2 * (μ1 - μ2) * eb ≤ Bval / 2 := by
    have h1 : 2 * (μ0 - μ1) * ea ≤ (μ0 - μ1) * δ := by nlinarith
    have h2 : 2 * (μ1 - μ2) * eb ≤ (μ1 - μ2) * δ := by nlinarith
    have h3 : μ0 - μ2 ≤ 2 * M_μ := by
      rw [hMμ]; linarith [le_abs_self μ0, neg_le_abs μ2, abs_nonneg μ1]
    have h4 : (μ0 - μ2) * δ ≤ (-Bval) / 2 := by
      have := mul_le_mul_of_nonneg_right h3 hδ_pos.le
      have hcalc : 2 * M_μ * δ = (-Bval) / 2 := by rw [hδ]; field_simp [hMμ_pos.ne']; ring
      linarith
    linarith
  have hconst_le : (lb2 + eb) ^ 2 + (la0 + ea) ^ 2 + ((la0 + ea) - (lb2 + eb)) ^ 2 ≤ C₂ := by
    have hb_bd : |lb2 + eb| ≤ A_c := by
      calc |lb2 + eb| ≤ |lb2| + |eb| := abs_add_le _ _
        _ = |lb2| + eb := by rw [abs_of_nonneg heb_nn]
        _ ≤ A_c := by rw [hAc]; linarith [abs_nonneg la0]
    have ha_bd : |la0 + ea| ≤ A_c := by
      calc |la0 + ea| ≤ |la0| + |ea| := abs_add_le _ _
        _ = |la0| + ea := by rw [abs_of_nonneg hea_nn]
        _ ≤ A_c := by rw [hAc]; linarith [abs_nonneg lb2]
    have hsq_b : (lb2 + eb) ^ 2 ≤ A_c ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (lb2 + eb)]) hb_bd
    have hsq_a : (la0 + ea) ^ 2 ≤ A_c ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (la0 + ea)]) ha_bd
    have hsq_d : ((la0 + ea) - (lb2 + eb)) ^ 2 ≤ (2 * A_c) ^ 2 := by
      have hd : |(la0 + ea) - (lb2 + eb)| ≤ 2 * A_c := (abs_sub _ _).trans (by linarith)
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg ((la0 + ea) - (lb2 + eb))]) hd
    rw [hC₂]; nlinarith
  have ht_beats : t * (Bval / 2) + C₂ < 0 := by
    have hpos : 0 < -Bval / 2 := by linarith
    have h1 : C₂ / (-Bval / 2) < t := by linarith
    have h2 : C₂ < t * (-Bval / 2) := (div_lt_iff₀ hpos).mp h1
    linarith
  have ht_lin : t * (Bval + 2 * (μ0 - μ1) * ea + 2 * (μ1 - μ2) * eb) ≤ t * (Bval / 2) :=
    mul_le_mul_of_nonneg_left hlin_neg ht_nn
  linarith

/-- Key Busemann-to-Dirichlet lemma: if `Q ∈ SO(3)`, `μ 2 < μ 1 < μ 0`, `μ 0 + μ 1 + μ 2 = 0`,
and `busemann Q μ g < 0`, then for all sufficiently large `t : ℝ`, the geodesic ray point
`rayPoint Q hQdet μ hμ0 t` satisfies `symDistSq x g < symDistSq x 1`. -/
lemma eventually_symDistSq_lt_of_busemann_neg
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Qᵀ * Q = 1) (hQdet : Q.det = 1)
    (μ : Fin 3 → ℝ) (hμ21 : μ 2 < μ 1) (hμ10 : μ 1 < μ 0) (hμ0 : μ 0 + μ 1 + μ 2 = 0)
    (g : Matrix.SpecialLinearGroup (Fin 3) ℝ)
    (hbus : busemann Q μ g < 0) :
    ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t →
      symDistSq (rayPoint Q hQdet μ hμ0 t) g < symDistSq (rayPoint Q hQdet μ hμ0 t) 1 := by
  let q0 : Fin 3 → ℝ := fun i => Q i 0
  let q1 : Fin 3 → ℝ := fun i => Q i 1
  let q2 : Fin 3 → ℝ := fun i => Q i 2
  have hq_norm1 : ∀ j : Fin 3, dotProduct (fun i => Q i j) (fun i => Q i j) = 1 := by
    intro j
    have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M j j) hQ
    simpa [Matrix.mul_apply, dotProduct] using this
  have hq_ne : ∀ j : Fin 3, (fun i => Q i j) ≠ 0 := by
    intro j h0; have h := hq_norm1 j; rw [h0, dotProduct_zero] at h; norm_num at h
  have hg_inv_q0_ne : ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ).mulVec q0 ≠ 0 := by
    intro h0; apply hq_ne 0
    have hgmul : (g : Matrix (Fin 3) (Fin 3) ℝ) *
        ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
      congrArg Subtype.val (mul_inv_cancel g)
    have := congrArg (g : Matrix (Fin 3) (Fin 3) ℝ).mulVec h0
    rw [Matrix.mulVec_mulVec, hgmul, Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this
  have hgT_q2_ne : (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec q2 ≠ 0 := by
    intro h0; apply hq_ne 2
    have hgmul : ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
        (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul]
      have : (g : Matrix (Fin 3) (Fin 3) ℝ) *
          ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
        congrArg Subtype.val (mul_inv_cancel g)
      rw [this, Matrix.transpose_one]
    have := congrArg ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec h0
    rw [Matrix.mulVec_mulVec, hgmul, Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this
  set a0 : ℝ := euclidNorm (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ).mulVec q0)
  set a1 : ℝ := euclidNorm (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ).mulVec q1)
  set a2 : ℝ := euclidNorm (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ).mulVec q2)
  set b0 : ℝ := euclidNorm ((g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec q0)
  set b1 : ℝ := euclidNorm ((g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec q1)
  set b2 : ℝ := euclidNorm ((g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec q2)
  have ha0_pos : 0 < a0 := euclidNorm_pos_of_ne_zero hg_inv_q0_ne
  have hb2_pos : 0 < b2 := euclidNorm_pos_of_ne_zero hgT_q2_ne
  set gap : ℝ := min (μ 0 - μ 1) (μ 1 - μ 2)
  have hgap_pos : 0 < gap := lt_min (by linarith) (by linarith)
  set Bval : ℝ := busemann Q μ g
  set M_μ : ℝ := |μ 0| + |μ 1| + |μ 2| + 1
  have hMμ_pos : 0 < M_μ := by positivity
  set δ : ℝ := (-Bval) / (4 * M_μ)
  have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
  have hexpδ_gt1 : 1 < Real.exp δ := Real.one_lt_exp_iff.mpr hδ_pos
  set Cratio : ℝ := (b1 ^ 2 + b0 ^ 2) / b2 ^ 2 + (a1 ^ 2 + a2 ^ 2) / a0 ^ 2 + 1
  have hCr_pos : 0 < Cratio := by positivity
  set T₁ : ℝ := max 0 (Real.log (Cratio / (Real.exp δ - 1)) / (2 * gap) + 1)
  set A_c : ℝ := |Real.log a0| + |Real.log b2| + δ + 1
  set C₂ : ℝ := 16 * A_c ^ 2
  set T₀ : ℝ := max T₁ (C₂ / (-Bval / 2) + 1)
  refine ⟨T₀, fun t ht => ?_⟩
  have ht_T1 : T₁ ≤ t := le_trans (le_max_left _ _) ht
  have ht_nn : 0 ≤ t := le_trans (le_max_left _ _) ht_T1
  have ht_T2 : C₂ / (-Bval / 2) + 1 ≤ t := le_trans (le_max_right _ _) ht
  let x := rayPoint Q hQdet μ hμ0 t
  let hH := symGram_isHermitian x g
  let ev : Fin 3 → ℝ := hH.eigenvalues
  have hev_pos : ∀ i : Fin 3, 0 < ev i := symGram_eigenvalues_pos x g
  obtain ⟨hev_prod, htrace_H, htrace_Hinv, hH22_le_emax, hY00_le_inv_emin⟩ :=
    symGram_spectral_facts x g
  set emax : ℝ := max (ev 0) (max (ev 1) (ev 2))
  set emin : ℝ := min (ev 0) (min (ev 1) (ev 2))
  have hemax_pos : 0 < emax := lt_of_lt_of_le (hev_pos 0) (le_max_left _ _)
  have hemin_pos : 0 < emin := lt_min (hev_pos 0) (lt_min (hev_pos 1) (hev_pos 2))
  have hH_diag : ∀ k : Fin 3, symGram x g k k = Real.exp (-2 * t * μ k) *
      euclidNorm ((g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec (fun i => Q i k)) ^ 2 :=
    symGram_diag_ray Q hQ hQdet μ hμ0 t g
  have hY_diag : ∀ k : Fin 3,
      ((((g⁻¹ * x : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) *
        ((g⁻¹ * x : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)) k k =
      Real.exp (2 * t * μ k) * euclidNorm (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ).mulVec (fun i => Q i k)) ^ 2 :=
    symGram_inv_diag_ray Q hQdet μ hμ0 t g
  have hexp_small : Cratio * Real.exp (-2 * t * gap) ≤ Real.exp δ - 1 := by
    have ht_log : Real.log (Cratio / (Real.exp δ - 1)) / (2 * gap) < t := by
      have := le_trans (le_max_right 0 _) ht_T1; linarith
    have h1 : Real.log (Cratio / (Real.exp δ - 1)) < 2 * t * gap := by
      have := (div_lt_iff₀ (show 0 < 2 * gap by positivity)).mp ht_log; linarith
    have h2 : Cratio / (Real.exp δ - 1) < Real.exp (2 * t * gap) := by
      have hpos : 0 < Cratio / (Real.exp δ - 1) := div_pos hCr_pos (by linarith)
      rw [← Real.exp_log hpos]; exact Real.exp_lt_exp.mpr h1
    have h3 : Cratio < Real.exp (2 * t * gap) * (Real.exp δ - 1) :=
      (div_lt_iff₀ (by linarith)).mp h2
    have h4 : Cratio * Real.exp (-2 * t * gap) <
        (Real.exp (2 * t * gap) * Real.exp (-2 * t * gap)) * (Real.exp δ - 1) := by
      have hmul := mul_lt_mul_of_pos_right h3 (Real.exp_pos (-2 * t * gap))
      linarith
    rw [← Real.exp_add] at h4
    have h0 : 2 * t * gap + -2 * t * gap = 0 := by ring
    rw [h0, Real.exp_zero, one_mul] at h4
    exact h4.le
  have hemax_ub : emax ≤ Real.exp δ * (Real.exp (-2 * t * μ 2) * b2 ^ 2) := by
    have hemax_le_tr : emax ≤ symGram x g 0 0 + symGram x g 1 1 + symGram x g 2 2 := by
      rw [← htrace_H]
      have h0 := hev_pos 0; have h1 := hev_pos 1; have h2 := hev_pos 2
      dsimp only [emax]
      rcases max_cases (ev 0) (max (ev 1) (ev 2)) with ⟨h, _⟩ | ⟨h, _⟩
      · linarith
      · rcases max_cases (ev 1) (ev 2) with ⟨h', _⟩ | ⟨h', _⟩ <;> linarith
    have hH0_le : symGram x g 0 0 ≤ Real.exp (-2 * t * μ 2) * Real.exp (-2 * t * gap) * b0 ^ 2 := by
      rw [hH_diag 0, ← Real.exp_add]
      have hg : gap ≤ μ 0 - μ 2 := le_trans (min_le_left _ _) (by linarith)
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg _)
    have hH1_le : symGram x g 1 1 ≤ Real.exp (-2 * t * μ 2) * Real.exp (-2 * t * gap) * b1 ^ 2 := by
      rw [hH_diag 1, ← Real.exp_add]
      have hg : gap ≤ μ 1 - μ 2 := min_le_right _ _
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg _)
    have hb_mul : (b1 ^ 2 + b0 ^ 2) * Real.exp (-2 * t * gap) ≤ (Real.exp δ - 1) * b2 ^ 2 := by
      have hb_ratio : (b1 ^ 2 + b0 ^ 2) / b2 ^ 2 * Real.exp (-2 * t * gap) ≤ Real.exp δ - 1 :=
        le_trans (mul_le_mul_of_nonneg_right
          (by dsimp only [Cratio]; linarith [show 0 ≤ (a1 ^ 2 + a2 ^ 2) / a0 ^ 2 by positivity])
          (Real.exp_pos _).le) hexp_small
      have hmul := mul_le_mul_of_nonneg_right hb_ratio (sq_nonneg b2)
      have hcalc : (b1 ^ 2 + b0 ^ 2) / b2 ^ 2 * Real.exp (-2 * t * gap) * b2 ^ 2 =
          (b1 ^ 2 + b0 ^ 2) * Real.exp (-2 * t * gap) := by field_simp [hb2_pos.ne']
      linarith
    have hH2 : symGram x g 2 2 = Real.exp (-2 * t * μ 2) * b2 ^ 2 := hH_diag 2
    calc emax ≤ symGram x g 0 0 + symGram x g 1 1 + symGram x g 2 2 := hemax_le_tr
      _ ≤ Real.exp (-2 * t * μ 2) * ((b1 ^ 2 + b0 ^ 2) * Real.exp (-2 * t * gap) + b2 ^ 2) := by
          rw [hH2]; linarith
      _ ≤ Real.exp (-2 * t * μ 2) * ((Real.exp δ - 1) * b2 ^ 2 + b2 ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = Real.exp δ * (Real.exp (-2 * t * μ 2) * b2 ^ 2) := by ring
  have hemin_inv_ub : emin⁻¹ ≤ Real.exp δ * (Real.exp (2 * t * μ 0) * a0 ^ 2) := by
    let Y : Matrix (Fin 3) (Fin 3) ℝ := (g⁻¹ * x : Matrix.SpecialLinearGroup (Fin 3) ℝ)
    have hemin_le_tr : emin⁻¹ ≤ (Yᵀ * Y) 0 0 + (Yᵀ * Y) 1 1 + (Yᵀ * Y) 2 2 := by
      rw [← htrace_Hinv]
      have h0 : 0 < (ev 0)⁻¹ := inv_pos.mpr (hev_pos 0)
      have h1 : 0 < (ev 1)⁻¹ := inv_pos.mpr (hev_pos 1)
      have h2 : 0 < (ev 2)⁻¹ := inv_pos.mpr (hev_pos 2)
      dsimp only [emin]
      rcases min_cases (ev 0) (min (ev 1) (ev 2)) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; linarith
      · rw [h]; rcases min_cases (ev 1) (ev 2) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h'] <;> linarith
    have hY1_le : (Yᵀ * Y) 1 1 ≤ Real.exp (2 * t * μ 0) * Real.exp (-2 * t * gap) * a1 ^ 2 := by
      rw [hY_diag 1, ← Real.exp_add]
      have hg : gap ≤ μ 0 - μ 1 := min_le_left _ _
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg _)
    have hY2_le : (Yᵀ * Y) 2 2 ≤ Real.exp (2 * t * μ 0) * Real.exp (-2 * t * gap) * a2 ^ 2 := by
      rw [hY_diag 2, ← Real.exp_add]
      have hg : gap ≤ μ 0 - μ 2 := le_trans (min_le_left _ _) (by linarith)
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg _)
    have ha_mul : (a1 ^ 2 + a2 ^ 2) * Real.exp (-2 * t * gap) ≤ (Real.exp δ - 1) * a0 ^ 2 := by
      have ha_ratio : (a1 ^ 2 + a2 ^ 2) / a0 ^ 2 * Real.exp (-2 * t * gap) ≤ Real.exp δ - 1 :=
        le_trans (mul_le_mul_of_nonneg_right
          (by dsimp only [Cratio]; linarith [show 0 ≤ (b1 ^ 2 + b0 ^ 2) / b2 ^ 2 by positivity])
          (Real.exp_pos _).le) hexp_small
      have hmul := mul_le_mul_of_nonneg_right ha_ratio (sq_nonneg a0)
      have hcalc : (a1 ^ 2 + a2 ^ 2) / a0 ^ 2 * Real.exp (-2 * t * gap) * a0 ^ 2 =
          (a1 ^ 2 + a2 ^ 2) * Real.exp (-2 * t * gap) := by field_simp [ha0_pos.ne']
      linarith
    have hY0 : (Yᵀ * Y) 0 0 = Real.exp (2 * t * μ 0) * a0 ^ 2 := hY_diag 0
    calc emin⁻¹ ≤ (Yᵀ * Y) 0 0 + (Yᵀ * Y) 1 1 + (Yᵀ * Y) 2 2 := hemin_le_tr
      _ ≤ Real.exp (2 * t * μ 0) * ((a1 ^ 2 + a2 ^ 2) * Real.exp (-2 * t * gap) + a0 ^ 2) := by
          rw [hY0]; linarith
      _ ≤ Real.exp (2 * t * μ 0) * ((Real.exp δ - 1) * a0 ^ 2 + a0 ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = Real.exp δ * (Real.exp (2 * t * μ 0) * a0 ^ 2) := by ring
  set eb : ℝ := Real.log emax / 2 - (-t * μ 2 + Real.log b2)
  set ea : ℝ := -(Real.log emin / 2) - (t * μ 0 + Real.log a0)
  have heb_nn : 0 ≤ eb := by
    have hlo : Real.exp (-2 * t * μ 2) * b2 ^ 2 ≤ emax := by
      rw [← hH_diag 2]; exact hH22_le_emax
    have hpos_lo : 0 < Real.exp (-2 * t * μ 2) * b2 ^ 2 :=
      mul_pos (Real.exp_pos _) (sq_pos_of_pos hb2_pos)
    have hlog := Real.log_le_log hpos_lo hlo
    rw [Real.log_mul (Real.exp_pos _).ne' (sq_pos_of_pos hb2_pos).ne', Real.log_exp,
      Real.log_pow] at hlog
    dsimp only [eb]; push_cast at hlog; linarith only [hlog]
  have heb_le : eb ≤ δ / 2 := by
    have hpos_lo : 0 < Real.exp (-2 * t * μ 2) * b2 ^ 2 :=
      mul_pos (Real.exp_pos _) (sq_pos_of_pos hb2_pos)
    have hlog := Real.log_le_log hemax_pos hemax_ub
    rw [Real.log_mul (Real.exp_pos _).ne' hpos_lo.ne',
      Real.log_mul (Real.exp_pos _).ne' (sq_pos_of_pos hb2_pos).ne',
      Real.log_exp, Real.log_exp, Real.log_pow] at hlog
    dsimp only [eb]; push_cast at hlog; linarith only [hlog]
  have hea_nn : 0 ≤ ea := by
    have hlo : Real.exp (2 * t * μ 0) * a0 ^ 2 ≤ emin⁻¹ := by
      rw [← hY_diag 0]; exact hY00_le_inv_emin
    have hpos_lo : 0 < Real.exp (2 * t * μ 0) * a0 ^ 2 :=
      mul_pos (Real.exp_pos _) (sq_pos_of_pos ha0_pos)
    have hlog := Real.log_le_log hpos_lo hlo
    rw [Real.log_inv, Real.log_mul (Real.exp_pos _).ne' (sq_pos_of_pos ha0_pos).ne',
      Real.log_exp, Real.log_pow] at hlog
    dsimp only [ea]; push_cast at hlog; linarith only [hlog]
  have hea_le : ea ≤ δ / 2 := by
    have hpos_lo : 0 < Real.exp (2 * t * μ 0) * a0 ^ 2 :=
      mul_pos (Real.exp_pos _) (sq_pos_of_pos ha0_pos)
    have hlog := Real.log_le_log (inv_pos.mpr hemin_pos) hemin_inv_ub
    rw [Real.log_inv, Real.log_mul (Real.exp_pos _).ne' hpos_lo.ne',
      Real.log_mul (Real.exp_pos _).ne' (sq_pos_of_pos ha0_pos).ne',
      Real.log_exp, Real.log_exp, Real.log_pow] at hlog
    dsimp only [ea]; push_cast at hlog; linarith only [hlog]
  have hdist_g : symDistSq x g =
      (1 / 4 : ℝ) * ((Real.log emax) ^ 2 + (Real.log emin) ^ 2 +
        (-(Real.log emax + Real.log emin)) ^ 2) := by
    dsimp only [symDistSq]
    rw [sum_log_sq_three ev hev_pos hev_prod]
  have hdist_1 : symDistSq x 1 = t ^ 2 * (μ 0 ^ 2 + μ 1 ^ 2 + μ 2 ^ 2) :=
    symDistSq_ray_one Q hQ hQdet μ hμ0 t
  change symDistSq x g < symDistSq x 1
  rw [hdist_g, hdist_1]
  have hlmax : Real.log emax = 2 * (-t * μ 2 + Real.log b2 + eb) := by dsimp only [eb]; ring
  have hlmin : Real.log emin = 2 * (-t * μ 0 - Real.log a0 - ea) := by dsimp only [ea]; ring
  have hlmid : -(Real.log emax + Real.log emin) =
      2 * (-t * μ 1 + (Real.log a0 + ea) - (Real.log b2 + eb)) := by
    rw [hlmax, hlmin]; linear_combination 2 * t * hμ0
  rw [hlmid, hlmax, hlmin]
  exact busemann_ray_arith hμ21 hμ10 hbus rfl rfl rfl rfl rfl ht_nn ht_T2
    hea_nn hea_le heb_nn heb_le

/-! ### `Δ'` Busemann divergence when a column of `Q` has a zero coordinate -/

lemma busemann_div_q2zero
    (Δ' : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ'_iso : Nonempty (Δ' ≃* Multiplicative (ℤ × ℤ)))
    (hΔ'_notunip : ¬ ∀ γ ∈ Δ', ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 3 = 0)
    (P : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (hΔ'_diag : ∀ γ ∈ Δ', ∃ d : Fin 3 → ℝ,
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal d)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) (hQ : Qᵀ * Q = 1) (hQk2 : Q k 2 = 0)
    (R : ℝ) :
    ∃ γ ∈ Δ', γ ≠ 1 ∧
      busemann Q ![3, 1, -4]
        (conjSL3 P (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) < R := by
  have hq_norm1 : ∀ j : Fin 3, ∑ m : Fin 3, (Q m j) ^ 2 = 1 := by
    intro j
    have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M j j) hQ
    simpa [Matrix.mul_apply, sq] using this
  obtain ⟨i, j, hij, hik, hjk, hpart⟩ :
      ∃ i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ m : Fin 3, m = i ∨ m = j ∨ m = k := by
    fin_cases k
    · exact ⟨1, 2, by decide, by decide, by decide, fun m => by fin_cases m <;> tauto⟩
    · exact ⟨0, 2, by decide, by decide, by decide, fun m => by fin_cases m <;> tauto⟩
    · exact ⟨0, 1, by decide, by decide, by decide, fun m => by fin_cases m <;> tauto⟩
  set T : ℝ := max 2 ((14 - R) / 6 + 2)
  have hT_ge2 : 2 ≤ T := le_max_left _ _
  obtain ⟨δ, ⟨γ₀, hγ₀Δ', rfl⟩, hδ1, hratio_ij, hratio_kj⟩ :=
    exists_sq_ratio_near_and_small Δ' hΔ'_iso hΔ'_notunip P hΔ'_diag hij hik hjk
      (R := 1) (ε := 1 / 2) (η := Real.exp (-3 * T)) (by norm_num) (by norm_num) (Real.exp_pos _)
  have hδ_mem : γ₀ ^ 2 ∈ Δ' := Δ'.pow_mem hγ₀Δ' 2
  let γ := (γ₀ ^ 2)⁻¹
  have hγ_mem : γ ∈ Δ' := Δ'.inv_mem hδ_mem
  have hγ_ne1 : γ ≠ 1 := inv_ne_one.mpr hδ1
  refine ⟨γ, hγ_mem, hγ_ne1, ?_⟩
  have hd_pos : ∀ m : Fin 3, 0 < diagVal P (γ₀ ^ 2) m := fun m => diagVal_sq_pos P hΔ'_diag hγ₀Δ' m
  set t : Fin 3 → ℝ := fun m => Real.log (diagVal P (γ₀ ^ 2) m)
  have ht_sum : t i + t j + t k = 0 := by
    have hp := diagVal_prod P hΔ'_diag hδ_mem
    have hperm : diagVal P (γ₀ ^ 2) i * diagVal P (γ₀ ^ 2) j * diagVal P (γ₀ ^ 2) k = 1 := by
      rw [← hp]
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij hik hjk ⊢ <;>
        first | exact (hij rfl).elim | exact (hik rfl).elim | exact (hjk rfl).elim | ring
    dsimp only [t]
    rw [← Real.log_mul (hd_pos i).ne' (hd_pos j).ne',
      ← Real.log_mul (mul_pos (hd_pos i) (hd_pos j)).ne' (hd_pos k).ne', hperm, Real.log_one]
  have ht_ij : |t i - t j| < 1 := by
    have h1 : 1 / 2 < diagVal P (γ₀ ^ 2) i / diagVal P (γ₀ ^ 2) j := by
      have := (abs_lt.mp hratio_ij).1; linarith
    have h2 : diagVal P (γ₀ ^ 2) i / diagVal P (γ₀ ^ 2) j < 3 / 2 := by
      have := (abs_lt.mp hratio_ij).2; linarith
    have hsub : t i - t j = Real.log (diagVal P (γ₀ ^ 2) i / diagVal P (γ₀ ^ 2) j) := by
      dsimp only [t]; rw [Real.log_div (hd_pos i).ne' (hd_pos j).ne']
    rw [hsub, abs_lt]
    constructor
    · have he : Real.exp (-1) < 1 / 2 := by
        have : (2 : ℝ) < Real.exp 1 := by
          linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        rw [Real.exp_neg]; exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)).mpr (by linarith)
      have := Real.log_lt_log (Real.exp_pos (-1)) (lt_trans he h1)
      rwa [Real.log_exp] at this
    · have he : (3 / 2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have := Real.log_lt_log (by linarith) (lt_trans h2 he)
      rwa [Real.log_exp] at this
  have ht_kj : t k - t j < -3 * T := by
    have hsub : t k - t j = Real.log (diagVal P (γ₀ ^ 2) k / diagVal P (γ₀ ^ 2) j) := by
      dsimp only [t]; rw [Real.log_div (hd_pos k).ne' (hd_pos j).ne']
    rw [hsub]
    have := Real.log_lt_log (div_pos (hd_pos k) (hd_pos j)) hratio_kj
    rwa [Real.log_exp] at this
  set S : ℝ := t j
  have hS_gt : T - 1 < S := by have := (abs_lt.mp ht_ij).2; linarith
  have hγ_diag : ((conjSL3 P (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) :
      Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal (diagVal P γ) := diagVal_eq P (hΔ'_diag γ hγ_mem)
  have hγinv_diag : (((conjSL3 P (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ))⁻¹ :
      Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal (diagVal P (γ₀ ^ 2)) := by
    rw [← map_inv, ← map_inv]; dsimp only [γ]; rw [inv_inv]
    exact diagVal_eq P (hΔ'_diag (γ₀ ^ 2) hδ_mem)
  have hnorm0 : Real.log (euclidNorm (((conjSL3 P (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ))⁻¹ :
      Matrix.SpecialLinearGroup (Fin 3) ℝ).1.mulVec (fun m => Q m 0))) ≤ S + 1 := by
    rw [hγinv_diag]
    have hle_sq : euclidNorm ((Matrix.diagonal (diagVal P (γ₀ ^ 2))).mulVec (fun m => Q m 0)) ^ 2 ≤
        Real.exp (2 * (S + 1)) := by
      rw [euclidNorm_sq]
      have hdm : ∀ m : Fin 3, (diagVal P (γ₀ ^ 2) m) ^ 2 ≤ Real.exp (2 * (S + 1)) := by
        intro m
        have htm : t m ≤ S + 1 := by
          rcases hpart m with hm | hm | hm
          · rw [hm]; have := (abs_lt.mp ht_ij).2; linarith
          · rw [hm]; linarith
          · rw [hm]; have := (abs_lt.mp ht_ij).1; linarith
        rw [← Real.exp_log (hd_pos m), ← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by dsimp only [t] at htm; push_cast; linarith)
      simp only [dotProduct, Matrix.mulVec_diagonal]
      calc ∑ m : Fin 3, diagVal P (γ₀ ^ 2) m * Q m 0 * (diagVal P (γ₀ ^ 2) m * Q m 0)
          = ∑ m : Fin 3, (diagVal P (γ₀ ^ 2) m) ^ 2 * (Q m 0) ^ 2 := by
            apply Finset.sum_congr rfl; intro m _; ring
        _ ≤ ∑ m : Fin 3, Real.exp (2 * (S + 1)) * (Q m 0) ^ 2 :=
            Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hdm m) (sq_nonneg _)
        _ = Real.exp (2 * (S + 1)) * ∑ m : Fin 3, (Q m 0) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = Real.exp (2 * (S + 1)) := by rw [hq_norm1 0, mul_one]
    have hpos_n : 0 < euclidNorm ((Matrix.diagonal (diagVal P (γ₀ ^ 2))).mulVec (fun m => Q m 0)) := by
      apply euclidNorm_pos_of_ne_zero; intro h0
      have hq0 : (fun m => Q m 0) = 0 := by
        ext m; have := congrFun h0 m; simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at this
        exact (mul_eq_zero.mp this).resolve_left (hd_pos m).ne'
      have h1 := hq_norm1 0; simp [congrFun hq0] at h1
    have hlog := Real.log_le_log (sq_pos_of_pos hpos_n) hle_sq
    rw [Real.log_pow, Real.log_exp] at hlog; push_cast at hlog; linarith
  have hnorm2 : Real.log (euclidNorm (((conjSL3 P (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) :
      Matrix.SpecialLinearGroup (Fin 3) ℝ).1ᵀ.mulVec (fun m => Q m 2))) ≤ -S + 1 := by
    rw [hγ_diag, Matrix.diagonal_transpose]
    have hle_sq : euclidNorm ((Matrix.diagonal (diagVal P γ)).mulVec (fun m => Q m 2)) ^ 2 ≤
        Real.exp (2 * (-S + 1)) := by
      rw [euclidNorm_sq]
      have hdm : ∀ m : Fin 3, (diagVal P γ m) ^ 2 * (Q m 2) ^ 2 ≤
          Real.exp (2 * (-S + 1)) * (Q m 2) ^ 2 := by
        intro m
        rcases hpart m with hm | hm | hm
        · rw [hm, diagVal_inv P hΔ'_diag hδ_mem i, inv_pow, ← Real.exp_log (hd_pos i),
            ← Real.exp_nat_mul, ← Real.exp_neg]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          apply Real.exp_le_exp.mpr
          have := (abs_lt.mp ht_ij).1; dsimp only [t] at this; push_cast; linarith
        · rw [hm, diagVal_inv P hΔ'_diag hδ_mem j, inv_pow, ← Real.exp_log (hd_pos j),
            ← Real.exp_nat_mul, ← Real.exp_neg]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          apply Real.exp_le_exp.mpr; push_cast; linarith
        · rw [hm, hQk2]; simp
      simp only [dotProduct, Matrix.mulVec_diagonal]
      calc ∑ m : Fin 3, diagVal P γ m * Q m 2 * (diagVal P γ m * Q m 2)
          = ∑ m : Fin 3, (diagVal P γ m) ^ 2 * (Q m 2) ^ 2 := by
            apply Finset.sum_congr rfl; intro m _; ring
        _ ≤ ∑ m : Fin 3, Real.exp (2 * (-S + 1)) * (Q m 2) ^ 2 :=
            Finset.sum_le_sum fun m _ => hdm m
        _ = Real.exp (2 * (-S + 1)) * ∑ m : Fin 3, (Q m 2) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = Real.exp (2 * (-S + 1)) := by rw [hq_norm1 2, mul_one]
    have hpos_n : 0 < euclidNorm ((Matrix.diagonal (diagVal P γ)).mulVec (fun m => Q m 2)) := by
      apply euclidNorm_pos_of_ne_zero; intro h0
      have hq2 : (fun m => Q m 2) = 0 := by
        ext m; have := congrFun h0 m; simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at this
        exact (mul_eq_zero.mp this).resolve_left (diagVal_ne_zero P hΔ'_diag hγ_mem m)
      have h1 := hq_norm1 2; simp [congrFun hq2] at h1
    have hlog := Real.log_le_log (sq_pos_of_pos hpos_n) hle_sq
    rw [Real.log_pow, Real.log_exp] at hlog; push_cast at hlog; linarith
  dsimp only [busemann]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hT2 : (14 - R) / 6 + 2 ≤ T := le_max_right _ _
  linarith

lemma busemann_div_q0zero
    (Δ' : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ'_iso : Nonempty (Δ' ≃* Multiplicative (ℤ × ℤ)))
    (hΔ'_notunip : ¬ ∀ γ ∈ Δ', ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 3 = 0)
    (P : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (hΔ'_diag : ∀ γ ∈ Δ', ∃ d : Fin 3 → ℝ,
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal d)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) (hQ : Qᵀ * Q = 1) (hQk0 : Q k 0 = 0)
    (R : ℝ) :
    ∃ γ ∈ Δ', γ ≠ 1 ∧
      busemann Q ![4, -1, -3]
        (conjSL3 P (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) < R := by
  have hq_norm1 : ∀ j : Fin 3, ∑ m : Fin 3, (Q m j) ^ 2 = 1 := by
    intro j
    have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M j j) hQ
    simpa [Matrix.mul_apply, sq] using this
  obtain ⟨i, j, hij, hik, hjk, hpart⟩ :
      ∃ i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ m : Fin 3, m = i ∨ m = j ∨ m = k := by
    fin_cases k
    · exact ⟨1, 2, by decide, by decide, by decide, fun m => by fin_cases m <;> tauto⟩
    · exact ⟨0, 2, by decide, by decide, by decide, fun m => by fin_cases m <;> tauto⟩
    · exact ⟨0, 1, by decide, by decide, by decide, fun m => by fin_cases m <;> tauto⟩
  set T : ℝ := max 2 ((14 - R) / 6 + 2)
  have hT_ge2 : 2 ≤ T := le_max_left _ _
  obtain ⟨δ, ⟨γ₀, hγ₀Δ', rfl⟩, hδ1, hratio_ij, hratio_kj⟩ :=
    exists_sq_ratio_near_and_small Δ' hΔ'_iso hΔ'_notunip P hΔ'_diag hij hik hjk
      (R := 1) (ε := 1 / 2) (η := Real.exp (-3 * T)) (by norm_num) (by norm_num) (Real.exp_pos _)
  have hδ_mem : γ₀ ^ 2 ∈ Δ' := Δ'.pow_mem hγ₀Δ' 2
  refine ⟨γ₀ ^ 2, hδ_mem, hδ1, ?_⟩
  have hd_pos : ∀ m : Fin 3, 0 < diagVal P (γ₀ ^ 2) m := fun m => diagVal_sq_pos P hΔ'_diag hγ₀Δ' m
  set t : Fin 3 → ℝ := fun m => Real.log (diagVal P (γ₀ ^ 2) m)
  have ht_sum : t i + t j + t k = 0 := by
    have hp := diagVal_prod P hΔ'_diag hδ_mem
    have hperm : diagVal P (γ₀ ^ 2) i * diagVal P (γ₀ ^ 2) j * diagVal P (γ₀ ^ 2) k = 1 := by
      rw [← hp]
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij hik hjk ⊢ <;>
        first | exact (hij rfl).elim | exact (hik rfl).elim | exact (hjk rfl).elim | ring
    dsimp only [t]
    rw [← Real.log_mul (hd_pos i).ne' (hd_pos j).ne',
      ← Real.log_mul (mul_pos (hd_pos i) (hd_pos j)).ne' (hd_pos k).ne', hperm, Real.log_one]
  have ht_ij : |t i - t j| < 1 := by
    have h1 : 1 / 2 < diagVal P (γ₀ ^ 2) i / diagVal P (γ₀ ^ 2) j := by
      have := (abs_lt.mp hratio_ij).1; linarith
    have h2 : diagVal P (γ₀ ^ 2) i / diagVal P (γ₀ ^ 2) j < 3 / 2 := by
      have := (abs_lt.mp hratio_ij).2; linarith
    have hsub : t i - t j = Real.log (diagVal P (γ₀ ^ 2) i / diagVal P (γ₀ ^ 2) j) := by
      dsimp only [t]; rw [Real.log_div (hd_pos i).ne' (hd_pos j).ne']
    rw [hsub, abs_lt]
    constructor
    · have he : Real.exp (-1) < 1 / 2 := by
        have : (2 : ℝ) < Real.exp 1 := by
          linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        rw [Real.exp_neg]; exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)).mpr (by linarith)
      have := Real.log_lt_log (Real.exp_pos (-1)) (lt_trans he h1)
      rwa [Real.log_exp] at this
    · have he : (3 / 2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have := Real.log_lt_log (by linarith) (lt_trans h2 he)
      rwa [Real.log_exp] at this
  have ht_kj : t k - t j < -3 * T := by
    have hsub : t k - t j = Real.log (diagVal P (γ₀ ^ 2) k / diagVal P (γ₀ ^ 2) j) := by
      dsimp only [t]; rw [Real.log_div (hd_pos k).ne' (hd_pos j).ne']
    rw [hsub]
    have := Real.log_lt_log (div_pos (hd_pos k) (hd_pos j)) hratio_kj
    rwa [Real.log_exp] at this
  set S : ℝ := t j
  have hS_gt : T - 1 < S := by have := (abs_lt.mp ht_ij).2; linarith
  have hδ_diag : ((conjSL3 P (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (γ₀ ^ 2)) :
      Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal (diagVal P (γ₀ ^ 2)) := diagVal_eq P (hΔ'_diag (γ₀ ^ 2) hδ_mem)
  have hδinv_diag : (((conjSL3 P (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (γ₀ ^ 2)))⁻¹ :
      Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal (diagVal P (γ₀ ^ 2)⁻¹) := by
    rw [← map_inv, ← map_inv]; exact diagVal_eq P (hΔ'_diag _ (Δ'.inv_mem hδ_mem))
  have hnorm0 : Real.log (euclidNorm (((conjSL3 P (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (γ₀ ^ 2)))⁻¹ :
      Matrix.SpecialLinearGroup (Fin 3) ℝ).1.mulVec (fun m => Q m 0))) ≤ -S + 1 := by
    rw [hδinv_diag]
    have hle_sq : euclidNorm ((Matrix.diagonal (diagVal P (γ₀ ^ 2)⁻¹)).mulVec (fun m => Q m 0)) ^ 2 ≤
        Real.exp (2 * (-S + 1)) := by
      rw [euclidNorm_sq]
      have hdm : ∀ m : Fin 3, (diagVal P (γ₀ ^ 2)⁻¹ m) ^ 2 * (Q m 0) ^ 2 ≤
          Real.exp (2 * (-S + 1)) * (Q m 0) ^ 2 := by
        intro m
        rcases hpart m with hm | hm | hm
        · rw [hm, diagVal_inv P hΔ'_diag hδ_mem i, inv_pow, ← Real.exp_log (hd_pos i),
            ← Real.exp_nat_mul, ← Real.exp_neg]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          apply Real.exp_le_exp.mpr
          have := (abs_lt.mp ht_ij).1; dsimp only [t] at this; push_cast; linarith
        · rw [hm, diagVal_inv P hΔ'_diag hδ_mem j, inv_pow, ← Real.exp_log (hd_pos j),
            ← Real.exp_nat_mul, ← Real.exp_neg]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          apply Real.exp_le_exp.mpr; push_cast; linarith
        · rw [hm, hQk0]; simp
      simp only [dotProduct, Matrix.mulVec_diagonal]
      calc ∑ m : Fin 3, diagVal P (γ₀ ^ 2)⁻¹ m * Q m 0 * (diagVal P (γ₀ ^ 2)⁻¹ m * Q m 0)
          = ∑ m : Fin 3, (diagVal P (γ₀ ^ 2)⁻¹ m) ^ 2 * (Q m 0) ^ 2 := by
            apply Finset.sum_congr rfl; intro m _; ring
        _ ≤ ∑ m : Fin 3, Real.exp (2 * (-S + 1)) * (Q m 0) ^ 2 :=
            Finset.sum_le_sum fun m _ => hdm m
        _ = Real.exp (2 * (-S + 1)) * ∑ m : Fin 3, (Q m 0) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = Real.exp (2 * (-S + 1)) := by rw [hq_norm1 0, mul_one]
    have hpos_n : 0 < euclidNorm ((Matrix.diagonal (diagVal P (γ₀ ^ 2)⁻¹)).mulVec (fun m => Q m 0)) := by
      apply euclidNorm_pos_of_ne_zero; intro h0
      have hq0 : (fun m => Q m 0) = 0 := by
        ext m; have := congrFun h0 m; simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at this
        exact (mul_eq_zero.mp this).resolve_left (diagVal_ne_zero P hΔ'_diag (Δ'.inv_mem hδ_mem) m)
      have h1 := hq_norm1 0; simp [congrFun hq0] at h1
    have hlog := Real.log_le_log (sq_pos_of_pos hpos_n) hle_sq
    rw [Real.log_pow, Real.log_exp] at hlog; push_cast at hlog; linarith
  have hnorm2 : Real.log (euclidNorm (((conjSL3 P (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (γ₀ ^ 2))) :
      Matrix.SpecialLinearGroup (Fin 3) ℝ).1ᵀ.mulVec (fun m => Q m 2))) ≤ S + 1 := by
    rw [hδ_diag, Matrix.diagonal_transpose]
    have hle_sq : euclidNorm ((Matrix.diagonal (diagVal P (γ₀ ^ 2))).mulVec (fun m => Q m 2)) ^ 2 ≤
        Real.exp (2 * (S + 1)) := by
      rw [euclidNorm_sq]
      have hdm : ∀ m : Fin 3, (diagVal P (γ₀ ^ 2) m) ^ 2 ≤ Real.exp (2 * (S + 1)) := by
        intro m
        have htm : t m ≤ S + 1 := by
          rcases hpart m with hm | hm | hm
          · rw [hm]; have := (abs_lt.mp ht_ij).2; linarith
          · rw [hm]; linarith
          · rw [hm]; have := (abs_lt.mp ht_ij).1; linarith
        rw [← Real.exp_log (hd_pos m), ← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by dsimp only [t] at htm; push_cast; linarith)
      simp only [dotProduct, Matrix.mulVec_diagonal]
      calc ∑ m : Fin 3, diagVal P (γ₀ ^ 2) m * Q m 2 * (diagVal P (γ₀ ^ 2) m * Q m 2)
          = ∑ m : Fin 3, (diagVal P (γ₀ ^ 2) m) ^ 2 * (Q m 2) ^ 2 := by
            apply Finset.sum_congr rfl; intro m _; ring
        _ ≤ ∑ m : Fin 3, Real.exp (2 * (S + 1)) * (Q m 2) ^ 2 :=
            Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hdm m) (sq_nonneg _)
        _ = Real.exp (2 * (S + 1)) * ∑ m : Fin 3, (Q m 2) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = Real.exp (2 * (S + 1)) := by rw [hq_norm1 2, mul_one]
    have hpos_n : 0 < euclidNorm ((Matrix.diagonal (diagVal P (γ₀ ^ 2))).mulVec (fun m => Q m 2)) := by
      apply euclidNorm_pos_of_ne_zero; intro h0
      have hq2 : (fun m => Q m 2) = 0 := by
        ext m; have := congrFun h0 m; simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at this
        exact (mul_eq_zero.mp this).resolve_left (hd_pos m).ne'
      have h1 := hq_norm1 2; simp [congrFun hq2] at h1
    have hlog := Real.log_le_log (sq_pos_of_pos hpos_n) hle_sq
    rw [Real.log_pow, Real.log_exp] at hlog; push_cast at hlog; linarith
  dsimp only [busemann]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hT2 : (14 - R) / 6 + 2 ≤ T := le_max_right _ _
  linarith

end Z2Z2.SymSpaceAux
