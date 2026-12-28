/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Linear.Z2FreeZ.Barriers.LatticeUtil
public import Order.Linear.Z2FreeZ.Barriers.Statement
public import Order.Linear.Z2FreeZ.Barriers.SymSpaceAux

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric space `SL₃(ℝ)/SO(3)` rank-2 Busemann and Dirichlet half-space barrier (Theorem 7)

Proves **Theorem 7 (`sl3_int_symmetric_space_dirichlet_barrier`)**: for every non-unipotent
`Δ ≅ ℤ² ≤ SL₃(ℤ)` diagonalized by `P : GL₃(ℝ)`, every finite-index subgroup `Δ' ≤ Δ`, and every
`B ∈ SL₃(ℝ)` with a real eigenvalue `λ` with `|λ| ≠ 1`, there exist `Q ∈ SO(3)` and a strictly
decreasing trace-zero Weyl direction `μ` (`μ ∈ {![3, 1, -4], ![4, -1, -3]}`) at which both
`busemann Q μ (Bt^N) → -∞` and `inf_{γ ∈ Δ' \ {1}} busemann Q μ γ̃ = -∞`, forcing Dirichlet
half-space overlap `symDistSq x (Bt^N) < symDistSq x 1 ∧ symDistSq x γ̃ < symDistSq x 1` along
the geodesic ray `x_t = Q * diag(exp(t μ))`.

Note: this geometric barrier is closely related to Dey–Hurtado's minimality of Zariski-dense
subgroups containing `ℤ²` on the Furstenberg boundary (IMRN 2025, `arXiv:2405.10209`, Thm 1.4 / 5.1).
-/

@[expose] public section

namespace Z2Z2.SymSpaceBarrier

open Matrix Polynomial Z2Z Z2Z.Dichotomy Z2Z.RankOne Z2Z2 Z2Z2.LatticeUtil Z2Z2.SymSpaceAux

/-- Given `(Q, μ)` with both `Bt^N` and `Δ'` Busemann functions diverging to `-∞`, Dirichlet
half-space overlap follows immediately from `eventually_symDistSq_lt_of_busemann_neg`. -/
private lemma finish_from_busemann
    (Δ' : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (P : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (Bt : Matrix.SpecialLinearGroup (Fin 3) ℝ)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (μ : Fin 3 → ℝ)
    (hQ : Qᵀ * Q = 1) (hQdet : Q.det = 1)
    (hμ21 : μ 2 < μ 1) (hμ10 : μ 1 < μ 0) (hμ0 : μ 0 + μ 1 + μ 2 = 0)
    (hB_div : ∀ R : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → busemann Q μ (Bt ^ N) < R)
    (hΔ_div : ∀ R : ℝ, ∃ γ ∈ Δ', γ ≠ 1 ∧
      busemann Q μ (conjSL3 P (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) < R) :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (μ : Fin 3 → ℝ),
      Qᵀ * Q = 1 ∧ μ 2 < μ 1 ∧ μ 1 < μ 0 ∧ μ 0 + μ 1 + μ 2 = 0 ∧
      (∀ R : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → busemann Q μ (Bt ^ N) < R) ∧
      (∀ R : ℝ, ∃ γ ∈ Δ', γ ≠ 1 ∧
        busemann Q μ (conjSL3 P (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) < R) ∧
      (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∃ γ ∈ Δ', γ ≠ 1 ∧ ∃ x : Matrix.SpecialLinearGroup (Fin 3) ℝ,
          symDistSq x (Bt ^ N) < symDistSq x 1 ∧
          symDistSq x (conjSL3 P (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) <
            symDistSq x 1) := by
  refine ⟨Q, μ, hQ, hμ21, hμ10, hμ0, hB_div, hΔ_div, ?_⟩
  obtain ⟨N₀, hN₀⟩ := hB_div 0
  obtain ⟨γ, hγΔ', hγ1, hγ_neg⟩ := hΔ_div 0
  obtain ⟨Tγ, hTγ⟩ := eventually_symDistSq_lt_of_busemann_neg Q hQ hQdet μ hμ21 hμ10 hμ0
    (conjSL3 P (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) hγ_neg
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨TB, hTB⟩ := eventually_symDistSq_lt_of_busemann_neg Q hQ hQdet μ hμ21 hμ10 hμ0
    (Bt ^ N) (hN₀ N hN)
  set t := max TB Tγ
  exact ⟨γ, hγΔ', hγ1, rayPoint Q hQdet μ hμ0 t, hTB t (le_max_left _ _), hTγ t (le_max_right _ _)⟩

/-- Case 1 (`‖z₁‖ ≤ 1`): the unique largest-modulus root `z₀` is real (`|λ₀| > 1`), so picking
`q0` as a unit `λ₀`-eigenvector of `Bt` and `q2 ⊥ q0` with a zero coordinate gives simultaneous
Busemann divergence along `μ = ![3, 1, -4]`. -/
private lemma symspace_case_mid_le_one
    (Δ' : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ'_iso : Nonempty (Δ' ≃* Multiplicative (ℤ × ℤ)))
    (hΔ'_notunip : ¬ ∀ γ ∈ Δ', ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 3 = 0)
    (P : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (hΔ'_diag : ∀ γ ∈ Δ', ∃ d : Fin 3 → ℝ,
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal d)
    (Bt : Matrix.SpecialLinearGroup (Fin 3) ℝ)
    (z₀ z₁ z₂ : ℂ)
    (hfac : ((Bt : Matrix (Fin 3) (Fin 3) ℝ).charpoly).map (algebraMap ℝ ℂ) =
      (X - C z₀) * (X - C z₁) * (X - C z₂))
    (hz0_gt1 : 1 < ‖z₀‖) (hz1_le1 : ‖z₁‖ ≤ 1) (hz2_lt1 : ‖z₂‖ < 1) :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (μ : Fin 3 → ℝ),
      Qᵀ * Q = 1 ∧ μ 2 < μ 1 ∧ μ 1 < μ 0 ∧ μ 0 + μ 1 + μ 2 = 0 ∧
      (∀ R : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → busemann Q μ (Bt ^ N) < R) ∧
      (∀ R : ℝ, ∃ γ ∈ Δ', γ ≠ 1 ∧
        busemann Q μ (conjSL3 P (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) < R) ∧
      (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∃ γ ∈ Δ', γ ≠ 1 ∧ ∃ x : Matrix.SpecialLinearGroup (Fin 3) ℝ,
          symDistSq x (Bt ^ N) < symDistSq x 1 ∧
          symDistSq x (conjSL3 P (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) <
            symDistSq x 1) := by
  let pR : Polynomial ℝ := (Bt : Matrix (Fin 3) (Fin 3) ℝ).charpoly
  let pC : Polynomial ℂ := pR.map (algebraMap ℝ ℂ)
  have hconj_root : ∀ z : ℂ, pC.eval z = 0 → pC.eval (star z) = 0 := by
    intro z hz
    have h1 : pC.eval (star z) = star (pC.eval z) := by
      dsimp only [pC]; rw [Polynomial.eval_map, Polynomial.eval_map]
      change Polynomial.eval₂ (algebraMap ℝ ℂ) (starRingEnd ℂ z) pR =
        starRingEnd ℂ (Polynomial.eval₂ (algebraMap ℝ ℂ) z pR)
      rw [Polynomial.hom_eval₂]; congr 1; ext r; simp
    rw [h1, hz, star_zero]
  have hz0_real : z₀.im = 0 := by
    have hz0_root : pC.eval z₀ = 0 := by dsimp only [pC, pR]; rw [hfac]; simp
    have hsz_root := hconj_root z₀ hz0_root
    dsimp only [pC, pR] at hsz_root; rw [hfac] at hsz_root
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero] at hsz_root
    have hsz_eq : star z₀ = z₀ := by
      rcases hsz_root with (h | h) | h
      · exact h
      · exfalso; have := congrArg norm h
        simp only [Complex.star_def, Complex.norm_conj] at this; linarith
      · exfalso; have := congrArg norm h
        simp only [Complex.star_def, Complex.norm_conj] at this; linarith
    have := congrArg Complex.im hsz_eq
    simp only [Complex.star_def, Complex.conj_im] at this; linarith
  set r₀ : ℝ := z₀.re
  have hz0_eq : z₀ = (r₀ : ℂ) := Complex.ext rfl (by simp [hz0_real])
  have hr₀_abs : 1 < |r₀| := by simpa [hz0_eq, Complex.norm_real] using hz0_gt1
  have hr₀_ne : r₀ ≠ 0 := by intro h0; rw [h0, abs_zero] at hr₀_abs; linarith
  have hr₀_root : pR.eval r₀ = 0 := by
    have hC : pC.eval (r₀ : ℂ) = 0 := by dsimp only [pC, pR]; rw [← hz0_eq, hfac]; simp
    have hmap : ((pR.eval r₀ : ℝ) : ℂ) = pC.eval (r₀ : ℂ) := by
      dsimp only [pC]
      rw [Polynomial.eval_map]
      exact Polynomial.hom_eval₂ pR (RingHom.id ℝ) (algebraMap ℝ ℂ) r₀
    exact_mod_cast hmap.trans hC
  have hdet0 : (Matrix.scalar (Fin 3) r₀ - (Bt : Matrix (Fin 3) (Fin 3) ℝ)).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact hr₀_root
  have hsc : Matrix.scalar (Fin 3) r₀ = r₀ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [hsc] at hdet0
  obtain ⟨v0, hv0_ne, hv0_mul⟩ := exists_mulVec_eq_zero_of_det_eq_zero hdet0
  have hv0_eig : (Bt : Matrix (Fin 3) (Fin 3) ℝ).mulVec v0 = r₀ • v0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv0_mul
    exact (sub_eq_zero.mp hv0_mul).symm
  let q0 : Fin 3 → ℝ := (euclidNorm v0)⁻¹ • v0
  have hq0_norm : dotProduct q0 q0 = 1 := by
    rw [← euclidNorm_sq, euclidNorm_smul,
      abs_of_pos (inv_pos.mpr (euclidNorm_pos_of_ne_zero hv0_ne)),
      inv_mul_cancel₀ (euclidNorm_pos_of_ne_zero hv0_ne).ne', one_pow]
  have hq0_eig : (Bt : Matrix (Fin 3) (Fin 3) ℝ).mulVec q0 = r₀ • q0 := by
    dsimp only [q0]; rw [Matrix.mulVec_smul, hv0_eig, smul_comm]
  obtain ⟨q2, k, hq2_norm, hq02, hq2k0⟩ := exists_unit_perp_with_zero_coord q0
  let q1 := crossR q2 q0
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ![q0, q1, q2] j i
  obtain ⟨hQTQ, hQdet, hQcol0, hQcol2⟩ := complete_so3_frame hq0_norm hq2_norm hq02
  have hQQT : Q * Qᵀ = 1 := by
    have hunit : IsUnit Q.det := by rw [hQdet]; exact isUnit_one
    rw [← Matrix.inv_eq_left_inv hQTQ]; exact Matrix.mul_nonsing_inv Q hunit
  set S : Matrix (Fin 3) (Fin 3) ℝ := Qᵀ * (Bt : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * Q
  have hS_row0 : S 0 0 = r₀ ∧ S 0 1 = 0 ∧ S 0 2 = 0 := by
    have hST_col0 : ∀ i : Fin 3, (Qᵀ * (Bt : Matrix (Fin 3) (Fin 3) ℝ) * Q) i 0 =
        r₀ * (1 : Matrix (Fin 3) (Fin 3) ℝ) i 0 := by
      intro i
      have hcol0 : ∀ r : Fin 3, ((Bt : Matrix (Fin 3) (Fin 3) ℝ) * Q) r 0 = r₀ * Q r 0 := by
        intro r
        have h1 := congrFun hq0_eig r
        have hQx : ∀ x : Fin 3, Q x 0 = q0 x := congrFun hQcol0
        simp only [Matrix.mul_apply, hQx]
        simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using h1
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, hcol0]
      have hsum : ∑ x : Fin 3, Qᵀ i x * (r₀ * Q x 0) = r₀ * (Qᵀ * Q) i 0 := by
        simp only [Matrix.mul_apply, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
      rw [hsum, hQTQ]
    have hST : Sᵀ = Qᵀ * (Bt : Matrix (Fin 3) (Fin 3) ℝ) * Q := by
      dsimp only [S]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
    refine ⟨?_, ?_, ?_⟩
    · have := hST_col0 0; rw [← hST] at this; simpa using this
    · have := hST_col0 1; rw [← hST] at this; simpa using this
    · have := hST_col0 2; rw [← hST] at this; simpa using this
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => S i.succ j.succ
  have hS_char : S.charpoly = pR := by
    dsimp only [S, pR]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQQT, Matrix.one_mul,
      Matrix.charpoly_transpose]
  have hM2_char : (X - C r₀) * M₂.charpoly = pR := by
    rw [← hS_char]
    conv_rhs => rw [Matrix.charpoly, Matrix.det_fin_three]
    conv_lhs => rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, hS_row0.1, hS_row0.2.1,
      hS_row0.2.2, M₂, Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue,
      ne_eq, Fin.reduceEq, not_false_eq_true, map_zero, neg_zero, mul_zero, zero_mul, sub_zero,
      add_zero]
    ring
  have hM2_facC : M₂.charpoly.map (algebraMap ℝ ℂ) = (X - C z₁) * (X - C z₂) := by
    have h1 : (X - C z₀) * (M₂.charpoly.map (algebraMap ℝ ℂ)) =
        (X - C z₀) * ((X - C z₁) * (X - C z₂)) := by
      have hmap := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hM2_char
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at hmap
      have hCr : (algebraMap ℝ ℂ) r₀ = z₀ := hz0_eq.symm
      rw [hCr] at hmap
      rw [hmap, hfac, mul_assoc]
    exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero z₀) h1
  have hM2_expC : M₂.charpoly.map (algebraMap ℝ ℂ) =
      X ^ 2 - C ((M₂ 0 0 + M₂ 1 1 : ℝ) : ℂ) * X +
        C ((M₂ 0 0 * M₂ 1 1 - M₂ 0 1 * M₂ 1 0 : ℝ) : ℂ) := by
    have h2 : M₂.charpoly =
        X ^ 2 - C (M₂ 0 0 + M₂ 1 1) * X + C (M₂ 0 0 * M₂ 1 1 - M₂ 0 1 * M₂ 1 0) := by
      rw [Matrix.charpoly, Matrix.det_fin_two]
      simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, Fin.isValue, ne_eq,
        Fin.reduceEq, not_false_eq_true, map_add, map_sub, map_mul]
      ring
    rw [h2]; simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]
  have hM2_tr : ((M₂ 0 0 + M₂ 1 1 : ℝ) : ℂ) = z₁ + z₂ := by
    have h1 := congrArg (fun q : Polynomial ℂ => q.coeff 1) (hM2_expC.symm.trans hM2_facC)
    have hR : ((X - C z₁) * (X - C z₂)).coeff 1 = -(z₁ + z₂) := by
      have : (X - C z₁) * (X - C z₂) = X ^ 2 - C (z₁ + z₂) * X + C (z₁ * z₂) := by
        simp only [map_add, map_mul]; ring
      rw [this]
      simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    rw [hR] at h1
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h1
    norm_num at h1
    push_cast; linear_combination -h1
  have hM2_det : ((M₂ 0 0 * M₂ 1 1 - M₂ 0 1 * M₂ 1 0 : ℝ) : ℂ) = z₁ * z₂ := by
    have h0 := congrArg (fun q : Polynomial ℂ => q.coeff 0) (hM2_expC.symm.trans hM2_facC)
    have hR : ((X - C z₁) * (X - C z₂)).coeff 0 = z₁ * z₂ := by
      have : (X - C z₁) * (X - C z₂) = X ^ 2 - C (z₁ + z₂) * X + C (z₁ * z₂) := by
        simp only [map_add, map_mul]; ring
      rw [this]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    rw [hR] at h0
    simpa [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using h0
  have hM2_simple : z₁ = z₂ → ‖z₁‖ < 1 := by intro heq; rw [← heq] at hz2_lt1; exact hz2_lt1
  obtain ⟨C, hC_pos, hM2_bdd⟩ :=
    pow_entries_bounded_fin2 M₂ z₁ z₂ hM2_tr hM2_det hz1_le1 hz2_lt1.le hM2_simple
  have hSpow_col2 : ∀ N : ℕ,
      (S ^ N) 0 2 = 0 ∧ (S ^ N) 1 2 = (M₂ ^ N) 0 1 ∧ (S ^ N) 2 2 = (M₂ ^ N) 1 1 := by
    have hblock : ∀ N : ℕ, (S ^ N) 0 1 = 0 ∧ (S ^ N) 0 2 = 0 ∧
        ∀ i j : Fin 2, (S ^ N) i.succ j.succ = (M₂ ^ N) i j := by
      intro N; induction N with
      | zero =>
        refine ⟨by simp, by simp, fun i j => ?_⟩
        fin_cases i <;> fin_cases j <;> simp
      | succ N ih =>
        rw [pow_succ, pow_succ]
        refine ⟨?_, ?_, fun i j => ?_⟩
        · simp [Matrix.mul_apply, Fin.sum_univ_three, ih.1, ih.2.1, hS_row0.2.1]
        · simp [Matrix.mul_apply, Fin.sum_univ_three, ih.1, ih.2.1, hS_row0.2.2]
        · simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, hS_row0.2.1,
            hS_row0.2.2, mul_zero, zero_add]
          have h1 : (S ^ N) i.succ 1 = (M₂ ^ N) i 0 := ih.2.2 i 0
          have h2 : (S ^ N) i.succ 2 = (M₂ ^ N) i 1 := ih.2.2 i 1
          have h0j : S 0 j.succ = 0 := by fin_cases j <;> simp [hS_row0.2.1, hS_row0.2.2]
          rw [h0j, mul_zero, zero_add, h1, h2]; rfl
    intro N; exact ⟨(hblock N).2.1, (hblock N).2.2 0 1, (hblock N).2.2 1 1⟩
  refine finish_from_busemann Δ' P Bt Q ![3, 1, -4] hQTQ hQdet (by norm_num) (by norm_num)
    (by norm_num) (fun R => ?_)
    (busemann_div_q2zero Δ' hΔ'_iso hΔ'_notunip P hΔ'_diag Q k hQTQ
      ((congrFun hQcol2 k).trans hq2k0))
  have hlog_r₀ : 0 < Real.log |r₀| := Real.log_pos hr₀_abs
  set N₀ : ℕ := Nat.ceil ((10 * Real.log (2 * C) - R) / (4 * Real.log |r₀|)) + 1
  refine ⟨N₀, fun N hN => ?_⟩
  have hq0_inv_pow : ∀ n : ℕ, (((Bt ^ n)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ).mulVec q0 = (r₀⁻¹) ^ n • q0 := by
    have h1 : (((Bt⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ)).mulVec q0 = r₀⁻¹ • q0 := by
      have hmul : ((Bt⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
          (Bt : Matrix (Fin 3) (Fin 3) ℝ) = 1 := congrArg Subtype.val (inv_mul_cancel Bt)
      have h2 := congrArg ((Bt⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ).mulVec hq0_eig
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Matrix.mulVec_smul] at h2
      have h3 := congrArg (fun v => r₀⁻¹ • v) h2.symm
      simpa [smul_smul, inv_mul_cancel₀ hr₀_ne] using h3
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hstep : (Bt ^ (n + 1))⁻¹ = Bt⁻¹ * (Bt ^ n)⁻¹ := by
        rw [← inv_pow, pow_succ', inv_pow]
      rw [hstep, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, ih,
        Matrix.mulVec_smul, h1, smul_smul, pow_succ]
  have hnorm0_eq : Real.log (euclidNorm ((((Bt ^ N)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ).mulVec (fun i => Q i 0))) = -(N : ℝ) * Real.log |r₀| := by
    rw [hQcol0, hq0_inv_pow N, euclidNorm_smul]
    have hq0_e : euclidNorm q0 = 1 := by
      have := euclidNorm_sq q0; rw [hq0_norm] at this
      have hnn : 0 ≤ euclidNorm q0 := Real.sqrt_nonneg _; nlinarith
    rw [hq0_e, mul_one, abs_pow, abs_inv, Real.log_pow, Real.log_inv]; ring
  have hnorm2_le : Real.log (euclidNorm (((Bt ^ N : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec (fun i => Q i 2))) ≤ Real.log (2 * C) := by
    have hS_pow_all : ∀ n : ℕ, S ^ n = Qᵀ * ((Bt ^ n : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ)ᵀ * Q := by
      intro n; induction n with
      | zero =>
        rw [pow_zero, pow_zero, Matrix.SpecialLinearGroup.coe_one, Matrix.transpose_one,
          Matrix.mul_one, hQTQ]
      | succ n ih =>
        rw [pow_succ, ih, pow_succ, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul]
        dsimp only [S]
        calc Qᵀ * ((Bt ^ n : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
              Q * (Qᵀ * (Bt : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * Q)
            = Qᵀ * (((Bt ^ n : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
                (Q * Qᵀ) * (Bt : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) * Q := by simp only [Matrix.mul_assoc]
          _ = Qᵀ * ((Bt : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
                ((Bt ^ n : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
                  Matrix (Fin 3) (Fin 3) ℝ)ᵀ) * Q := by
              rw [hQQT, Matrix.mul_one]
              have hcomm : ((Bt ^ n : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
                    Matrix (Fin 3) (Fin 3) ℝ) * (Bt : Matrix (Fin 3) (Fin 3) ℝ) =
                  (Bt : Matrix (Fin 3) (Fin 3) ℝ) *
                    ((Bt ^ n : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
                rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul,
                  ← pow_succ, pow_succ']
              have hcommT := congrArg Matrix.transpose hcomm
              simp only [Matrix.transpose_mul] at hcommT
              rw [hcommT]
    have hS_pow := hS_pow_all N
    set w : Fin 3 → ℝ := ((Bt ^ N : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec (fun i => Q i 2)
    have hw_ne : w ≠ 0 := by
      intro h0
      have hq2_ne : (fun i => Q i 2) ≠ 0 := by
        intro h; rw [hQcol2] at h; rw [h, dotProduct_zero] at hq2_norm; norm_num at hq2_norm
      apply hq2_ne
      have hmul : (((Bt ^ N)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
          ((Bt ^ N : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 := by
        rw [← Matrix.transpose_mul]
        have : ((Bt ^ N : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
            (((Bt ^ N)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
          congrArg Subtype.val (mul_inv_cancel (Bt ^ N))
        rw [this, Matrix.transpose_one]
      have := congrArg (((Bt ^ N)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec h0
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this
    have hQw : Qᵀ.mulVec w = fun i => (S ^ N) i 2 := by
      ext i; dsimp only [w]
      rw [Matrix.mulVec_mulVec, hS_pow]
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hnorm_eq : euclidNorm w ^ 2 = ((S ^ N) 0 2) ^ 2 + ((S ^ N) 1 2) ^ 2 + ((S ^ N) 2 2) ^ 2 := by
      rw [euclidNorm_sq]
      have hQpres : dotProduct (Qᵀ.mulVec w) (Qᵀ.mulVec w) = dotProduct w w := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
          Matrix.mulVec_mulVec, hQQT, Matrix.one_mulVec]
      rw [← hQpres, hQw, dotProduct, Fin.sum_univ_three]; ring
    have hle_sq : euclidNorm w ^ 2 ≤ (2 * C) ^ 2 := by
      rw [hnorm_eq, (hSpow_col2 N).1, (hSpow_col2 N).2.1, (hSpow_col2 N).2.2]
      have h1 : ((M₂ ^ N) 0 1) ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg ((M₂ ^ N) 0 1)]) (hM2_bdd N 0 1)
      have h2 : ((M₂ ^ N) 1 1) ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg ((M₂ ^ N) 1 1)]) (hM2_bdd N 1 1)
      nlinarith
    have hle : euclidNorm w ≤ 2 * C := by nlinarith [euclidNorm_pos_of_ne_zero hw_ne]
    exact Real.log_le_log (euclidNorm_pos_of_ne_zero hw_ne) hle
  dsimp only [busemann]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [hnorm0_eq]
  have hN_gt : (10 * Real.log (2 * C) - R) / (4 * Real.log |r₀|) < (N : ℝ) := by
    have h1 : (Nat.ceil ((10 * Real.log (2 * C) - R) / (4 * Real.log |r₀|)) : ℝ) < (N : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil ((10 * Real.log (2 * C) - R) / (4 * Real.log |r₀|)) < N)
    linarith [Nat.le_ceil ((10 * Real.log (2 * C) - R) / (4 * Real.log |r₀|))]
  have hN_mul : 10 * Real.log (2 * C) - R < (N : ℝ) * (4 * Real.log |r₀|) :=
    (div_lt_iff₀ (by positivity)).mp hN_gt
  linarith

/-- Case 2 (`1 < ‖z₁‖`): the unique smallest-modulus root `z₂` is real (`|λ₂| < 1`), so picking
`q2` as a unit `λ₂`-eigenvector of `Btᵀ` and `q0 ⊥ q2` with a zero coordinate gives simultaneous
Busemann divergence along `μ = ![4, -1, -3]`. -/
private lemma symspace_case_mid_gt_one
    (Δ' : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ'_iso : Nonempty (Δ' ≃* Multiplicative (ℤ × ℤ)))
    (hΔ'_notunip : ¬ ∀ γ ∈ Δ', ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 3 = 0)
    (P : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (hΔ'_diag : ∀ γ ∈ Δ', ∃ d : Fin 3 → ℝ,
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal d)
    (Bt : Matrix.SpecialLinearGroup (Fin 3) ℝ)
    (z₀ z₁ z₂ : ℂ)
    (hfac : ((Bt : Matrix (Fin 3) (Fin 3) ℝ).charpoly).map (algebraMap ℝ ℂ) =
      (X - C z₀) * (X - C z₁) * (X - C z₂))
    (hz_prod : z₀ * z₁ * z₂ = 1)
    (hz0_gt1 : 1 < ‖z₀‖) (hz1_gt1 : 1 < ‖z₁‖) (hz2_lt1 : ‖z₂‖ < 1) :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (μ : Fin 3 → ℝ),
      Qᵀ * Q = 1 ∧ μ 2 < μ 1 ∧ μ 1 < μ 0 ∧ μ 0 + μ 1 + μ 2 = 0 ∧
      (∀ R : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → busemann Q μ (Bt ^ N) < R) ∧
      (∀ R : ℝ, ∃ γ ∈ Δ', γ ≠ 1 ∧
        busemann Q μ (conjSL3 P (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) < R) ∧
      (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∃ γ ∈ Δ', γ ≠ 1 ∧ ∃ x : Matrix.SpecialLinearGroup (Fin 3) ℝ,
          symDistSq x (Bt ^ N) < symDistSq x 1 ∧
          symDistSq x (conjSL3 P (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) <
            symDistSq x 1) := by
  let pR : Polynomial ℝ := (Bt : Matrix (Fin 3) (Fin 3) ℝ).charpoly
  let pC : Polynomial ℂ := pR.map (algebraMap ℝ ℂ)
  have hconj_root : ∀ z : ℂ, pC.eval z = 0 → pC.eval (star z) = 0 := by
    intro z hz
    have h1 : pC.eval (star z) = star (pC.eval z) := by
      dsimp only [pC]; rw [Polynomial.eval_map, Polynomial.eval_map]
      change Polynomial.eval₂ (algebraMap ℝ ℂ) (starRingEnd ℂ z) pR =
        starRingEnd ℂ (Polynomial.eval₂ (algebraMap ℝ ℂ) z pR)
      rw [Polynomial.hom_eval₂]; congr 1; ext r; simp
    rw [h1, hz, star_zero]
  have hz2_real : z₂.im = 0 := by
    have hz2_root : pC.eval z₂ = 0 := by dsimp only [pC, pR]; rw [hfac]; simp
    have hsz_root := hconj_root z₂ hz2_root
    dsimp only [pC, pR] at hsz_root; rw [hfac] at hsz_root
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero] at hsz_root
    have hsz_eq : star z₂ = z₂ := by
      rcases hsz_root with (h | h) | h
      · exfalso; have := congrArg norm h
        simp only [Complex.star_def, Complex.norm_conj] at this; linarith
      · exfalso; have := congrArg norm h
        simp only [Complex.star_def, Complex.norm_conj] at this; linarith
      · exact h
    have := congrArg Complex.im hsz_eq
    simp only [Complex.star_def, Complex.conj_im] at this; linarith
  set r₂ : ℝ := z₂.re
  have hz2_eq : z₂ = (r₂ : ℂ) := Complex.ext rfl (by simp [hz2_real])
  have hr₂_abs : |r₂| < 1 := by simpa [hz2_eq, Complex.norm_real] using hz2_lt1
  have hr₂_ne : r₂ ≠ 0 := by
    intro h0; rw [h0] at hz2_eq
    rw [hz2_eq, Complex.ofReal_zero, mul_zero] at hz_prod; exact zero_ne_one hz_prod
  have hr₂_root : pR.eval r₂ = 0 := by
    have hC : pC.eval (r₂ : ℂ) = 0 := by dsimp only [pC, pR]; rw [← hz2_eq, hfac]; simp
    have hmap : ((pR.eval r₂ : ℝ) : ℂ) = pC.eval (r₂ : ℂ) := by
      dsimp only [pC]
      rw [Polynomial.eval_map]
      exact Polynomial.hom_eval₂ pR (RingHom.id ℝ) (algebraMap ℝ ℂ) r₂
    exact_mod_cast hmap.trans hC
  have hdet0 : (Matrix.scalar (Fin 3) r₂ - (Bt : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).det = 0 := by
    rw [← Matrix.eval_charpoly, Matrix.charpoly_transpose]; exact hr₂_root
  have hsc : Matrix.scalar (Fin 3) r₂ = r₂ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [hsc] at hdet0
  obtain ⟨v2, hv2_ne, hv2_mul⟩ := exists_mulVec_eq_zero_of_det_eq_zero hdet0
  have hv2_eig : (Bt : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec v2 = r₂ • v2 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv2_mul
    exact (sub_eq_zero.mp hv2_mul).symm
  let q2 : Fin 3 → ℝ := (euclidNorm v2)⁻¹ • v2
  have hq2_norm : dotProduct q2 q2 = 1 := by
    rw [← euclidNorm_sq, euclidNorm_smul,
      abs_of_pos (inv_pos.mpr (euclidNorm_pos_of_ne_zero hv2_ne)),
      inv_mul_cancel₀ (euclidNorm_pos_of_ne_zero hv2_ne).ne', one_pow]
  have hq2_eig : (Bt : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec q2 = r₂ • q2 := by
    dsimp only [q2]; rw [Matrix.mulVec_smul, hv2_eig, smul_comm]
  obtain ⟨q0, k, hq0_norm, hq20, hq0k0⟩ := exists_unit_perp_with_zero_coord q2
  have hq02 : dotProduct q0 q2 = 0 := by rw [dotProduct_comm]; exact hq20
  let q1 := crossR q2 q0
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ![q0, q1, q2] j i
  obtain ⟨hQTQ, hQdet, hQcol0, hQcol2⟩ := complete_so3_frame hq0_norm hq2_norm hq02
  have hQQT : Q * Qᵀ = 1 := by
    have hunit : IsUnit Q.det := by rw [hQdet]; exact isUnit_one
    rw [← Matrix.inv_eq_left_inv hQTQ]; exact Matrix.mul_nonsing_inv Q hunit
  set S : Matrix (Fin 3) (Fin 3) ℝ :=
    Qᵀ * ((Bt⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) * Q
  have hq2_invT_eig : ((Bt⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec q2 = r₂⁻¹ • q2 := by
    have hmul : ((Bt⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
        (Bt : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul]
      have : (Bt : Matrix (Fin 3) (Fin 3) ℝ) *
          ((Bt⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
        congrArg Subtype.val (mul_inv_cancel Bt)
      rw [this, Matrix.transpose_one]
    have h2 := congrArg ((Bt⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec hq2_eig
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Matrix.mulVec_smul] at h2
    have h3 := congrArg (fun v => r₂⁻¹ • v) h2.symm
    simpa [smul_smul, inv_mul_cancel₀ hr₂_ne] using h3
  have hS_row2 : S 2 0 = 0 ∧ S 2 1 = 0 ∧ S 2 2 = r₂⁻¹ := by
    have hST_col2 : ∀ i : Fin 3, (Qᵀ * ((Bt⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ)ᵀ * Q) i 2 = r₂⁻¹ * (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 := by
      intro i
      have hcol2 : ∀ r : Fin 3, (((Bt⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ)ᵀ * Q) r 2 = r₂⁻¹ * Q r 2 := by
        intro r
        have h1 := congrFun hq2_invT_eig r
        have hQx : ∀ x : Fin 3, Q x 2 = q2 x := congrFun hQcol2
        simp only [Matrix.mul_apply, hQx]
        simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using h1
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, hcol2]
      have hsum : ∑ x : Fin 3, Qᵀ i x * (r₂⁻¹ * Q x 2) = r₂⁻¹ * (Qᵀ * Q) i 2 := by
        simp only [Matrix.mul_apply, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
      rw [hsum, hQTQ]
    have hST : Sᵀ = Qᵀ * ((Bt⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ)ᵀ * Q := by
      dsimp only [S]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
    refine ⟨?_, ?_, ?_⟩
    · have := hST_col2 0; rw [← hST] at this; simpa using this
    · have := hST_col2 1; rw [← hST] at this; simpa using this
    · have := hST_col2 2; rw [← hST] at this; simpa using this
  let N₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => S i.castSucc j.castSucc
  have hz0_ne : z₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hz0_gt1; linarith
  have hz1_ne : z₁ ≠ 0 := by intro h0; rw [h0, norm_zero] at hz1_gt1; linarith
  have hz2_ne : z₂ ≠ 0 := by intro h0; rw [h0, mul_zero] at hz_prod; exact zero_ne_one hz_prod
  have hS_charC : S.charpoly.map (algebraMap ℝ ℂ) =
      (X - C z₀⁻¹) * (X - C z₁⁻¹) * (X - C z₂⁻¹) := by
    have hS_eq : S.charpoly = ((Bt⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ).charpoly := by
      dsimp only [S]; rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQQT, Matrix.one_mul]
    have hB_exp : (Bt : Matrix (Fin 3) (Fin 3) ℝ).charpoly =
        X ^ 3 - C (Bt : Matrix (Fin 3) (Fin 3) ℝ).trace * X ^ 2 +
          C ((Bt⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ).trace * X -
          1 := by
      have hdet1 : (Bt : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := Bt.2
      have hinv_adj : ((Bt⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
          (Bt : Matrix (Fin 3) (Fin 3) ℝ).adjugate := Matrix.SpecialLinearGroup.coe_inv Bt
      rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three, hinv_adj]
      simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.vecHead,
        Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.adjugate_fin_three,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one,
        ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_sub, map_add, map_sub, map_mul]
      have hdetC : C ((Bt : Matrix (Fin 3) (Fin 3) ℝ).det) = 1 := by rw [hdet1, map_one]
      rw [Matrix.det_fin_three] at hdetC
      simp only [map_add, map_sub, map_mul] at hdetC
      rw [← hdetC]; ring
    have hBinv_exp : ((Bt⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ).charpoly =
        X ^ 3 - C ((Bt⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ).trace *
            X ^ 2 +
          C (Bt : Matrix (Fin 3) (Fin 3) ℝ).trace * X - 1 := by
      have hdet1 : ((Bt⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ).det = 1 := Bt⁻¹.2
      have hinv_adj : (Bt : Matrix (Fin 3) (Fin 3) ℝ) =
          ((Bt⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ).adjugate := by
        rw [← Matrix.SpecialLinearGroup.coe_inv (Bt⁻¹), inv_inv]
      rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three]
      conv_rhs => rw [hinv_adj]
      simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.vecHead,
        Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.adjugate_fin_three,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one,
        ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_sub, map_add, map_sub, map_mul]
      have hdetC : C (((Bt⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ).det) = 1 := by rw [hdet1, map_one]
      rw [Matrix.det_fin_three] at hdetC
      simp only [map_add, map_sub, map_mul] at hdetC
      rw [← hdetC]; ring
    have hpC_exp : pC = X ^ 3 - C ((Bt : Matrix (Fin 3) (Fin 3) ℝ).trace : ℂ) * X ^ 2 +
        C (((Bt⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ).trace : ℂ) * X - 1 := by
      dsimp only [pC, pR]; rw [hB_exp]
      simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
    have hfac_exp : (X - C z₀) * (X - C z₁) * (X - C z₂) =
        X ^ 3 - C (z₀ + z₁ + z₂) * X ^ 2 + C (z₀ * z₁ + z₀ * z₂ + z₁ * z₂) * X -
          C (z₀ * z₁ * z₂) := by simp only [map_add, map_mul]; ring
    have heq := hpC_exp.symm.trans (hfac.trans hfac_exp)
    have htr1 : ((Bt : Matrix (Fin 3) (Fin 3) ℝ).trace : ℂ) = z₀ + z₁ + z₂ := by
      have h2 := congrArg (fun q : Polynomial ℂ => q.coeff 2) heq
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at h2
      norm_num at h2; linear_combination -h2
    have htr2 : (((Bt⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ).trace : ℂ) = z₀ * z₁ + z₀ * z₂ + z₁ * z₂ := by
      have h1 := congrArg (fun q : Polynomial ℂ => q.coeff 1) heq
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at h1
      norm_num at h1; linear_combination h1
    rw [hS_eq, hBinv_exp]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, Complex.coe_algebraMap]
    rw [htr1, htr2]
    have hinv_sum : z₀⁻¹ + z₁⁻¹ + z₂⁻¹ = z₀ * z₁ + z₀ * z₂ + z₁ * z₂ := by
      field_simp [hz0_ne, hz1_ne, hz2_ne]
      linear_combination (z₀ * z₁ + z₀ * z₂ + z₁ * z₂) * hz_prod.symm
    have hinv_pair : z₀⁻¹ * z₁⁻¹ + z₀⁻¹ * z₂⁻¹ + z₁⁻¹ * z₂⁻¹ = z₀ + z₁ + z₂ := by
      field_simp [hz0_ne, hz1_ne, hz2_ne]
      linear_combination (z₀ + z₁ + z₂) * hz_prod.symm
    have hinv_prod : z₀⁻¹ * z₁⁻¹ * z₂⁻¹ = 1 := by
      field_simp [hz0_ne, hz1_ne, hz2_ne]; exact hz_prod.symm
    have hR : (X - C z₀⁻¹) * (X - C z₁⁻¹) * (X - C z₂⁻¹) =
        X ^ 3 - C (z₀⁻¹ + z₁⁻¹ + z₂⁻¹) * X ^ 2 +
          C (z₀⁻¹ * z₁⁻¹ + z₀⁻¹ * z₂⁻¹ + z₁⁻¹ * z₂⁻¹) * X - C (z₀⁻¹ * z₁⁻¹ * z₂⁻¹) := by
      simp only [map_add, map_mul]; ring
    rw [hR, hinv_sum, hinv_pair, hinv_prod, map_one]
  have hN2_char : N₂.charpoly * (X - C r₂⁻¹) = S.charpoly := by
    conv_rhs => rw [Matrix.charpoly, Matrix.det_fin_three]
    conv_lhs => rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, hS_row2.1, hS_row2.2.1,
      hS_row2.2.2, N₂, Matrix.of_apply, Fin.castSucc_zero, Fin.castSucc_one, Fin.isValue, ne_eq,
      Fin.reduceEq, not_false_eq_true, map_zero, neg_zero, mul_zero, zero_mul, sub_zero, add_zero]
    ring
  have hN2_facC : N₂.charpoly.map (algebraMap ℝ ℂ) = (X - C z₀⁻¹) * (X - C z₁⁻¹) := by
    have h1 : (N₂.charpoly.map (algebraMap ℝ ℂ)) * (X - C z₂⁻¹) =
        ((X - C z₀⁻¹) * (X - C z₁⁻¹)) * (X - C z₂⁻¹) := by
      have hmap := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hN2_char
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at hmap
      have hCr : (algebraMap ℝ ℂ) r₂⁻¹ = z₂⁻¹ := by simp [hz2_eq]
      rw [hCr] at hmap
      rw [hmap, hS_charC]
    exact mul_right_cancel₀ (Polynomial.X_sub_C_ne_zero z₂⁻¹) h1
  have hN2_expC : N₂.charpoly.map (algebraMap ℝ ℂ) =
      X ^ 2 - C ((N₂ 0 0 + N₂ 1 1 : ℝ) : ℂ) * X +
        C ((N₂ 0 0 * N₂ 1 1 - N₂ 0 1 * N₂ 1 0 : ℝ) : ℂ) := by
    have h2 : N₂.charpoly =
        X ^ 2 - C (N₂ 0 0 + N₂ 1 1) * X + C (N₂ 0 0 * N₂ 1 1 - N₂ 0 1 * N₂ 1 0) := by
      rw [Matrix.charpoly, Matrix.det_fin_two]
      simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, Fin.isValue, ne_eq,
        Fin.reduceEq, not_false_eq_true, map_add, map_sub, map_mul]
      ring
    rw [h2]; simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]
  have hN2_tr : ((N₂ 0 0 + N₂ 1 1 : ℝ) : ℂ) = z₀⁻¹ + z₁⁻¹ := by
    have h1 := congrArg (fun q : Polynomial ℂ => q.coeff 1) (hN2_expC.symm.trans hN2_facC)
    have hR : ((X - C z₀⁻¹) * (X - C z₁⁻¹)).coeff 1 = -(z₀⁻¹ + z₁⁻¹) := by
      have : (X - C z₀⁻¹) * (X - C z₁⁻¹) = X ^ 2 - C (z₀⁻¹ + z₁⁻¹) * X + C (z₀⁻¹ * z₁⁻¹) := by
        simp only [map_add, map_mul]; ring
      rw [this]
      simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    rw [hR] at h1
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h1
    norm_num at h1
    push_cast; linear_combination -h1
  have hN2_det : ((N₂ 0 0 * N₂ 1 1 - N₂ 0 1 * N₂ 1 0 : ℝ) : ℂ) = z₀⁻¹ * z₁⁻¹ := by
    have h0 := congrArg (fun q : Polynomial ℂ => q.coeff 0) (hN2_expC.symm.trans hN2_facC)
    have hR : ((X - C z₀⁻¹) * (X - C z₁⁻¹)).coeff 0 = z₀⁻¹ * z₁⁻¹ := by
      have : (X - C z₀⁻¹) * (X - C z₁⁻¹) = X ^ 2 - C (z₀⁻¹ + z₁⁻¹) * X + C (z₀⁻¹ * z₁⁻¹) := by
        simp only [map_add, map_mul]; ring
      rw [this]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    rw [hR] at h0
    simpa [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using h0
  have hz0inv_lt1 : ‖z₀⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz0_gt1
  have hz1inv_lt1 : ‖z₁⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz1_gt1
  obtain ⟨C, hC_pos, hN2_bdd⟩ := pow_entries_bounded_fin2 N₂ z₀⁻¹ z₁⁻¹ hN2_tr hN2_det
    hz0inv_lt1.le hz1inv_lt1.le (fun _ => hz0inv_lt1)
  have hSpow_col0 : ∀ N : ℕ,
      (S ^ N) 2 0 = 0 ∧ (S ^ N) 0 0 = (N₂ ^ N) 0 0 ∧ (S ^ N) 1 0 = (N₂ ^ N) 1 0 := by
    have hblock : ∀ N : ℕ, (S ^ N) 2 0 = 0 ∧ (S ^ N) 2 1 = 0 ∧
        ∀ i j : Fin 2, (S ^ N) i.castSucc j.castSucc = (N₂ ^ N) i j := by
      intro N; induction N with
      | zero =>
        refine ⟨by simp, by simp, fun i j => ?_⟩
        fin_cases i <;> fin_cases j <;> simp
      | succ N ih =>
        rw [pow_succ, pow_succ]
        refine ⟨?_, ?_, fun i j => ?_⟩
        · simp [Matrix.mul_apply, Fin.sum_univ_three, ih.1, ih.2.1, hS_row2.1]
        · simp [Matrix.mul_apply, Fin.sum_univ_three, ih.1, ih.2.1, hS_row2.2.1]
        · simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
          have h1 : (S ^ N) i.castSucc 0 = (N₂ ^ N) i 0 := ih.2.2 i 0
          have h2 : (S ^ N) i.castSucc 1 = (N₂ ^ N) i 1 := ih.2.2 i 1
          have h2j : S 2 j.castSucc = 0 := by fin_cases j <;> simp [hS_row2.1, hS_row2.2.1]
          rw [h2j, mul_zero, add_zero, h1, h2]; rfl
    intro N; exact ⟨(hblock N).1, (hblock N).2.2 0 0, (hblock N).2.2 1 0⟩
  refine finish_from_busemann Δ' P Bt Q ![4, -1, -3] hQTQ hQdet (by norm_num) (by norm_num)
    (by norm_num) (fun R => ?_)
    (busemann_div_q0zero Δ' hΔ'_iso hΔ'_notunip P hΔ'_diag Q k hQTQ
      ((congrFun hQcol0 k).trans hq0k0))
  have hlog_r₂ : Real.log |r₂| < 0 := Real.log_neg (abs_pos.mpr hr₂_ne) hr₂_abs
  set N₀ : ℕ := Nat.ceil ((10 * Real.log (2 * C) - R) / (-4 * Real.log |r₂|)) + 1
  refine ⟨N₀, fun N hN => ?_⟩
  have hq2_T_pow : ∀ n : ℕ, ((Bt ^ n : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec q2 = r₂ ^ n • q2 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul,
        ← Matrix.mulVec_mulVec, hq2_eig, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  have hnorm2_eq : Real.log (euclidNorm (((Bt ^ N : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec (fun i => Q i 2))) = (N : ℝ) * Real.log |r₂| := by
    rw [hQcol2, hq2_T_pow N, euclidNorm_smul]
    have hq2_e : euclidNorm q2 = 1 := by
      have := euclidNorm_sq q2; rw [hq2_norm] at this
      have hnn : 0 ≤ euclidNorm q2 := Real.sqrt_nonneg _; nlinarith
    rw [hq2_e, mul_one, abs_pow, Real.log_pow]
  have hnorm0_le : Real.log (euclidNorm ((((Bt ^ N)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ).mulVec (fun i => Q i 0))) ≤ Real.log (2 * C) := by
    have hS_pow_all : ∀ n : ℕ, S ^ n = Qᵀ * (((Bt ^ n)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) * Q := by
      intro n; induction n with
      | zero =>
        rw [pow_zero, pow_zero, inv_one, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one, hQTQ]
      | succ n ih =>
        have hstep : (Bt ^ (n + 1))⁻¹ = (Bt ^ n)⁻¹ * Bt⁻¹ := by
          rw [← inv_pow, pow_succ, inv_pow]
        rw [pow_succ, ih, hstep, Matrix.SpecialLinearGroup.coe_mul]
        dsimp only [S]
        calc Qᵀ * (((Bt ^ n)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
              Q * (Qᵀ * ((Bt⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
                Matrix (Fin 3) (Fin 3) ℝ) * Q)
            = Qᵀ * ((((Bt ^ n)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
                Matrix (Fin 3) (Fin 3) ℝ) * (Q * Qᵀ) *
                ((Bt⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)) * Q := by
              simp only [Matrix.mul_assoc]
          _ = Qᵀ * ((((Bt ^ n)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
                Matrix (Fin 3) (Fin 3) ℝ) *
                ((Bt⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)) * Q := by
              rw [hQQT, Matrix.mul_one]
    have hS_pow := hS_pow_all N
    set w : Fin 3 → ℝ := (((Bt ^ N)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ).mulVec (fun i => Q i 0)
    have hw_ne : w ≠ 0 := by
      intro h0
      have hq0_ne : (fun i => Q i 0) ≠ 0 := by
        intro h; rw [hQcol0] at h; rw [h, dotProduct_zero] at hq0_norm; norm_num at hq0_norm
      apply hq0_ne
      have hmul : ((Bt ^ N : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
          (((Bt ^ N)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
        congrArg Subtype.val (mul_inv_cancel (Bt ^ N))
      have := congrArg ((Bt ^ N : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ).mulVec h0
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this
    have hQw : Qᵀ.mulVec w = fun i => (S ^ N) i 0 := by
      ext i; dsimp only [w]
      rw [Matrix.mulVec_mulVec, hS_pow]
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hnorm_eq : euclidNorm w ^ 2 = ((S ^ N) 0 0) ^ 2 + ((S ^ N) 1 0) ^ 2 + ((S ^ N) 2 0) ^ 2 := by
      rw [euclidNorm_sq]
      have hQpres : dotProduct (Qᵀ.mulVec w) (Qᵀ.mulVec w) = dotProduct w w := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
          Matrix.mulVec_mulVec, hQQT, Matrix.one_mulVec]
      rw [← hQpres, hQw, dotProduct, Fin.sum_univ_three]; ring
    have hle_sq : euclidNorm w ^ 2 ≤ (2 * C) ^ 2 := by
      rw [hnorm_eq, (hSpow_col0 N).1, (hSpow_col0 N).2.1, (hSpow_col0 N).2.2]
      have h1 : ((N₂ ^ N) 0 0) ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg ((N₂ ^ N) 0 0)]) (hN2_bdd N 0 0)
      have h2 : ((N₂ ^ N) 1 0) ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg ((N₂ ^ N) 1 0)]) (hN2_bdd N 1 0)
      nlinarith
    have hle : euclidNorm w ≤ 2 * C := by nlinarith [euclidNorm_pos_of_ne_zero hw_ne]
    exact Real.log_le_log (euclidNorm_pos_of_ne_zero hw_ne) hle
  dsimp only [busemann]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [hnorm2_eq]
  have hN_gt : (10 * Real.log (2 * C) - R) / (-4 * Real.log |r₂|) < (N : ℝ) := by
    have h1 : (Nat.ceil ((10 * Real.log (2 * C) - R) / (-4 * Real.log |r₂|)) : ℝ) < (N : ℝ) := by
      exact_mod_cast
        (by omega : Nat.ceil ((10 * Real.log (2 * C) - R) / (-4 * Real.log |r₂|)) < N)
    linarith [Nat.le_ceil ((10 * Real.log (2 * C) - R) / (-4 * Real.log |r₂|))]
  have hN_mul : 10 * Real.log (2 * C) - R < (N : ℝ) * (-4 * Real.log |r₂|) :=
    (div_lt_iff₀ (by linarith)).mp hN_gt
  linarith

/-! ### Theorem 7: Symmetric space `SL₃(ℝ)/SO(3)` rank-2 Busemann and Dirichlet barrier -/

/-- **Theorem 7 (Symmetric space `SL₃(ℝ)/SO(3)` rank-2 Busemann and Dirichlet half-space barrier)**. -/
theorem sl3_int_symmetric_space_dirichlet_barrier
    (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ : Nonempty (Δ ≃* Multiplicative (ℤ × ℤ)))
    (hnotunip : ¬ ∀ γ ∈ Δ, ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 3 = 0)
    (P : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (hdiag : ∀ γ ∈ Δ, ∃ d : Fin 3 → ℝ,
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal d)
    (Δ' : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ))
    (hΔ'le : Δ' ≤ Δ) (hΔ'fi : (Δ'.subgroupOf Δ).FiniteIndex)
    (B : Matrix.SpecialLinearGroup (Fin 3) ℝ)
    (hBspec : ∃ μ : ℝ, Polynomial.aeval μ (B : Matrix (Fin 3) (Fin 3) ℝ).charpoly = 0 ∧ |μ| ≠ 1) :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (μ : Fin 3 → ℝ),
      Qᵀ * Q = 1 ∧ μ 2 < μ 1 ∧ μ 1 < μ 0 ∧ μ 0 + μ 1 + μ 2 = 0 ∧
      (∀ R : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → busemann Q μ (conjSL3 P B ^ N) < R) ∧
      (∀ R : ℝ, ∃ γ ∈ Δ', γ ≠ 1 ∧
        busemann Q μ (conjSL3 P (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) < R) ∧
      (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∃ γ ∈ Δ', γ ≠ 1 ∧ ∃ x : Matrix.SpecialLinearGroup (Fin 3) ℝ,
          symDistSq x (conjSL3 P B ^ N) < symDistSq x 1 ∧
          symDistSq x (conjSL3 P (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) <
            symDistSq x 1) := by
  have hΔ'_iso : Nonempty (Δ' ≃* Multiplicative (ℤ × ℤ)) :=
    finiteIndex_subgroup_iso_z2 hΔ hΔ'le hΔ'fi
  have hΔ'_diag : ∀ γ ∈ Δ', ∃ d : Fin 3 → ℝ,
      (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * sl3MapMatrix ℝ γ * (P : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal d := fun γ hγ => hdiag γ (hΔ'le hγ)
  have hΔ'_notunip : ¬ ∀ γ ∈ Δ', ((γ : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 3 = 0 := by
    obtain ⟨eΔ'⟩ := hΔ'_iso
    let γ₁ : Matrix.SpecialLinearGroup (Fin 3) ℤ := (eΔ'.symm (Multiplicative.ofAdd (1, 0))).1
    have hγ₁_mem : γ₁ ∈ Δ' := (eΔ'.symm _).2
    have hγ₁_ne : γ₁ ≠ 1 := by
      intro h1
      have h1' : eΔ'.symm (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) = eΔ'.symm 1 := by
        rw [map_one]; exact Subtype.ext h1
      exact (by decide : Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ≠ 1) (eΔ'.symm.injective h1')
    have hdich := (Z2Z.Dichotomy.sl3_int_z2_dichotomy Δ hΔ).resolve_left hnotunip
    intro hall
    have h1 := hall γ₁ hγ₁_mem
    have hirr := (hdich γ₁ (hΔ'le hγ₁_mem) hγ₁_ne).1
    have hroot1 : (sl3MapMatrix ℚ γ₁).charpoly.eval 1 = 0 := by
      have hQ : (sl3MapMatrix ℚ γ₁ - 1) ^ 3 = 0 := by
        have hmap : (Int.castRingHom ℚ).mapMatrix ((γ₁.1 - 1) ^ 3) =
            (sl3MapMatrix ℚ γ₁ - 1) ^ 3 := by
          rw [map_pow, map_sub, map_one]; rfl
        rw [← hmap, h1]; ext i j; simp
      have hdet0 : (1 - sl3MapMatrix ℚ γ₁).det = 0 := by
        have hcube : ((1 - sl3MapMatrix ℚ γ₁).det) ^ 3 = 0 := by
          rw [← Matrix.det_pow]
          have hneg : (1 - sl3MapMatrix ℚ γ₁) ^ 3 = -((sl3MapMatrix ℚ γ₁ - 1) ^ 3) := by
            rw [← neg_sub (sl3MapMatrix ℚ γ₁) 1, Odd.neg_pow (by decide : Odd 3)]
          rw [hneg, hQ, neg_zero, Matrix.det_zero]
        exact eq_zero_of_pow_eq_zero hcube
      rw [Matrix.eval_charpoly]
      have hsc : Matrix.scalar (Fin 3) (1 : ℚ) = 1 := by
        ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
      rw [hsc]; exact hdet0
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot1
    rcases hirr.isUnit_or_isUnit hq with hu1 | hu2
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu1
      rw [Polynomial.natDegree_X_sub_C] at this; omega
    · have hdeg3 : (sl3MapMatrix ℚ γ₁).charpoly.natDegree = 3 := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have h1' := congrArg Polynomial.natDegree hq
      rw [hdeg3, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero 1) hu2.ne_zero,
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hu2] at h1'
      omega
  set Bt : Matrix.SpecialLinearGroup (Fin 3) ℝ := conjSL3 P B
  have hPdet : IsUnit (P : Matrix (Fin 3) (Fin 3) ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
  have hPPinv : (P : Matrix (Fin 3) (Fin 3) ℝ) * (P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    Matrix.mul_nonsing_inv _ hPdet
  have hBt_char : (Bt : Matrix (Fin 3) (Fin 3) ℝ).charpoly =
      (B : Matrix (Fin 3) (Fin 3) ℝ).charpoly := by
    change ((P⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (B : Matrix (Fin 3) (Fin 3) ℝ) *
      (P : Matrix (Fin 3) (Fin 3) ℝ)).charpoly = _
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hPPinv, Matrix.one_mul]
  let pR : Polynomial ℝ := (Bt : Matrix (Fin 3) (Fin 3) ℝ).charpoly
  let pC : Polynomial ℂ := pR.map (algebraMap ℝ ℂ)
  have hpC_monic : pC.Monic := (Matrix.charpoly_monic _).map _
  have hpC_deg : pC.natDegree = 3 := by
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hsplit : pC.Splits := IsAlgClosed.splits pC
  have hcard : pC.roots.card = 3 := by
    rw [← hpC_deg]; exact Polynomial.splits_iff_card_roots.mp hsplit
  obtain ⟨w₀, w₁, w₂, hw_eq⟩ := Multiset.card_eq_three.mp hcard
  have hfac_w : pC = (X - C w₀) * (X - C w₁) * (X - C w₂) := by
    have hprod := hsplit.eq_prod_roots_of_monic hpC_monic
    rw [hw_eq] at hprod; simpa [mul_assoc] using hprod
  have hsorted : ∃ z₀ z₁ z₂ : ℂ,
      pC = (X - C z₀) * (X - C z₁) * (X - C z₂) ∧ ‖z₂‖ ≤ ‖z₁‖ ∧ ‖z₁‖ ≤ ‖z₀‖ := by
    rcases le_total ‖w₀‖ ‖w₁‖ with h01 | h10 <;>
    rcases le_total ‖w₁‖ ‖w₂‖ with h12 | h21 <;>
    rcases le_total ‖w₀‖ ‖w₂‖ with h02 | h20
    · exact ⟨w₂, w₁, w₀, by rw [hfac_w]; ring, h01, h12⟩
    · exact ⟨w₂, w₁, w₀, by rw [hfac_w]; ring, h01, h12⟩
    · exact ⟨w₁, w₂, w₀, by rw [hfac_w]; ring, h02, h21⟩
    · exact ⟨w₁, w₀, w₂, by rw [hfac_w]; ring, h20, h01⟩
    · exact ⟨w₂, w₀, w₁, by rw [hfac_w]; ring, h10, h02⟩
    · exact ⟨w₀, w₂, w₁, by rw [hfac_w]; ring, h12, h20⟩
    · exact ⟨w₀, w₁, w₂, hfac_w, h21, h10⟩
    · exact ⟨w₀, w₁, w₂, hfac_w, h21, h10⟩
  obtain ⟨z₀, z₁, z₂, hfac, hz21, hz10⟩ := hsorted
  have hz_prod : z₀ * z₁ * z₂ = 1 := by
    have h0 := congrArg (fun q : Polynomial ℂ => q.eval 0) hfac
    have hp0 : pC.eval 0 = -(Bt : Matrix (Fin 3) (Fin 3) ℝ).det := by
      have hev0 : pR.eval 0 = -(Bt : Matrix (Fin 3) (Fin 3) ℝ).det := by
        dsimp only [pR]; rw [Matrix.eval_charpoly]
        have hsc : Matrix.scalar (Fin 3) (0 : ℝ) = 0 := by
          ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply]
        rw [hsc, zero_sub, Matrix.det_neg, Fintype.card_fin]; ring
      have hmap0 : pC.eval (0 : ℂ) = ((pR.eval (0 : ℝ) : ℝ) : ℂ) := by
        dsimp only [pC]
        rw [← Complex.ofReal_zero, Polynomial.eval_map]
        exact (Polynomial.hom_eval₂ pR (RingHom.id ℝ) (algebraMap ℝ ℂ) (0 : ℝ)).symm
      rw [hmap0, hev0]; push_cast; rfl
    rw [hp0, Bt.2] at h0
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      zero_sub, Complex.ofReal_one] at h0
    linear_combination h0
  have hnorm_prod : ‖z₀‖ * ‖z₁‖ * ‖z₂‖ = 1 := by
    rw [← norm_mul, ← norm_mul, hz_prod, norm_one]
  have hz0_gt1 : 1 < ‖z₀‖ := by
    obtain ⟨r0, hr0_root, hr0_ne1⟩ := hBspec
    have hr0_pC : pC.eval (r0 : ℂ) = 0 := by
      have hR : pR.eval r0 = 0 := by
        dsimp only [pR]; rw [hBt_char]
        rw [Polynomial.aeval_def] at hr0_root
        change Polynomial.eval₂ (RingHom.id ℝ) r0 (B : Matrix (Fin 3) (Fin 3) ℝ).charpoly = 0 at hr0_root
        rwa [Polynomial.eval₂_id] at hr0_root
      have hmap : pC.eval (r0 : ℂ) = ((pR.eval r0 : ℝ) : ℂ) := by
        dsimp only [pC]
        rw [Polynomial.eval_map]
        exact (Polynomial.hom_eval₂ pR (RingHom.id ℝ) (algebraMap ℝ ℂ) r0).symm
      rw [hmap, hR, Complex.ofReal_zero]
    rw [hfac] at hr0_pC
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero] at hr0_pC
    have hnot1 : ‖z₀‖ ≠ 1 ∨ ‖z₁‖ ≠ 1 ∨ ‖z₂‖ ≠ 1 := by
      rcases hr0_pC with (h | h) | h
      · left; rw [← h, Complex.norm_real]; exact hr0_ne1
      · right; left; rw [← h, Complex.norm_real]; exact hr0_ne1
      · right; right; rw [← h, Complex.norm_real]; exact hr0_ne1
    by_contra hle1; push Not at hle1
    have h1 : ‖z₁‖ ≤ 1 := hz10.trans hle1
    have h2 : ‖z₂‖ ≤ 1 := hz21.trans h1
    have h01 : ‖z₀‖ * ‖z₁‖ ≤ 1 := by nlinarith [norm_nonneg z₀, norm_nonneg z₁]
    have h12 : ‖z₁‖ * ‖z₂‖ ≤ 1 := by nlinarith [norm_nonneg z₁, norm_nonneg z₂]
    have h02 : ‖z₀‖ * ‖z₂‖ ≤ 1 := by nlinarith [norm_nonneg z₀, norm_nonneg z₂]
    have hall1 : ‖z₀‖ = 1 ∧ ‖z₁‖ = 1 ∧ ‖z₂‖ = 1 := by
      refine ⟨by nlinarith [norm_nonneg z₀, norm_nonneg z₁, norm_nonneg z₂],
              by nlinarith [norm_nonneg z₀, norm_nonneg z₁, norm_nonneg z₂],
              by nlinarith [norm_nonneg z₀, norm_nonneg z₁, norm_nonneg z₂]⟩
    rcases hnot1 with h | h | h
    · exact h hall1.1
    · exact h hall1.2.1
    · exact h hall1.2.2
  have hz2_lt1 : ‖z₂‖ < 1 := by
    by_contra hge1; push Not at hge1
    have h1 : 1 ≤ ‖z₁‖ := hge1.trans hz21
    have h12 : 1 ≤ ‖z₁‖ * ‖z₂‖ := one_le_mul_of_one_le_of_one_le h1 hge1
    nlinarith [norm_nonneg z₀, norm_nonneg z₁, norm_nonneg z₂]
  by_cases hz1_le1 : ‖z₁‖ ≤ 1
  · exact symspace_case_mid_le_one Δ' hΔ'_iso hΔ'_notunip P hΔ'_diag Bt z₀ z₁ z₂ hfac
      hz0_gt1 hz1_le1 hz2_lt1
  · push Not at hz1_le1
    exact symspace_case_mid_gt_one Δ' hΔ'_iso hΔ'_notunip P hΔ'_diag Bt z₀ z₁ z₂ hfac
      hz_prod hz0_gt1 hz1_le1 hz2_lt1

end Z2Z2.SymSpaceBarrier
