/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Extremal.Dichotomy

/-!
# Real–complex invariance of `μ_F`

This file proves that the minimal polynomial of a real matrix is unchanged by extending scalars
from `ℝ` to `ℂ`, and deduces that `μ_F(h) = μ_F(toComplexGL h)` for every `h ∈ GL_n(ℝ)` together
with the exact real degree-`2` and degree-`≥ 3` formulas.
-/

@[expose] public section

namespace MuPoly

open Matrix

section RealComplex

variable {n : ℕ}

/-- Evaluating a real polynomial mapped to `ℂ` on a real matrix mapped to `ℂ` commutes with
`Complex.ofRealHom`. -/
lemma aeval_map_ofReal_matrix (M : Matrix (Fin n) (Fin n) ℝ) (p : Polynomial ℝ) :
    Polynomial.aeval (M.map Complex.ofRealHom) (p.map Complex.ofRealHom) =
      (Polynomial.aeval M p).map Complex.ofRealHom := by
  let φ : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ :=
    RingHom.mapMatrix Complex.ofRealHom
  change Polynomial.eval₂ (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)) (φ M)
      (p.map Complex.ofRealHom) =
    φ (Polynomial.eval₂ (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ)) M p)
  rw [Polynomial.eval₂_map, Polynomial.hom_eval₂]
  congr 1
  ext r
  simp [φ, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply,
    Complex.ofRealHom_eq_coe]
  split_ifs <;> simp

/-- Taking the entrywise real part of a complex polynomial evaluated at a real matrix equals
evaluating the real-part polynomial at that real matrix. -/
lemma aeval_realPart_eq_zero_of_aeval_map_eq_zero (M : Matrix (Fin n) (Fin n) ℝ)
    (q : Polynomial ℂ) (hq : Polynomial.aeval (M.map Complex.ofRealHom) q = 0) :
    Polynomial.aeval M (∑ k ∈ Finset.range (q.natDegree + 1),
      Polynomial.C (q.coeff k).re * Polynomial.X ^ k) = 0 := by
  have hpow : ∀ k : ℕ, (M.map Complex.ofRealHom) ^ k = (M ^ k).map Complex.ofRealHom := fun k ↦
    (map_pow (RingHom.mapMatrix Complex.ofRealHom) M k).symm
  have hq_exp : Polynomial.aeval (M.map Complex.ofRealHom) q =
      ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k • (M ^ k).map Complex.ofRealHom := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow q]
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul, hpow]
  ext i j
  have hij : ((Polynomial.aeval (M.map Complex.ofRealHom) q) i j).re = 0 := by
    rw [hq]
    simp
  rw [hq_exp] at hij
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Complex.ofRealHom_eq_coe, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at hij
  simpa [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul] using hij

/-- The minimal polynomial of a real matrix over `ℂ` equals the image of its minimal polynomial
over `ℝ`. -/
lemma minpoly_map_ofReal (M : Matrix (Fin n) (Fin n) ℝ) :
    minpoly ℂ (M.map Complex.ofRealHom) = (minpoly ℝ M).map Complex.ofRealHom := by
  let mR := minpoly ℝ M
  let mC := minpoly ℂ (M.map Complex.ofRealHom)
  have hmR_mon : mR.Monic := minpoly_matrix_monic M
  have hmC_mon : mC.Monic := minpoly_matrix_monic (M.map Complex.ofRealHom)
  have hdvd : mC ∣ mR.map Complex.ofRealHom := by
    apply minpoly.dvd
    rw [aeval_map_ofReal_matrix, minpoly.aeval]
    ext i j
    simp
  let P : Polynomial ℝ := ∑ k ∈ Finset.range (mC.natDegree + 1),
    Polynomial.C (mC.coeff k).re * Polynomial.X ^ k
  have hP_coeff : ∀ k : ℕ, P.coeff k = (mC.coeff k).re := by
    intro k
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k ∈ Finset.range (mC.natDegree + 1)
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [hbk.symm]
      · intro hnot; exact (hnot hk).elim
    · rw [Finset.sum_eq_zero]
      · have hlt : mC.natDegree < k := by
          simp only [Finset.mem_range, not_lt] at hk
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Complex.zero_re]
      · intro b hb
        have hne : k ≠ b := fun h ↦ hk (h ▸ hb)
        simp [hne]
  have hP_deg_le : P.natDegree ≤ mC.natDegree := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hP_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk, Complex.zero_re]
  have hP_lead : P.coeff mC.natDegree = 1 := by
    rw [hP_coeff, hmC_mon.coeff_natDegree, Complex.one_re]
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hP_lead
    exact zero_ne_one hP_lead
  have hP_ann : Polynomial.aeval M P = 0 :=
    aeval_realPart_eq_zero_of_aeval_map_eq_zero M mC (minpoly.aeval ℂ _)
  have hmR_dvd_P : mR ∣ P := minpoly.dvd ℝ M hP_ann
  have hdeg_le : (mR.map Complex.ofRealHom).natDegree ≤ mC.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
    exact le_trans (Polynomial.natDegree_le_of_dvd hmR_dvd_P hP_ne) hP_deg_le
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmC_mon (hmR_mon.map Complex.ofRealHom)
    hdvd hdeg_le).symm

/-- Proved version of `MuPoly.muF_real_eq_of_minpoly_deg_two`. -/
theorem muF_real_eq_of_minpoly_deg_two_proved (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) ℝ) {s p : ℝ}
    (hm : minpoly ℝ (h : Matrix (Fin n) (Fin n) ℝ) =
      Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p) :
    muF h = |s| / (1 + |p|) := by
  simpa [Real.norm_eq_abs] using muF_eq_of_minpoly_quad hn h hm

/-- Proved version of `MuPoly.muF_real_eq_zero_of_three_le_natDegree_minpoly`. -/
theorem muF_real_eq_zero_of_three_le_natDegree_minpoly_proved (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (hm : 3 ≤ (minpoly ℝ (h : Matrix (Fin n) (Fin n) ℝ)).natDegree) :
    muF h = 0 :=
  muF_eq_zero_of_three_le_natDegree_minpoly_field hn h hm

/-- Proved version of `MuPoly.muF_real_eq_complex`. -/
theorem muF_real_eq_complex_proved (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    muF h = muF (toComplexGL h) := by
  have hm_map : minpoly ℂ ((toComplexGL h : Matrix.GeneralLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) =
      (minpoly ℝ (h : Matrix (Fin n) (Fin n) ℝ)).map Complex.ofRealHom :=
    minpoly_map_ofReal (h : Matrix (Fin n) (Fin n) ℝ)
  have hdeg_pos : 1 ≤ (minpoly ℝ (h : Matrix (Fin n) (Fin n) ℝ)).natDegree :=
    natDegree_minpoly_pos hn _
  by_cases h3 : 3 ≤ (minpoly ℝ (h : Matrix (Fin n) (Fin n) ℝ)).natDegree
  · have h3C : 3 ≤ (minpoly ℂ ((toComplexGL h : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ)).natDegree := by
      rw [hm_map, Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
      exact h3
    rw [muF_real_eq_zero_of_three_le_natDegree_minpoly_proved hn h h3,
      muF_eq_zero_of_three_le_natDegree_minpoly_proved hn (toComplexGL h) h3C]
  · by_cases h2 : (minpoly ℝ (h : Matrix (Fin n) (Fin n) ℝ)).natDegree = 2
    · have hqR := eq_quad_of_monic_of_natDegree_eq_two (minpoly_matrix_monic _) h2
      have hqC : minpoly ℂ ((toComplexGL h : Matrix.GeneralLinearGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) =
          Polynomial.X ^ 2 -
            Polynomial.C ((-(minpoly ℝ (h : Matrix (Fin n) (Fin n) ℝ)).coeff 1 : ℝ) : ℂ) *
              Polynomial.X +
            Polynomial.C (((minpoly ℝ (h : Matrix (Fin n) (Fin n) ℝ)).coeff 0 : ℝ) : ℂ) := by
        rw [hm_map, hqR]
        simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Complex.ofRealHom_eq_coe]
      rw [muF_real_eq_of_minpoly_deg_two_proved hn h hqR,
        muF_eq_of_minpoly_quad hn (toComplexGL h) hqC]
      simp [Complex.norm_real, Real.norm_eq_abs]
    · have h1 : (minpoly ℝ (h : Matrix (Fin n) (Fin n) ℝ)).natDegree = 1 := by omega
      obtain ⟨α, hα⟩ := exists_minpoly_eq_X_sub_C_of_natDegree_eq_one h1
      have hαC : minpoly ℂ ((toComplexGL h : Matrix.GeneralLinearGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) = Polynomial.X - Polynomial.C (α : ℂ) := by
        rw [hm_map, hα]
        simp [Complex.ofRealHom_eq_coe]
      rw [muF_eq_of_minpoly_deg_one_field hn h hα,
        muF_eq_of_minpoly_deg_one_proved hn (toComplexGL h) hαC]
      simp [Complex.norm_real]

end RealComplex

end MuPoly
end
