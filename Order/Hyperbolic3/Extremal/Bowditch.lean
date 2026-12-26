/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Extremal.Real
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Universal failure of Bowditch bisector separation on `SL_n(ℝ)/SO(n)` (`n ≥ 3`)

This file proves:
* `symSpaceRiemannianDist_right_orthogonal_proved`: right `SO(n)`-invariance of the `CAT(0)`
  Riemannian distance on `SL_n(ℝ)/SO(n)`.
* `symSpaceFinsler_bowditch_failure_proved`: universal failure of Bowditch bisector separation
  by an arbitrary additive margin `R` for every `h ∈ SL_n(ℝ)` with `3 ≤ deg(minpoly ℝ h)` and
  every `S_n`-invariant positively homogeneous functional `N` on `ℝⁿ` positive and Fréchet
  differentiable at `ω₁^∨`.
* `symSpaceRiemannian_bowditch_failure_proved`: specialization to the `CAT(0)` Riemannian metric.
-/

@[expose] public section

namespace MuPoly

open Matrix Finset

section SpectralHelpers

variable {n : ℕ}

/-- The Gram matrix `gᵀ * g` of `g ∈ SL_n(ℝ)` as a real `n × n` matrix. -/
noncomputable def symGram (g : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (g : Matrix (Fin n) (Fin n) ℝ)ᵀ * (g : Matrix (Fin n) (Fin n) ℝ)

/-- Left-inverse cancellation for the underlying matrix of an element of `SL_n(ℝ)`. -/
lemma sl_inv_mul (g : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
      (g : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  change (g : Matrix (Fin n) (Fin n) ℝ).adjugate * (g : Matrix (Fin n) (Fin n) ℝ) = 1
  rw [Matrix.adjugate_mul, g.prop, one_smul]

/-- Left-inverse cancellation in adjugate form for `SL_n(ℝ)`. -/
lemma sl_adjugate_mul (g : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    (g : Matrix (Fin n) (Fin n) ℝ).adjugate * (g : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  rw [Matrix.adjugate_mul, g.prop, one_smul]

/-- Right-inverse cancellation for the underlying matrix of an element of `SL_n(ℝ)`. -/
lemma sl_mul_inv (g : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    (g : Matrix (Fin n) (Fin n) ℝ) *
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  change (g : Matrix (Fin n) (Fin n) ℝ) * (g : Matrix (Fin n) (Fin n) ℝ).adjugate = 1
  rw [Matrix.mul_adjugate, g.prop, one_smul]

/-- Transpose identity for `dotProduct (A *ᵥ x) (A *ᵥ x)`. -/
lemma dotProduct_mulVec_self (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    dotProduct (A *ᵥ x) (A *ᵥ x) = dotProduct ((Aᵀ * A) *ᵥ x) x := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]

/-- An orthogonal matrix `U` (`Uᵀ * U = 1`) preserves the dot product. -/
lemma dotProduct_mulVec_orthogonal {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    (a b : Fin n → ℝ) :
    dotProduct (U *ᵥ a) (U *ᵥ b) = dotProduct a b := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

/-- The standard basis vector `Pi.single i 1` has unit dot product with itself. -/
lemma dotProduct_single_self (i : Fin n) :
    dotProduct (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) = 1 := by
  rw [dotProduct, Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [Pi.single_eq_of_ne hki]
  · intro h; exact (h (Finset.mem_univ i)).elim

/-- Every real symmetric matrix `A` has `A = U * diagonal (hA.eigenvalues) * Uᵀ` for an
orthogonal matrix `U` (`U * Uᵀ = 1` and `Uᵀ * U = 1`). -/
lemma isHermitian_spectral_real {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ,
      U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mem := hA.eigenvectorUnitary.prop
  have hU1 : Uᵀ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hU_mem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hU2 : U * Uᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hU_mem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec := hA.spectral_theorem
  refine ⟨U, hU2, hU1, ?_⟩
  simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using hspec

/-- The characteristic polynomial of a real symmetric matrix factors over its eigenvalues. -/
lemma isHermitian_charpoly_real {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    A.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (hA.eigenvalues i)) := by
  obtain ⟨U, _, hU1, hspec⟩ := isHermitian_spectral_real hA
  conv_lhs => rw [hspec]
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul,
    Matrix.charpoly_diagonal]

/-- Two real symmetric matrices with the same characteristic polynomial have the same multiset
of eigenvalues. -/
lemma isHermitian_eigenvalues_multiset_eq_of_charpoly_eq
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hcp : A.charpoly = B.charpoly) :
    Finset.univ.val.map hA.eigenvalues = Finset.univ.val.map hB.eigenvalues := by
  have hroots : ∀ f : Fin n → ℝ,
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (f i))).roots = Finset.univ.val.map f := by
    intro f
    have hne : ∏ i : Fin n, (Polynomial.X - Polynomial.C (f i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (f i)
    rw [Polynomial.roots_prod _ _ hne]
    simp [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  rw [← hroots hA.eigenvalues, ← hroots hB.eigenvalues, ← isHermitian_charpoly_real hA,
    ← isHermitian_charpoly_real hB, hcp]

/-- If `A` and `B` are real symmetric with equal characteristic polynomials, then `∑ i, φ (λ_i(A))`
equals `∑ i, φ (λ_i(B))` for any `φ : ℝ → ℝ`. -/
lemma sum_comp_eigenvalues_eq_of_charpoly_eq
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hcp : A.charpoly = B.charpoly) (φ : ℝ → ℝ) :
    ∑ i : Fin n, φ (hA.eigenvalues i) = ∑ i : Fin n, φ (hB.eigenvalues i) := by
  have hms := isHermitian_eigenvalues_multiset_eq_of_charpoly_eq hA hB hcp
  have hmap := congrArg (fun m : Multiset ℝ ↦ (m.map φ).sum) hms
  simpa [Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def] using hmap

/-- Proved version of `MuPoly.symSpaceRiemannianDist_right_orthogonal`. -/
theorem symSpaceRiemannianDist_right_orthogonal_proved
    (p q k₁ k₂ : Matrix.SpecialLinearGroup (Fin n) ℝ)
    (hk₁ : (k₁ : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hk₂ : (k₂ : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    symSpaceRiemannianDist (p * k₁) (q * k₂) = symSpaceRiemannianDist p q := by
  have hk₁_mul : (k₁ : Matrix (Fin n) (Fin n) ℝ) * (k₁ : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hk₁
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hk₁_inv : ((k₁⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      (k₁ : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    have h1 := sl_inv_mul k₁
    calc ((k₁⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
        = ((k₁⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
          ((k₁ : Matrix (Fin n) (Fin n) ℝ) * (k₁ : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
          rw [hk₁_mul, Matrix.mul_one]
      _ = (((k₁⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
          (k₁ : Matrix (Fin n) (Fin n) ℝ)) * (k₁ : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
          rw [Matrix.mul_assoc]
      _ = (k₁ : Matrix (Fin n) (Fin n) ℝ)ᵀ := by rw [h1, Matrix.one_mul]
  have hk₂_mul : (k₂ : Matrix (Fin n) (Fin n) ℝ) * (k₂ : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hk₂
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hgram_eq :
      (((p * k₁)⁻¹ * (q * k₂) : Matrix.SpecialLinearGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ)ᵀ *
      (((p * k₁)⁻¹ * (q * k₂) : Matrix.SpecialLinearGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) =
      (k₂ : Matrix (Fin n) (Fin n) ℝ)ᵀ *
        (((p⁻¹ * q : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ *
         ((p⁻¹ * q : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) *
      (k₂ : Matrix (Fin n) (Fin n) ℝ) := by
    have hprod : ((p * k₁)⁻¹ * (q * k₂) : Matrix.SpecialLinearGroup (Fin n) ℝ) =
        k₁⁻¹ * (p⁻¹ * q) * k₂ := by group
    rw [hprod, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hk₁_inv,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
    have hmid : (k₁ : Matrix (Fin n) (Fin n) ℝ) * ((k₁ : Matrix (Fin n) (Fin n) ℝ)ᵀ *
        (((p⁻¹ * q : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
         (k₂ : Matrix (Fin n) (Fin n) ℝ))) =
        (((p⁻¹ * q : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
         (k₂ : Matrix (Fin n) (Fin n) ℝ)) := by
      rw [← Matrix.mul_assoc, hk₁_mul, Matrix.one_mul]
    rw [hmid]
  have hcp :
      ((((p * k₁)⁻¹ * (q * k₂) : Matrix.SpecialLinearGroup (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ)ᵀ *
        (((p * k₁)⁻¹ * (q * k₂) : Matrix.SpecialLinearGroup (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ)).charpoly =
      ((((p⁻¹ * q : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ *
        ((p⁻¹ * q : Matrix.SpecialLinearGroup (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ))).charpoly := by
    rw [hgram_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hk₂_mul, Matrix.one_mul]
  unfold symSpaceRiemannianDist logSingularValues
  congr 1
  exact sum_comp_eigenvalues_eq_of_charpoly_eq (isHermitian_symGram _) (isHermitian_symGram _)
    hcp (fun x ↦ ((1 / 2 : ℝ) * Real.log x) ^ 2)

/-- Every eigenvalue of `gᵀ * g` for `g ∈ SL_n(ℝ)` is strictly positive. -/
lemma symGram_eigenvalues_pos (g : Matrix.SpecialLinearGroup (Fin n) ℝ) (i : Fin n) :
    0 < (isHermitian_symGram g).eigenvalues i := by
  obtain ⟨U, _, hU1, hspec⟩ := isHermitian_spectral_real (isHermitian_symGram g)
  let v : Fin n → ℝ := U *ᵥ Pi.single i 1
  have hv_norm : dotProduct v v = 1 := by
    dsimp [v]
    rw [dotProduct_mulVec_orthogonal hU1, dotProduct_single_self]
  have hgv_ne : (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v ≠ 0 := by
    intro h0
    have h1 := congrArg (((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, sl_inv_mul g, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    rw [h1] at hv_norm
    simp at hv_norm
  have hgv_pos : 0 < dotProduct ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v)
      ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) := by
    obtain ⟨k, hk⟩ : ∃ k, ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) k ≠ 0 := by
      by_contra hall; push Not at hall; exact hgv_ne (funext hall)
    have hpos : 0 < ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) k *
        ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) k := mul_self_pos.mpr hk
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum
        (f := fun j ↦ ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) j *
          ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) j)
        (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ k))
  have hval : dotProduct ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v)
      ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) = (isHermitian_symGram g).eigenvalues i := by
    rw [dotProduct_mulVec_self]
    conv_lhs => rw [hspec]
    dsimp [v]
    rw [← Matrix.mulVec_mulVec _ (U * Matrix.diagonal _), ← Matrix.mulVec_mulVec _ U,
      Matrix.mulVec_mulVec _ Uᵀ U, hU1, Matrix.one_mulVec, dotProduct_mulVec_orthogonal hU1,
      dotProduct, Finset.sum_eq_single i]
    · simp [Matrix.mulVec_diagonal]
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro h; exact (h (Finset.mem_univ i)).elim
  linarith

/-- The sum of eigenvalues of `gᵀ * g` equals `frobNorm g ^ 2`. -/
lemma sum_symGram_eigenvalues (g : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    ∑ i : Fin n, (isHermitian_symGram g).eigenvalues i =
      frobNorm (g : Matrix (Fin n) (Fin n) ℝ) ^ 2 := by
  obtain ⟨U, _, hU1, hspec⟩ := isHermitian_spectral_real (isHermitian_symGram g)
  have htr1 : Matrix.trace ((g : Matrix (Fin n) (Fin n) ℝ)ᵀ * (g : Matrix (Fin n) (Fin n) ℝ)) =
      ∑ i : Fin n, (isHermitian_symGram g).eigenvalues i := by
    conv_lhs => rw [hspec]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul, Matrix.trace_diagonal]
  have htr2 : Matrix.trace ((g : Matrix (Fin n) (Fin n) ℝ)ᵀ * (g : Matrix (Fin n) (Fin n) ℝ)) =
      frobNorm (g : Matrix (Fin n) (Fin n) ℝ) ^ 2 := by
    rw [frobNorm_sq, Matrix.trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Real.norm_eq_abs,
      sq_abs]
    simp only [sq]
  linarith

/-- The product of eigenvalues of `gᵀ * g` for `g ∈ SL_n(ℝ)` is `1`. -/
lemma prod_symGram_eigenvalues (g : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    ∏ i : Fin n, (isHermitian_symGram g).eigenvalues i = 1 := by
  obtain ⟨U, hU2, _, hspec⟩ := isHermitian_spectral_real (isHermitian_symGram g)
  have hdet1 :
      Matrix.det ((g : Matrix (Fin n) (Fin n) ℝ)ᵀ * (g : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
    rw [Matrix.det_mul, Matrix.det_transpose, g.prop, mul_one]
  have hdet2 :
      Matrix.det ((g : Matrix (Fin n) (Fin n) ℝ)ᵀ * (g : Matrix (Fin n) (Fin n) ℝ)) =
      ∏ i : Fin n, (isHermitian_symGram g).eigenvalues i := by
    conv_lhs => rw [hspec]
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU2,
      Matrix.det_one, one_mul, Matrix.det_diagonal]
  linarith

/-- The sum of the log singular values of any `g ∈ SL_n(ℝ)` is `0`. -/
lemma sum_logSingularValues (g : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    ∑ i : Fin n, logSingularValues g i = 0 := by
  unfold logSingularValues
  rw [← Finset.mul_sum, ← Real.log_prod (fun i _ ↦ (symGram_eigenvalues_pos g i).ne'),
    prod_symGram_eigenvalues, Real.log_one, mul_zero]

/-- Rayleigh quotient bound: for any unit vector `x`, `‖g x‖₂² ≤ max_i λ_i(gᵀ g)`. -/
lemma sq_norm_mulVec_le_max_eigenvalue (g : Matrix.SpecialLinearGroup (Fin n) ℝ)
    (x : Fin n → ℝ) (hx : ∑ k : Fin n, (x k) ^ 2 = 1) (M : ℝ)
    (hM : ∀ i : Fin n, (isHermitian_symGram g).eigenvalues i ≤ M) :
    ∑ k : Fin n, ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) k ^ 2 ≤ M := by
  obtain ⟨U, hU2, hU1, hspec⟩ := isHermitian_spectral_real (isHermitian_symGram g)
  let y : Fin n → ℝ := Uᵀ *ᵥ x
  have hUy : U *ᵥ y = x := by
    dsimp [y]
    rw [Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
  have hy : ∑ i : Fin n, (y i) ^ 2 = 1 := by
    have hdot : dotProduct y y = dotProduct x x := by
      dsimp [y]
      rw [dotProduct_mulVec_self, Matrix.transpose_transpose, hU2, Matrix.one_mulVec]
    simpa [dotProduct, sq] using hdot.trans (by simpa [dotProduct, sq] using hx)
  have hval : ∑ k : Fin n, ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) k ^ 2 =
      ∑ i : Fin n, (isHermitian_symGram g).eigenvalues i * (y i) ^ 2 := by
    have hdot : dotProduct ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ x)
        ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) =
        dotProduct (Matrix.diagonal (isHermitian_symGram g).eigenvalues *ᵥ y) y := by
      rw [dotProduct_mulVec_self]
      conv_lhs => rw [hspec]
      rw [← Matrix.mulVec_mulVec _ (U * Matrix.diagonal _), ← Matrix.mulVec_mulVec _ U]
      change dotProduct (U *ᵥ (Matrix.diagonal (isHermitian_symGram g).eigenvalues *ᵥ y)) x = _
      conv_lhs => rw [← hUy]
      exact dotProduct_mulVec_orthogonal hU1 _ _
    simpa [dotProduct, Matrix.mulVec_diagonal, sq, mul_comm, mul_left_comm, mul_assoc] using hdot
  rw [hval]
  calc ∑ i : Fin n, (isHermitian_symGram g).eigenvalues i * (y i) ^ 2
      ≤ ∑ i : Fin n, M * (y i) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hM i) (sq_nonneg _)
    _ = M * ∑ i : Fin n, (y i) ^ 2 := by rw [← Finset.mul_sum]
    _ = M := by rw [hy, mul_one]

/-- Cauchy–Schwarz lower bound on every eigenvalue of `gᵀ * g`:
`1 ≤ frobNorm (g⁻¹) ^ 2 * λ_i(gᵀ g)`. -/
lemma one_le_frobNorm_inv_sq_mul_eigenvalue (g : Matrix.SpecialLinearGroup (Fin n) ℝ) (i : Fin n) :
    1 ≤ frobNorm ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ^ 2 *
      (isHermitian_symGram g).eigenvalues i := by
  obtain ⟨U, _, hU1, hspec⟩ := isHermitian_spectral_real (isHermitian_symGram g)
  let v : Fin n → ℝ := U *ᵥ Pi.single i 1
  have hv_norm : ∑ k : Fin n, (v k) ^ 2 = 1 := by
    have hdot : dotProduct v v = 1 := by
      dsimp [v]
      rw [dotProduct_mulVec_orthogonal hU1, dotProduct_single_self]
    simpa [dotProduct, sq] using hdot
  let w : Fin n → ℝ := (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v
  have hw_norm : ∑ k : Fin n, (w k) ^ 2 = (isHermitian_symGram g).eigenvalues i := by
    have hdot : dotProduct w w = (isHermitian_symGram g).eigenvalues i := by
      dsimp [w]
      rw [dotProduct_mulVec_self]
      conv_lhs => rw [hspec]
      dsimp [v]
      rw [← Matrix.mulVec_mulVec _ (U * Matrix.diagonal _), ← Matrix.mulVec_mulVec _ U,
        Matrix.mulVec_mulVec _ Uᵀ U, hU1, Matrix.one_mulVec, dotProduct_mulVec_orthogonal hU1,
        dotProduct, Finset.sum_eq_single i]
      · simp [Matrix.mulVec_diagonal]
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro h; exact (h (Finset.mem_univ i)).elim
    simpa [dotProduct, sq] using hdot
  have hv_eq :
      v = ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ w := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, sl_adjugate_mul g, Matrix.one_mulVec]
  conv_lhs => rw [← hv_norm]
  rw [frobNorm_sq, Finset.sum_mul, ← hw_norm]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hvk : v k = ∑ l : Fin n, ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) k l * w l := by
    rw [hv_eq]; rfl
  rw [hvk]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun l ↦ ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) k l) w
  simpa [Real.norm_eq_abs, sq_abs] using hcs

end SpectralHelpers

section CartanAsymptotic

variable {n : ℕ}

/-- The diagonal Cartan element `D_M = diag(M, M^{-1/(n-1)}, …, M^{-1/(n-1)}) ∈ SL_n(ℝ)` for
`3 ≤ n` and `M > 0`. -/
noncomputable def cartanDiagSL (hn : 3 ≤ n) (M : ℝ) (hM : 0 < M) :
    Matrix.SpecialLinearGroup (Fin n) ℝ :=
  ⟨Matrix.diagonal (fun j : Fin n ↦
    if j.val = 0 then M else M ^ (-(1 / ((n : ℝ) - 1)))), by
    rw [Matrix.det_diagonal]
    have h0mem : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [← Finset.mul_prod_erase Finset.univ _ h0mem]
    simp only [↓reduceIte]
    have hrest : ∏ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
        (if j.val = 0 then M else M ^ (-(1 / ((n : ℝ) - 1)))) =
        (M ^ (-(1 / ((n : ℝ) - 1)))) ^ (n - 1) := by
      have hconst : ∀ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
          (if j.val = 0 then M else M ^ (-(1 / ((n : ℝ) - 1)))) = M ^ (-(1 / ((n : ℝ) - 1))) := by
        intro j hj
        have hj0 : j.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
        simp [hj0]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_erase_of_mem h0mem,
        Finset.card_fin]
    rw [hrest, ← Real.rpow_natCast, ← Real.rpow_mul hM.le]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hne : (n : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hexp : -(1 / ((n : ℝ) - 1)) * ((n - 1 : ℕ) : ℝ) = -1 := by
      rw [hcast]
      field_simp [hne]
    rw [hexp, Real.rpow_neg_one, mul_inv_cancel₀ hM.ne']⟩

/-- Explicit diagonal formula for the inverse of `cartanDiagSL hn M hM`. -/
lemma cartanDiagSL_inv_val (hn : 3 ≤ n) (M : ℝ) (hM : 0 < M) :
    ((cartanDiagSL hn M hM)⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ).1 =
      Matrix.diagonal (fun j : Fin n ↦
        if j.val = 0 then M⁻¹ else M ^ (1 / ((n : ℝ) - 1))) := by
  let Dinv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun j : Fin n ↦
    if j.val = 0 then M⁻¹ else M ^ (1 / ((n : ℝ) - 1)))
  have hmul : (cartanDiagSL hn M hM : Matrix (Fin n) (Fin n) ℝ) * Dinv = 1 := by
    change Matrix.diagonal _ * Matrix.diagonal _ = 1
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with j
    split_ifs
    · exact mul_inv_cancel₀ hM.ne'
    · rw [← Real.rpow_add hM, neg_add_cancel, Real.rpow_zero]
  have h1 : ((cartanDiagSL hn M hM)⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ).1 *
      (cartanDiagSL hn M hM : Matrix (Fin n) (Fin n) ℝ) = 1 := sl_inv_mul _
  calc ((cartanDiagSL hn M hM)⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ).1
      = ((cartanDiagSL hn M hM)⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ).1 *
        ((cartanDiagSL hn M hM : Matrix (Fin n) (Fin n) ℝ) * Dinv) := by rw [hmul, Matrix.mul_one]
    _ = (((cartanDiagSL hn M hM)⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ).1 *
        (cartanDiagSL hn M hM : Matrix (Fin n) (Fin n) ℝ)) * Dinv := by rw [Matrix.mul_assoc]
    _ = Dinv := by rw [h1, Matrix.one_mul]

/-- The sum of entries of `omega1 n` is `0` for `3 ≤ n`. -/
lemma sum_omega1 (hn : 3 ≤ n) : ∑ i : Fin n, omega1 n i = 0 := by
  have h0mem : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  rw [← Finset.add_sum_erase Finset.univ _ h0mem]
  have hrest : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), omega1 n i =
      ((n - 1 : ℕ) : ℝ) * (-(1 / ((n : ℝ) - 1))) := by
    have hconst : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
        omega1 n i = -(1 / ((n : ℝ) - 1)) := by
      intro i hi
      have hi0 : i.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [omega1, hi0]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem h0mem,
      Finset.card_fin, nsmul_eq_mul]
  rw [hrest]
  simp only [omega1, ↓reduceIte]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hne : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [hcast]
  field_simp [hne]
  ring

/-- Symmetry of the Fréchet derivative of an `S_n`-invariant functional at `ω₁^∨`: all basis
vectors `e_j` (`j ≠ 0`) have the same directional derivative. -/
lemma fderiv_omega1_symm (hn : 3 ≤ n) (N : (Fin n → ℝ) → ℝ)
    (hperm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), N (x ∘ σ) = N x)
    (hdiff : DifferentiableAt ℝ N (omega1 n))
    (j : Fin n) (hj : j.val ≠ 0) :
    fderiv ℝ N (omega1 n) (Pi.single j (1 : ℝ)) =
      fderiv ℝ N (omega1 n) (Pi.single ⟨1, by omega⟩ (1 : ℝ)) := by
  let i1 : Fin n := ⟨1, by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i1 j
  let P : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℝ) (σ i)
  have hP_apply : ∀ x : Fin n → ℝ, P x = x ∘ σ := fun x ↦ by
    ext i; rfl
  have hP_omega : P (omega1 n) = omega1 n := by
    rw [hP_apply]
    ext i
    simp only [Function.comp_apply, omega1]
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      have hσ0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        apply Equiv.swap_apply_of_ne_of_ne
        · simp [i1, Fin.ext_iff]
        · intro heq; exact hj (congrArg Fin.val heq.symm)
      rw [hi, hσ0]
    · have hσne : (σ i).val ≠ 0 := by
        intro h0
        have hσeq : σ i = ⟨0, by omega⟩ := Fin.ext h0
        have hσ0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
          apply Equiv.swap_apply_of_ne_of_ne
          · simp [i1, Fin.ext_iff]
          · intro heq; exact hj (congrArg Fin.val heq.symm)
        have hieq : i = ⟨0, by omega⟩ := σ.injective (hσeq.trans hσ0.symm)
        exact hi0 (congrArg Fin.val hieq)
      simp [hi0, hσne]
  have hcomp_eq : N ∘ P = N := by
    ext x
    simp only [Function.comp_apply, hP_apply]
    exact hperm σ x
  have hfd1 : HasFDerivAt (N ∘ P) ((fderiv ℝ N (omega1 n)).comp P) (omega1 n) := by
    have hN : HasFDerivAt N (fderiv ℝ N (omega1 n)) (P (omega1 n)) := by
      rw [hP_omega]
      exact hdiff.hasFDerivAt
    exact hN.comp (omega1 n) P.hasFDerivAt
  have hfd2 : HasFDerivAt (N ∘ P) (fderiv ℝ N (omega1 n)) (omega1 n) := by
    rw [hcomp_eq]
    exact hdiff.hasFDerivAt
  have hL_eq : (fderiv ℝ N (omega1 n)).comp P = fderiv ℝ N (omega1 n) := hfd1.unique hfd2
  have hP_single : P (Pi.single j (1 : ℝ)) = Pi.single i1 (1 : ℝ) := by
    rw [hP_apply]
    ext k
    simp only [Function.comp_apply, Pi.single_apply]
    have hiff : σ k = j ↔ k = i1 := by
      constructor
      · intro h
        have := congrArg σ h
        simpa [σ] using this
      · rintro rfl
        simp [σ]
    simp [hiff]
  have heval := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j (1 : ℝ))) hL_eq
  simpa [ContinuousLinearMap.comp_apply, hP_single] using heval.symm

/-- For any traceless perturbation `η` (`∑ i, η i = 0`), the derivative `D N(ω₁^∨)(η)` depends
only on `η 0`. -/
lemma fderiv_omega1_apply_of_sum_zero (hn : 3 ≤ n) (N : (Fin n → ℝ) → ℝ)
    (hperm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), N (x ∘ σ) = N x)
    (hdiff : DifferentiableAt ℝ N (omega1 n))
    (η : Fin n → ℝ) (hsum : ∑ i : Fin n, η i = 0) :
    fderiv ℝ N (omega1 n) η =
      η ⟨0, by omega⟩ *
        (fderiv ℝ N (omega1 n) (Pi.single ⟨0, by omega⟩ 1) -
         fderiv ℝ N (omega1 n) (Pi.single ⟨1, by omega⟩ 1)) := by
  let L := fderiv ℝ N (omega1 n)
  have hdecomp : η = ∑ i : Fin n, η i • Pi.single i (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hLη : L η = ∑ i : Fin n, η i * L (Pi.single i (1 : ℝ)) := by
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  rw [hLη]
  have h0mem : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  rw [← Finset.add_sum_erase Finset.univ _ h0mem]
  have hrest : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
      η i * L (Pi.single i (1 : ℝ)) =
      (∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), η i) *
        L (Pi.single ⟨1, by omega⟩ (1 : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 : i.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    rw [fderiv_omega1_symm hn N hperm hdiff i hi0]
  rw [hrest]
  have hsum_rest : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), η i = -η ⟨0, by omega⟩ := by
    rw [← Finset.add_sum_erase Finset.univ η h0mem] at hsum
    linarith
  rw [hsum_rest]
  ring

/-- **Key asymptotic expansion on `SL_n(ℝ)/SO(n)` (`n ≥ 3`).** For fixed `Z ∈ SL_n(ℝ)` and any
`δ > 0`, for all sufficiently large `M ≥ 1`:
`|N(logSingularValues (Z * D_M)) - N(ω₁^∨) * (log M + (1/2) * log c₀(Z))| ≤ δ`,
where `c₀(Z) = ∑ i, (Z i 0)²`. -/
lemma cartan_finsler_asymptotic (hn : 3 ≤ n)
    (N : (Fin n → ℝ) → ℝ)
    (hpos_hom : ∀ (t : ℝ), 0 ≤ t → ∀ x, N (t • x) = t * N x)
    (hperm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), N (x ∘ σ) = N x)
    (hdiff : DifferentiableAt ℝ N (omega1 n))
    (Z : Matrix.SpecialLinearGroup (Fin n) ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ (M : ℝ) (hM : M₀ ≤ M) (hM_pos : 0 < M),
      |N (logSingularValues (Z * cartanDiagSL hn M hM_pos)) -
        N (omega1 n) * (Real.log M + (1 / 2 : ℝ) *
          Real.log (∑ i : Fin n, ((Z : Matrix (Fin n) (Fin n) ℝ) i ⟨0, by omega⟩) ^ 2))| ≤ δ := by
  let ZM : Matrix (Fin n) (Fin n) ℝ := (Z : Matrix (Fin n) (Fin n) ℝ)
  let ZinvM : Matrix (Fin n) (Fin n) ℝ :=
    ((Z⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  let c0 : ℝ := ∑ i : Fin n, (ZM i ⟨0, by omega⟩) ^ 2
  let C1 : ℝ := ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), ∑ i : Fin n, (ZM i j) ^ 2
  let α : ℝ := 1 / ((n : ℝ) - 1)
  have hα_pos : 0 < α := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_pos zero_lt_one (by linarith)
  have hc0_pos : 0 < c0 := by
    have hne : ZM *ᵥ Pi.single ⟨0, by omega⟩ (1 : ℝ) ≠ 0 := by
      intro hz
      have h1 := congrArg (ZinvM *ᵥ ·) hz
      rw [Matrix.mulVec_mulVec, sl_inv_mul Z, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      have := congrFun h1 ⟨0, by omega⟩
      simp at this
    obtain ⟨i0, hi0⟩ : ∃ i0, (ZM *ᵥ Pi.single ⟨0, by omega⟩ (1 : ℝ)) i0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    have hpos : 0 < (ZM i0 ⟨0, by omega⟩) ^ 2 := by
      have : ZM i0 ⟨0, by omega⟩ ≠ 0 := by simpa [Matrix.mulVec_single] using hi0
      exact sq_pos_of_ne_zero this
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (f := fun i ↦ (ZM i ⟨0, by omega⟩) ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i0))
  have hC1_pos : 0 < C1 := by
    have hne : ZM *ᵥ Pi.single ⟨1, by omega⟩ (1 : ℝ) ≠ 0 := by
      intro hz
      have h1 := congrArg (ZinvM *ᵥ ·) hz
      rw [Matrix.mulVec_mulVec, sl_inv_mul Z, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      have := congrFun h1 ⟨1, by omega⟩
      simp at this
    obtain ⟨i1, hi1⟩ : ∃ i1, (ZM *ᵥ Pi.single ⟨1, by omega⟩ (1 : ℝ)) i1 ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    have hpos : 0 < (ZM i1 ⟨1, by omega⟩) ^ 2 := by
      have : ZM i1 ⟨1, by omega⟩ ≠ 0 := by simpa [Matrix.mulVec_single] using hi1
      exact sq_pos_of_ne_zero this
    have h1mem : (⟨1, by omega⟩ : Fin n) ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n) :=
      Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
    have hcol : 0 < ∑ i : Fin n, (ZM i ⟨1, by omega⟩) ^ 2 :=
      lt_of_lt_of_le hpos
        (Finset.single_le_sum (f := fun i ↦ (ZM i ⟨1, by omega⟩) ^ 2)
          (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i1))
    exact lt_of_lt_of_le hcol
      (Finset.single_le_sum (f := fun j ↦ ∑ i : Fin n, (ZM i j) ^ 2)
        (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) h1mem)
  have hZinv_pos : 0 < frobNorm ZinvM ^ 2 := by
    have hne : ZinvM ≠ 0 := by
      intro hz
      have hinv : ZinvM * ZM = 1 := sl_inv_mul Z
      rw [hz, Matrix.zero_mul] at hinv
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      exact one_ne_zero hinv.symm
    exact sq_pos_of_pos ((frobNorm_pos_iff ZinvM).mpr hne)
  -- Uniform bound `B` on `‖η(M)‖` for all `M ≥ 1`.
  let K0 : ℝ := C1 / (2 * c0)
  let K1 : ℝ := max |((1 / 2 : ℝ) * Real.log C1 + (α / 2) * Real.log c0)|
    |((1 / 2 : ℝ) * Real.log (frobNorm ZinvM ^ 2) - (α / 2) * Real.log c0)|
  let B : ℝ := max (max K0 K1) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Extract the `ε-δ` Fréchet differentiability radius for `N` at `omega1 n`.
  let Llin := fderiv ℝ N (omega1 n)
  let cL : ℝ := |Llin (Pi.single ⟨0, by omega⟩ 1) - Llin (Pi.single ⟨1, by omega⟩ 1)|
  have hlittle := hdiff.hasFDerivAt.isLittleO
  rw [Asymptotics.isLittleO_iff] at hlittle
  have hev := hlittle (show 0 < δ / (2 * B) by positivity)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hr_bound⟩ := hev
  -- Choose `M₀ ≥ 1` large enough that:
  -- 1. `L = log M + (1/2) * log c0 ≥ max 1 (2 * B / r)` (so `L > 0` and `B / L < r`),
  -- 2. `cL * (K0 / M ^ 2) ≤ δ / 2`.
  let Lmin : ℝ := max 1 (2 * B / r)
  have hLmin_pos : 0 < Lmin := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let M1 : ℝ := Real.exp (Lmin - (1 / 2 : ℝ) * Real.log c0)
  let M2 : ℝ := Real.sqrt (2 * (cL + 1) * (K0 + 1) / δ) + 1
  let M₀ : ℝ := max 1 (max M1 M2)
  refine ⟨M₀, le_max_left _ _, fun M hM hM_pos ↦ ?_⟩
  have hM1 : 1 ≤ M := le_trans (le_max_left _ _) hM
  have hM_ge_M1 : M1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hM_ge_M2 : M2 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  let D := cartanDiagSL hn M hM_pos
  let g := Z * D
  let lam := (isHermitian_symGram g).eigenvalues
  -- Find an index `i₀` maximizing `lam`, and swap it into position `0`.
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ lam huniv_ne
  let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ i₀
  let mu : Fin n → ℝ := lam ∘ σ
  have hmu_pos : ∀ i : Fin n, 0 < mu i := fun i ↦ symGram_eigenvalues_pos g (σ i)
  have hmu0 : mu ⟨0, by omega⟩ = lam i₀ := by simp [mu, σ]
  have hmu_sum : ∑ i : Fin n, mu i = frobNorm (g : Matrix (Fin n) (Fin n) ℝ) ^ 2 := by
    change ∑ i : Fin n, lam (σ i) = _
    rw [Equiv.sum_comp σ lam]
    exact sum_symGram_eigenvalues g
  -- Exact Frobenius norm squared of `g = Z * D`.
  have hg_frob : frobNorm (g : Matrix (Fin n) (Fin n) ℝ) ^ 2 =
      M ^ 2 * c0 + M ^ (-(2 * α)) * C1 := by
    rw [frobNorm_sq, Finset.sum_comm]
    have h0mem : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase Finset.univ _ h0mem]
    have hcoef : ∀ i j : Fin n, (g : Matrix (Fin n) (Fin n) ℝ) i j =
        ZM i j * (if j.val = 0 then M else M ^ (-α)) := by
      intro i j
      change (ZM * Matrix.diagonal (fun k : Fin n ↦
        if k.val = 0 then M else M ^ (-α))) i j = _
      rw [Matrix.mul_diagonal]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcoef i ⟨0, by omega⟩]
      simp only [↓reduceIte, Real.norm_eq_abs, sq_abs, mul_pow, mul_comm]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj0 : j.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcoef i j]
      simp only [hj0, ↓reduceIte, Real.norm_eq_abs, sq_abs, mul_pow]
      have hpow : (M ^ (-α)) ^ 2 = M ^ (-(2 * α)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
        congr 1; push_cast; ring
      rw [hpow, mul_comm]
  -- Lower bound on `mu 0` via Rayleigh quotient at `e₀`.
  have hmu0_ge : M ^ 2 * c0 ≤ mu ⟨0, by omega⟩ := by
    rw [hmu0]
    have hray := sq_norm_mulVec_le_max_eigenvalue g (Pi.single ⟨0, by omega⟩ (1 : ℝ))
      (by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro k _ hk0; simp [Pi.single_eq_of_ne hk0]
        · intro h; exact (h (Finset.mem_univ _)).elim)
      (lam i₀) (fun i ↦ hi₀_max i (Finset.mem_univ i))
    have hcol0 : ∑ k : Fin n, ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ
        Pi.single ⟨0, by omega⟩ (1 : ℝ)) k ^ 2 = M ^ 2 * c0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single ⟨0, by omega⟩ (1 : ℝ)) k =
          ZM k ⟨0, by omega⟩ * M := by
        simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
        change (ZM * Matrix.diagonal (fun j : Fin n ↦
          if j.val = 0 then M else M ^ (-α))) k ⟨0, by omega⟩ = _
        rw [Matrix.mul_diagonal]
        simp
      rw [hk, mul_pow, mul_comm]
    linarith only [hray, hcol0]
  -- Upper bound on `mu 0` and on every `mu j` (`j ≠ 0`).
  have hmu0_le : mu ⟨0, by omega⟩ ≤ M ^ 2 * c0 + M ^ (-(2 * α)) * C1 := by
    have h0mem : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    have hrest_nn : 0 ≤ ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), mu j :=
      Finset.sum_nonneg fun j _ ↦ (hmu_pos j).le
    rw [← Finset.add_sum_erase Finset.univ mu h0mem] at hmu_sum
    linarith only [hmu_sum, hg_frob, hrest_nn]
  have hmuj_le : ∀ j : Fin n, j.val ≠ 0 → mu j ≤ M ^ (-(2 * α)) * C1 := by
    intro j hj
    have h0mem : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    have hjmem : j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n) :=
      Finset.mem_erase.mpr ⟨fun heq ↦ hj (congrArg Fin.val heq), Finset.mem_univ _⟩
    have hle_rest : mu j ≤ ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), mu k :=
      Finset.single_le_sum (fun k _ ↦ (hmu_pos k).le) hjmem
    rw [← Finset.add_sum_erase Finset.univ mu h0mem] at hmu_sum
    linarith only [hmu_sum, hg_frob, hmu0_ge, hle_rest]
  -- Lower bound on every `mu j` via `g⁻¹ = D⁻¹ * Z⁻¹`.
  have hginv_frob : frobNorm ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) ^ 2 ≤ M ^ (2 * α) * frobNorm ZinvM ^ 2 := by
    have hginv_eq : ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
        ((D⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * ZinvM := by
      have : g⁻¹ = D⁻¹ * Z⁻¹ := mul_inv_rev Z D
      rw [this, Matrix.SpecialLinearGroup.coe_mul]
    rw [hginv_eq, cartanDiagSL_inv_val hn M hM_pos, frobNorm_sq, frobNorm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Matrix.diagonal_mul]
    simp only [Real.norm_eq_abs, sq_abs, mul_pow]
    have hfac : (if i.val = 0 then M⁻¹ else M ^ α) ^ 2 ≤ M ^ (2 * α) := by
      split_ifs
      · have h1 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
        have h2 : (M⁻¹) ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr hM_pos.le]
        have h3 : 1 ≤ M ^ (2 * α) := Real.one_le_rpow hM1 (by linarith only [hα_pos])
        linarith only [h2, h3]
      · rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
        have : α * (2 : ℕ) = 2 * α := by push_cast; ring
        rw [this]
    exact mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
  have hmuj_ge : ∀ j : Fin n, (M ^ (2 * α) * frobNorm ZinvM ^ 2)⁻¹ ≤ mu j := by
    intro j
    have h1 := one_le_frobNorm_inv_sq_mul_eigenvalue g (σ j)
    have h2 : 1 ≤ (M ^ (2 * α) * frobNorm ZinvM ^ 2) * mu j :=
      le_trans h1 (mul_le_mul_of_nonneg_right hginv_frob (hmu_pos j).le)
    have hpos_prod : 0 < M ^ (2 * α) * frobNorm ZinvM ^ 2 :=
      mul_pos (Real.rpow_pos_of_pos hM_pos _) hZinv_pos
    rw [inv_le_iff_one_le_mul₀ hpos_prod, mul_comm]
    exact h2
  -- Define `L`, `y`, `η` and bound `η`.
  let L : ℝ := Real.log M + (1 / 2 : ℝ) * Real.log c0
  have hL_ge : Lmin ≤ L := by
    have hlog : Real.log M1 ≤ Real.log M := Real.log_le_log (Real.exp_pos _) hM_ge_M1
    rw [Real.log_exp] at hlog
    dsimp [L]
    linarith only [hlog]
  have hL_pos : 0 < L := lt_of_lt_of_le hLmin_pos hL_ge
  let y : Fin n → ℝ := fun i ↦ (1 / 2 : ℝ) * Real.log (mu i)
  let η : Fin n → ℝ := fun i ↦ y i - L * omega1 n i
  have hNy : N (logSingularValues g) = N y := by
    have hy_eq : y = logSingularValues g ∘ σ := by
      ext i; rfl
    rw [hy_eq, hperm σ]
  have hsum_y : ∑ i : Fin n, y i = 0 := by
    change ∑ i : Fin n, logSingularValues g (σ i) = 0
    rw [Equiv.sum_comp σ (logSingularValues g)]
    exact sum_logSingularValues g
  have hsum_η : ∑ i : Fin n, η i = 0 := by
    simp only [η, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_y, sum_omega1 hn, mul_zero,
      sub_zero]
  -- Bound `0 ≤ η 0 ≤ K0 / M ^ 2`.
  have hη0_nn : 0 ≤ η ⟨0, by omega⟩ := by
    have hlog : Real.log (M ^ 2 * c0) ≤ Real.log (mu ⟨0, by omega⟩) :=
      Real.log_le_log (mul_pos (sq_pos_of_pos hM_pos) hc0_pos) hmu0_ge
    rw [Real.log_mul (sq_pos_of_pos hM_pos).ne' hc0_pos.ne', Real.log_pow] at hlog
    dsimp [η, y, L, omega1]
    simp only [mul_one, Nat.cast_ofNat] at *
    linarith only [hlog]
  have hη0_le : η ⟨0, by omega⟩ ≤ K0 / M ^ 2 := by
    have hdiv : mu ⟨0, by omega⟩ / (M ^ 2 * c0) ≤ 1 + (C1 / c0) / M ^ 2 := by
      rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hM_pos) hc0_pos)]
      have hpow_le : M ^ (-(2 * α)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith only [hα_pos])
      have h1 : M ^ (-(2 * α)) * C1 ≤ C1 := by nlinarith only [hpow_le, hC1_pos]
      have h2 : (1 + C1 / c0 / M ^ 2) * (M ^ 2 * c0) = M ^ 2 * c0 + C1 := by
        field_simp [hc0_pos.ne', hM_pos.ne']
      linarith only [hmu0_le, h1, h2]
    have hlog1 : Real.log (mu ⟨0, by omega⟩ / (M ^ 2 * c0)) ≤ (C1 / c0) / M ^ 2 := by
      have hpos_div : 0 < mu ⟨0, by omega⟩ / (M ^ 2 * c0) :=
        div_pos (hmu_pos _) (mul_pos (sq_pos_of_pos hM_pos) hc0_pos)
      calc Real.log (mu ⟨0, by omega⟩ / (M ^ 2 * c0))
          ≤ Real.log (1 + (C1 / c0) / M ^ 2) := Real.log_le_log hpos_div hdiv
        _ ≤ (C1 / c0) / M ^ 2 := by
            have := Real.log_le_sub_one_of_pos (show 0 < 1 + (C1 / c0) / M ^ 2 by positivity)
            linarith only [this]
    rw [Real.log_div (hmu_pos _).ne' (mul_pos (sq_pos_of_pos hM_pos) hc0_pos).ne',
      Real.log_mul (sq_pos_of_pos hM_pos).ne' hc0_pos.ne', Real.log_pow] at hlog1
    dsimp [η, y, L, omega1, K0]
    simp only [mul_one, Nat.cast_ofNat] at *
    have hcalc : (1 / 2 : ℝ) * (C1 / c0 / M ^ 2) = C1 / (2 * c0) / M ^ 2 := by ring
    linarith only [hlog1, hcalc]
  -- Bound `|η j| ≤ K1` for every `j ≠ 0`.
  have hηj_abs : ∀ j : Fin n, j.val ≠ 0 → |η j| ≤ K1 := by
    intro j hj
    have hup : y j + α * L ≤ (1 / 2 : ℝ) * Real.log C1 + (α / 2) * Real.log c0 := by
      have hlog := Real.log_le_log (hmu_pos j) (hmuj_le j hj)
      rw [Real.log_mul (Real.rpow_pos_of_pos hM_pos _).ne' hC1_pos.ne',
        Real.log_rpow hM_pos] at hlog
      dsimp [y, L]
      linarith only [hlog]
    have hlo : -((1 / 2 : ℝ) * Real.log (frobNorm ZinvM ^ 2) - (α / 2) * Real.log c0) ≤
        y j + α * L := by
      have hpos_inv : 0 < (M ^ (2 * α) * frobNorm ZinvM ^ 2)⁻¹ :=
        inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos hM_pos _) hZinv_pos)
      have hlog := Real.log_le_log hpos_inv (hmuj_ge j)
      rw [Real.log_inv, Real.log_mul (Real.rpow_pos_of_pos hM_pos _).ne' hZinv_pos.ne',
        Real.log_rpow hM_pos] at hlog
      dsimp [y, L]
      linarith only [hlog]
    have hηj_eq : η j = y j + α * L := by
      dsimp [η, omega1, α]
      simp [hj]
      ring
    rw [hηj_eq, abs_le]
    have h1 : (1 / 2 : ℝ) * Real.log C1 + (α / 2) * Real.log c0 ≤ K1 :=
      le_trans (le_abs_self _) (le_max_left _ _)
    have h3 : -K1 ≤ -((1 / 2 : ℝ) * Real.log (frobNorm ZinvM ^ 2) - (α / 2) * Real.log c0) := by
      have ha : -((1 / 2 : ℝ) * Real.log (frobNorm ZinvM ^ 2) - (α / 2) * Real.log c0) ≤ K1 :=
        le_trans (neg_le_abs _) (le_max_right _ _)
      have hb : ((1 / 2 : ℝ) * Real.log (frobNorm ZinvM ^ 2) - (α / 2) * Real.log c0) ≤ K1 :=
        le_trans (le_abs_self _) (le_max_right _ _)
      linarith only [ha, hb]
    constructor
    · linarith only [hlo, h3]
    · linarith only [hup, h1]
  -- Hence `‖η‖ ≤ B`.
  have hη_norm : ‖η‖ ≤ B := by
    rw [pi_norm_le_iff_of_nonneg hB_pos.le]
    intro i
    rw [Real.norm_eq_abs]
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi, abs_of_nonneg hη0_nn]
      have hK0_nn : 0 ≤ K0 := div_nonneg hC1_pos.le (by positivity)
      have hM2_ge1 : 1 ≤ M ^ 2 := by nlinarith only [hM1]
      have hdiv_le : K0 / M ^ 2 ≤ K0 := div_le_self hK0_nn hM2_ge1
      exact le_trans hη0_le (le_trans hdiv_le (le_trans (le_max_left _ _) (le_max_left _ _)))
    · exact le_trans (hηj_abs i hi0) (le_trans (le_max_right _ _) (le_max_left _ _))
  -- Apply positive homogeneity `N y = L * N (omega1 n + L⁻¹ • η)` and the Fréchet estimate.
  have hy_decomp : y = L • (omega1 n + L⁻¹ • η) := by
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, η]
    field_simp [hL_pos.ne']
    ring
  have hNy_hom : N y = L * N (omega1 n + L⁻¹ • η) := by
    rw [hy_decomp, hpos_hom L hL_pos.le]
  have hstep_norm : ‖L⁻¹ • η‖ ≤ B / L := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hη_norm hL_pos.le
  have hstep_lt_r : dist (omega1 n + L⁻¹ • η) (omega1 n) < r := by
    rw [dist_eq_norm, add_sub_cancel_left]
    have hL2 : 2 * B / r ≤ L := le_trans (le_max_right _ _) hL_ge
    have hBL : B / L ≤ r / 2 := by
      rw [div_le_iff₀ hL_pos]
      have hLr : 2 * B ≤ L * r := (div_le_iff₀ hr_pos).mp hL2
      linarith only [hLr]
    linarith only [hstep_norm, hBL, hr_pos]
  have hrem := hr_bound hstep_lt_r
  simp only [add_sub_cancel_left, Real.norm_eq_abs] at hrem
  have hrem_scaled : |L * (N (omega1 n + L⁻¹ • η) - N (omega1 n) - Llin (L⁻¹ • η))| ≤ δ / 2 := by
    rw [abs_mul, abs_of_pos hL_pos]
    have h1 : L * |N (omega1 n + L⁻¹ • η) - N (omega1 n) - Llin (L⁻¹ • η)| ≤
        L * (δ / (2 * B) * ‖L⁻¹ • η‖) := mul_le_mul_of_nonneg_left hrem hL_pos.le
    have h2 : L * (δ / (2 * B) * ‖L⁻¹ • η‖) ≤ L * (δ / (2 * B) * (B / L)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep_norm (by positivity)) hL_pos.le
    have h3 : L * (δ / (2 * B) * (B / L)) = δ / 2 := by
      field_simp [hL_pos.ne', hB_pos.ne']
    linarith only [h1, h2, h3]
  have hlin_bound : |Llin η| ≤ δ / 2 := by
    rw [fderiv_omega1_apply_of_sum_zero hn N hperm hdiff η hsum_η, abs_mul, abs_of_nonneg hη0_nn]
    have h1 : η ⟨0, by omega⟩ * cL ≤ (K0 / M ^ 2) * cL :=
      mul_le_mul_of_nonneg_right hη0_le (abs_nonneg _)
    have hcL_nn : 0 ≤ cL := abs_nonneg _
    have hK0_nn : 0 ≤ K0 := div_nonneg hC1_pos.le (by positivity)
    have hM2_pos : 0 < 2 * (cL + 1) * (K0 + 1) / δ := by positivity
    have hM_sq : 2 * (cL + 1) * (K0 + 1) / δ ≤ M ^ 2 := by
      have hsqrt_le : Real.sqrt (2 * (cL + 1) * (K0 + 1) / δ) ≤ M := by
        have hdef : M2 = Real.sqrt (2 * (cL + 1) * (K0 + 1) / δ) + 1 := rfl
        linarith only [hM_ge_M2, hdef]
      have hsqrt_nn : 0 ≤ Real.sqrt (2 * (cL + 1) * (K0 + 1) / δ) := Real.sqrt_nonneg _
      calc 2 * (cL + 1) * (K0 + 1) / δ
          = (Real.sqrt (2 * (cL + 1) * (K0 + 1) / δ)) ^ 2 := (Real.sq_sqrt hM2_pos.le).symm
        _ ≤ M ^ 2 := by nlinarith only [hsqrt_le, hsqrt_nn]
    have hK0cL : K0 * cL ≤ (cL + 1) * (K0 + 1) := by nlinarith only [hcL_nn, hK0_nn]
    have h2 : (K0 / M ^ 2) * cL ≤ δ / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hM_pos)]
      have h3 : 2 * (cL + 1) * (K0 + 1) ≤ M ^ 2 * δ := (div_le_iff₀ hδ).mp hM_sq
      linarith only [h3, hK0cL]
    exact le_trans h1 h2
  -- Combine linear term and Fréchet remainder.
  have hdiff_eq : N (logSingularValues g) - N (omega1 n) * L =
      L * (N (omega1 n + L⁻¹ • η) - N (omega1 n) - Llin (L⁻¹ • η)) + Llin η := by
    rw [hNy, hNy_hom, map_smul, smul_eq_mul]
    field_simp [hL_pos.ne']
    ring
  change |N (logSingularValues g) - N (omega1 n) * L| ≤ δ
  rw [hdiff_eq]
  exact le_trans (abs_add_le _ _) (by linarith only [hrem_scaled, hlin_bound])

end CartanAsymptotic

section BowditchFailure

variable {n : ℕ}

/-- Given `T ∈ GL_n(ℝ)` (`1 ≤ n`), normalize it to `a ∈ SL_n(ℝ)` preserving every vector's
Euclidean norm up to a single positive scale factor `s > 0`. -/
lemma exists_sl_left_scale (hn : 1 ≤ n) (T : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    ∃ (s : ℝ) (a : Matrix.SpecialLinearGroup (Fin n) ℝ), 0 < s ∧
      ∀ v : Fin n → ℝ,
        ∑ i : Fin n, ((a : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) i ^ 2 =
          s ^ 2 * ∑ i : Fin n, ((T : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) i ^ 2 := by
  have hdet_ne : Matrix.det (T : Matrix (Fin n) (Fin n) ℝ) ≠ 0 := by
    intro h0
    have h1 : Matrix.det ((T : Matrix (Fin n) (Fin n) ℝ) *
        ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
      rw [gl_mul_inv, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  let F : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal (fun i : Fin n ↦
      if i.val = 0 ∧ Matrix.det (T : Matrix (Fin n) (Fin n) ℝ) < 0 then (-1 : ℝ) else 1)
  have hdetF : Matrix.det F =
      if Matrix.det (T : Matrix (Fin n) (Fin n) ℝ) < 0 then -1 else 1 := by
    rw [Matrix.det_diagonal]
    have h0mem : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [← Finset.mul_prod_erase Finset.univ _ h0mem]
    have hrest : ∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
        (if i.val = 0 ∧ Matrix.det (T : Matrix (Fin n) (Fin n) ℝ) < 0 then (-1 : ℝ) else 1) =
        1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hi0 : i.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [hi0]
    rw [hrest, mul_one]
    simp
  let T1 : Matrix (Fin n) (Fin n) ℝ := F * (T : Matrix (Fin n) (Fin n) ℝ)
  have hdetT1 : 0 < Matrix.det T1 := by
    rw [Matrix.det_mul, hdetF]
    rcases lt_or_gt_of_ne hdet_ne with hlt | hgt
    · simp only [hlt, ↓reduceIte]; linarith
    · simp only [not_lt.mpr hgt.le, ↓reduceIte, one_mul]; exact hgt
  let s : ℝ := (Matrix.det T1) ^ (-(1 / (n : ℝ)))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hdetT1 _
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hdet_sT1 : Matrix.det (s • T1) = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    dsimp [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdetT1.le]
    have hexp : -(1 / (n : ℝ)) * (n : ℝ) = -1 := by field_simp [hn_ne]
    rw [hexp, Real.rpow_neg_one, inv_mul_cancel₀ hdetT1.ne']
  refine ⟨s, ⟨s • T1, hdet_sT1⟩, hs_pos, fun v ↦ ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ((s • (F * (T : Matrix (Fin n) (Fin n) ℝ))) *ᵥ v) i ^ 2 = _
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow, ← Matrix.mulVec_mulVec]
  congr 1
  simp only [F, Matrix.mulVec_diagonal]
  split_ifs <;> ring

/-- Given `B ∈ GL_n(ℝ)` (`2 ≤ n`), normalize it to `B₀ ∈ SL_n(ℝ)` scaling column `0` by a
positive factor `t > 0`. -/
lemma exists_sl_right_scale (hn : 2 ≤ n) (B : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    ∃ (t : ℝ) (B₀ : Matrix.SpecialLinearGroup (Fin n) ℝ), 0 < t ∧
      (B₀ : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single ⟨0, by omega⟩ (1 : ℝ) =
        t • ((B : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single ⟨0, by omega⟩ (1 : ℝ)) := by
  have hdet_ne : Matrix.det (B : Matrix (Fin n) (Fin n) ℝ) ≠ 0 := by
    intro h0
    have h1 : Matrix.det ((B : Matrix (Fin n) (Fin n) ℝ) *
        ((B⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
      rw [gl_mul_inv, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  let F : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal (fun i : Fin n ↦
      if i.val = 1 ∧ Matrix.det (B : Matrix (Fin n) (Fin n) ℝ) < 0 then (-1 : ℝ) else 1)
  have hdetF : Matrix.det F =
      if Matrix.det (B : Matrix (Fin n) (Fin n) ℝ) < 0 then -1 else 1 := by
    rw [Matrix.det_diagonal]
    have h1mem : (⟨1, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [← Finset.mul_prod_erase Finset.univ _ h1mem]
    have hrest : ∏ i ∈ Finset.univ.erase (⟨1, hn⟩ : Fin n),
        (if i.val = 1 ∧ Matrix.det (B : Matrix (Fin n) (Fin n) ℝ) < 0 then (-1 : ℝ) else 1) =
        1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hi1 : i.val ≠ 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [hi1]
    rw [hrest, mul_one]
    simp
  let B1 : Matrix (Fin n) (Fin n) ℝ := (B : Matrix (Fin n) (Fin n) ℝ) * F
  have hdetB1 : 0 < Matrix.det B1 := by
    rw [Matrix.det_mul, hdetF]
    rcases lt_or_gt_of_ne hdet_ne with hlt | hgt
    · simp only [hlt, ↓reduceIte]; linarith
    · simp only [not_lt.mpr hgt.le, ↓reduceIte, mul_one]; exact hgt
  let t : ℝ := (Matrix.det B1) ^ (-(1 / (n : ℝ)))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hdetB1 _
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hdet_tB1 : Matrix.det (t • B1) = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdetB1.le]
    have hexp : -(1 / (n : ℝ)) * (n : ℝ) = -1 := by field_simp [hn_ne]
    rw [hexp, Real.rpow_neg_one, inv_mul_cancel₀ hdetB1.ne']
  refine ⟨t, ⟨t • B1, hdet_tB1⟩, ht_pos, ?_⟩
  change (t • ((B : Matrix (Fin n) (Fin n) ℝ) * F)) *ᵥ Pi.single ⟨0, by omega⟩ (1 : ℝ) = _
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  have hFe0 : F *ᵥ Pi.single ⟨0, by omega⟩ (1 : ℝ) = Pi.single ⟨0, by omega⟩ (1 : ℝ) := by
    ext i
    simp only [F, Matrix.mulVec_diagonal, Pi.single_apply]
    split_ifs with h1 h2 <;> simp_all
  rw [hFe0]

/-- Proved version of `MuPoly.symSpaceFinsler_bowditch_failure`. -/
theorem symSpaceFinsler_bowditch_failure_proved (hn : 3 ≤ n)
    (N : (Fin n → ℝ) → ℝ)
    (hpos_hom : ∀ (t : ℝ), 0 ≤ t → ∀ x, N (t • x) = t * N x)
    (hperm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), N (x ∘ σ) = N x)
    (hpos : 0 < N (omega1 n))
    (hdiff : DifferentiableAt ℝ N (omega1 n))
    (h : Matrix.SpecialLinearGroup (Fin n) ℝ)
    (hdeg : 3 ≤ (minpoly ℝ (h : Matrix (Fin n) (Fin n) ℝ)).natDegree)
    (R : ℝ) :
    ∃ p q : Matrix.SpecialLinearGroup (Fin n) ℝ,
      N (logSingularValues (p⁻¹ * (h * q))) ≤ N (logSingularValues (p⁻¹ * q)) - R ∧
      N (logSingularValues (p⁻¹ * (h⁻¹ * q))) ≤ N (logSingularValues (p⁻¹ * q)) - R := by
  -- Choose `ε ∈ (0, 1)` so that `N(ω₁^∨) * log(1 / ε) > R + 1`.
  let ε : ℝ := Real.exp (-((max R 0 + 1) / N (omega1 n)))
  have hε_pos : 0 < ε := Real.exp_pos _
  have hlogε : N (omega1 n) * Real.log ε = -(max R 0 + 1) := by
    dsimp [ε]
    rw [Real.log_exp]
    field_simp [hpos.ne']
  -- Build a real basis `w` with `w 0 = v`, `w 1 = h v`, `w 2 = h⁻¹ v`.
  obtain ⟨u, hu⟩ := exists_linIndep_three_of_three_le_natDegree_minpoly
    (h : Matrix (Fin n) (Fin n) ℝ) hdeg
  let v : Fin n → ℝ := (h : Matrix (Fin n) (Fin n) ℝ) *ᵥ u
  have hv_li : LinearIndependent ℝ
      ![v, (h : Matrix (Fin n) (Fin n) ℝ) *ᵥ v,
        ((h⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ v] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hinv_v : ((h⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) *ᵥ v = u := by
      dsimp [v]
      rw [Matrix.mulVec_mulVec, sl_adjugate_mul h, Matrix.one_mulVec]
    have hsum : c 2 • u + c 0 • ((h : Matrix (Fin n) (Fin n) ℝ) *ᵥ u) +
        c 1 • ((h : Matrix (Fin n) (Fin n) ℝ) *ᵥ ((h : Matrix (Fin n) (Fin n) ℝ) *ᵥ u)) = 0 := by
      rw [Fin.sum_univ_three] at hc
      have h1 : c 0 • v + c 1 • ((h : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) + c 2 • u = 0 := by
        simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hinv_v] using hc
      dsimp [v] at h1
      calc c 2 • u + c 0 • ((h : Matrix (Fin n) (Fin n) ℝ) *ᵥ u) +
            c 1 • ((h : Matrix (Fin n) (Fin n) ℝ) *ᵥ ((h : Matrix (Fin n) (Fin n) ℝ) *ᵥ u))
          = c 0 • ((h : Matrix (Fin n) (Fin n) ℝ) *ᵥ u) +
            c 1 • ((h : Matrix (Fin n) (Fin n) ℝ) *ᵥ ((h : Matrix (Fin n) (Fin n) ℝ) *ᵥ u)) +
            c 2 • u := by abel
        _ = 0 := h1
    have hc' := (Fintype.linearIndependent_iff.mp hu) ![c 2, c 0, c 1]
      (by simpa [Fin.sum_univ_three] using hsum)
    intro i
    fin_cases i
    · exact hc' 1
    · exact hc' 2
    · exact hc' 0
  obtain ⟨w, hw, hw_eq⟩ := exists_extend_linearIndependent
    ![v, (h : Matrix (Fin n) (Fin n) ℝ) *ᵥ v,
      ((h⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ v] hv_li
  have hw0 : w ⟨0, by omega⟩ = v := by simpa using hw_eq ⟨0, by omega⟩ (by change 0 < 3; omega)
  have hw1 : w ⟨1, by omega⟩ = (h : Matrix (Fin n) (Fin n) ℝ) *ᵥ v := by
    simpa using hw_eq ⟨1, by omega⟩ (by change 1 < 3; omega)
  have hw2 : w ⟨2, by omega⟩ = ((h⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) *ᵥ v := by
    simpa using hw_eq ⟨2, by omega⟩ (by change 2 < 3; omega)
  let y : Fin n → (Fin n → ℝ) := fun j ↦
    if j.val = 1 ∨ j.val = 2 then ε • Pi.single j (1 : ℝ) else Pi.single j (1 : ℝ)
  have hy : LinearIndependent ℝ y := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hcj := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, y] at hcj
    have hsum : ∑ k : Fin n, c k * (if k.val = 1 ∨ k.val = 2 then
        ε • Pi.single k (1 : ℝ) else Pi.single k (1 : ℝ)) j =
        c j * (if j.val = 1 ∨ j.val = 2 then ε else 1) := by
      rw [Finset.sum_eq_single j]
      · split_ifs <;> simp
      · intro k _ hkj; split_ifs <;> simp [Pi.single_eq_of_ne (Ne.symm hkj)]
      · intro h'; exact (h' (Finset.mem_univ j)).elim
    rw [hsum] at hcj
    have hne : (if j.val = 1 ∨ j.val = 2 then ε else 1) ≠ 0 := by
      split_ifs
      · exact hε_pos.ne'
      · exact one_ne_zero
    exact (mul_eq_zero.mp hcj).resolve_right hne
  let T := glSendBasis (by omega) w y hw hy
  let B := glOfCols (by omega) w hw
  obtain ⟨s, aε, hs_pos, haε⟩ := exists_sl_left_scale (by omega) T
  obtain ⟨t, B₀, ht_pos, hB₀⟩ := exists_sl_right_scale (by omega) B
  let Z0 : Matrix.SpecialLinearGroup (Fin n) ℝ := aε * B₀
  let Zp : Matrix.SpecialLinearGroup (Fin n) ℝ := aε * h * B₀
  let Zm : Matrix.SpecialLinearGroup (Fin n) ℝ := aε * h⁻¹ * B₀
  -- Compute exact column-0 squared norms of `Z0`, `Zp`, `Zm`.
  have hcol_norm : ∀ (Z : Matrix.SpecialLinearGroup (Fin n) ℝ),
      ∑ i : Fin n, ((Z : Matrix (Fin n) (Fin n) ℝ) i ⟨0, by omega⟩) ^ 2 =
        ∑ i : Fin n, ((Z : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single ⟨0, by omega⟩ (1 : ℝ)) i ^ 2 := by
    intro Z
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mulVec_single]
  have hnorm_single : ∀ (k : Fin n) (r : ℝ),
      ∑ i : Fin n, (r • Pi.single k (1 : ℝ) : Fin n → ℝ) i ^ 2 = r ^ 2 := by
    intro k r
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [Pi.single_eq_of_ne hik]
    · intro h'; exact (h' (Finset.mem_univ k)).elim
  have hc0_Z0 : ∑ i : Fin n, ((Z0 : Matrix (Fin n) (Fin n) ℝ) i ⟨0, by omega⟩) ^ 2 =
      (s * t) ^ 2 := by
    rw [hcol_norm, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hB₀,
      haε, Matrix.mulVec_smul, glOfCols_mulVec_single, hw0, ← hw0, glSendBasis_mulVec]
    simp only [y, zero_ne_one, OfNat.zero_ne_ofNat, or_self, ↓reduceIte,
      Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    have h1 : ∑ i : Fin n, (Pi.single ⟨0, by omega⟩ (1 : ℝ) : Fin n → ℝ) i ^ 2 = 1 := by
      simpa using hnorm_single ⟨0, by omega⟩ 1
    rw [h1]
    ring
  have hc0_Zp : ∑ i : Fin n, ((Zp : Matrix (Fin n) (Fin n) ℝ) i ⟨0, by omega⟩) ^ 2 =
      (s * t * ε) ^ 2 := by
    rw [hcol_norm]
    have hmul : (Zp : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single ⟨0, by omega⟩ (1 : ℝ) =
        (aε : Matrix (Fin n) (Fin n) ℝ) *ᵥ
          ((h : Matrix (Fin n) (Fin n) ℝ) *ᵥ
            ((B₀ : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single ⟨0, by omega⟩ (1 : ℝ))) := by
      dsimp only [Zp]
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hmul, hB₀, Matrix.mulVec_smul, haε, Matrix.mulVec_smul, glOfCols_mulVec_single, hw0,
      ← hw1, glSendBasis_mulVec]
    simp only [y, true_or, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    have h1 : ∑ i : Fin n, (Pi.single ⟨1, by omega⟩ (1 : ℝ) : Fin n → ℝ) i ^ 2 = 1 := by
      simpa using hnorm_single ⟨1, by omega⟩ 1
    rw [h1]
    ring
  have hc0_Zm : ∑ i : Fin n, ((Zm : Matrix (Fin n) (Fin n) ℝ) i ⟨0, by omega⟩) ^ 2 =
      (s * t * ε) ^ 2 := by
    rw [hcol_norm]
    have hmul : (Zm : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single ⟨0, by omega⟩ (1 : ℝ) =
        (aε : Matrix (Fin n) (Fin n) ℝ) *ᵥ
          (((h⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ
            ((B₀ : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single ⟨0, by omega⟩ (1 : ℝ))) := by
      dsimp only [Zm]
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hmul, hB₀, Matrix.mulVec_smul, haε, Matrix.mulVec_smul, glOfCols_mulVec_single, hw0,
      ← hw2, glSendBasis_mulVec]
    simp only [y, or_true, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    have h1 : ∑ i : Fin n, (Pi.single ⟨2, by omega⟩ (1 : ℝ) : Fin n → ℝ) i ^ 2 = 1 := by
      simpa using hnorm_single ⟨2, by omega⟩ 1
    rw [h1]
    ring
  -- Apply `cartan_finsler_asymptotic` with `δ = 1 / 4` to `Z0`, `Zp`, `Zm`.
  obtain ⟨M₀, hM₀_ge1, hZ0_asym⟩ :=
    cartan_finsler_asymptotic hn N hpos_hom hperm hdiff Z0 (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨Mp, hMp_ge1, hZp_asym⟩ :=
    cartan_finsler_asymptotic hn N hpos_hom hperm hdiff Zp (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨Mm, hMm_ge1, hZm_asym⟩ :=
    cartan_finsler_asymptotic hn N hpos_hom hperm hdiff Zm (show (0 : ℝ) < 1 / 4 by norm_num)
  let M : ℝ := max M₀ (max Mp Mm)
  have hM_ge0 : M₀ ≤ M := le_max_left _ _
  have hM_gep : Mp ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM_gem : Mm ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM_pos : 0 < M := by linarith
  let D := cartanDiagSL hn M hM_pos
  refine ⟨aε⁻¹, B₀ * D, ?_, ?_⟩
  · have hZ0_eq : (aε⁻¹)⁻¹ * (B₀ * D) = Z0 * D := by simp [Z0, mul_assoc]
    have hZp_eq : (aε⁻¹)⁻¹ * (h * (B₀ * D)) = Zp * D := by simp [Zp, mul_assoc]
    rw [hZ0_eq, hZp_eq]
    have h0 := hZ0_asym M hM_ge0 hM_pos
    have hp := hZp_asym M hM_gep hM_pos
    rw [hc0_Z0] at h0
    rw [hc0_Zp] at hp
    have hlog0 : (1 / 2 : ℝ) * Real.log ((s * t) ^ 2) = Real.log (s * t) := by
      rw [Real.log_pow]; push_cast; ring
    have hlogp : (1 / 2 : ℝ) * Real.log ((s * t * ε) ^ 2) = Real.log (s * t) + Real.log ε := by
      rw [Real.log_pow, Real.log_mul (mul_pos hs_pos ht_pos).ne' hε_pos.ne']
      push_cast; ring
    rw [hlog0] at h0
    rw [hlogp] at hp
    rw [abs_le] at h0 hp
    have hmaxR : R ≤ max R 0 := le_max_left _ _
    linarith only [h0, hp, hlogε, hmaxR]
  · have hZ0_eq : (aε⁻¹)⁻¹ * (B₀ * D) = Z0 * D := by simp [Z0, mul_assoc]
    have hZm_eq : (aε⁻¹)⁻¹ * (h⁻¹ * (B₀ * D)) = Zm * D := by simp [Zm, mul_assoc]
    rw [hZ0_eq, hZm_eq]
    have h0 := hZ0_asym M hM_ge0 hM_pos
    have hm := hZm_asym M hM_gem hM_pos
    rw [hc0_Z0] at h0
    rw [hc0_Zm] at hm
    have hlog0 : (1 / 2 : ℝ) * Real.log ((s * t) ^ 2) = Real.log (s * t) := by
      rw [Real.log_pow]; push_cast; ring
    have hlogm : (1 / 2 : ℝ) * Real.log ((s * t * ε) ^ 2) = Real.log (s * t) + Real.log ε := by
      rw [Real.log_pow, Real.log_mul (mul_pos hs_pos ht_pos).ne' hε_pos.ne']
      push_cast; ring
    rw [hlog0] at h0
    rw [hlogm] at hm
    rw [abs_le] at h0 hm
    have hmaxR : R ≤ max R 0 := le_max_left _ _
    linarith only [h0, hm, hlogε, hmaxR]

/-- Proved version of `MuPoly.symSpaceRiemannian_bowditch_failure`. -/
theorem symSpaceRiemannian_bowditch_failure_proved (hn : 3 ≤ n)
    (h : Matrix.SpecialLinearGroup (Fin n) ℝ)
    (hdeg : 3 ≤ (minpoly ℝ (h : Matrix (Fin n) (Fin n) ℝ)).natDegree)
    (R : ℝ) :
    ∃ p q : Matrix.SpecialLinearGroup (Fin n) ℝ,
      symSpaceRiemannianDist p (h * q) ≤ symSpaceRiemannianDist p q - R ∧
      symSpaceRiemannianDist p (h⁻¹ * q) ≤ symSpaceRiemannianDist p q - R := by
  let N : (Fin n → ℝ) → ℝ := fun x ↦ Real.sqrt (∑ i : Fin n, (x i) ^ 2)
  have hpos_hom : ∀ (t : ℝ), 0 ≤ t → ∀ x, N (t • x) = t * N x := by
    intro t ht x
    dsimp [N]
    have hsum : ∑ i : Fin n, (t * x i) ^ 2 = t ^ 2 * ∑ i : Fin n, (x i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow]
    rw [hsum, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  have hperm : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), N (x ∘ σ) = N x := by
    intro σ x
    dsimp [N]
    congr 1
    exact Equiv.sum_comp σ (fun i ↦ (x i) ^ 2)
  have hsq_pos : 0 < ∑ i : Fin n, (omega1 n i) ^ 2 := by
    have h0 : (0 : ℝ) < (omega1 n ⟨0, by omega⟩) ^ 2 := by simp [omega1]
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum (f := fun i ↦ (omega1 n i) ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, by omega⟩ : Fin n)))
  have hpos : 0 < N (omega1 n) := Real.sqrt_pos.mpr hsq_pos
  have hdiff : DifferentiableAt ℝ N (omega1 n) := by
    let S : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i : Fin n, (x i) ^ 2
    have hS : DifferentiableAt ℝ S (omega1 n) :=
      DifferentiableAt.fun_sum fun i _ ↦
        ((differentiableAt_pi.mp differentiableAt_id) i).pow 2
    have hsqrt : DifferentiableAt ℝ Real.sqrt (S (omega1 n)) :=
      (Real.hasDerivAt_sqrt hsq_pos.ne').differentiableAt
    exact hsqrt.comp (omega1 n) hS
  exact symSpaceFinsler_bowditch_failure_proved hn N hpos_hom hperm hpos hdiff h hdeg R

end BowditchFailure

end MuPoly
end
