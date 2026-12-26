/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Extremal.Statement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Basic properties of the Frobenius norm, extremal ratios, degree-1, and degree-2 lower bounds

This file establishes the Hilbert–Schmidt geometry of `MuPoly.frobNorm` via `PiLp 2`, basic
properties of `MuPoly.frobExtremalRatio` and `MuPoly.muF`, the exact degree-1 (scalar) case, and
the degree-2 minimal-polynomial lower bound together with strict non-attainment in degree 2.
-/

@[expose] public section

namespace MuPoly

open Matrix

section GLHelpers

variable {n : ℕ} {K : Type*} [CommRing K]

/-- Right-inverse cancellation for the underlying matrix of an element of `GL_n(K)`. -/
lemma gl_mul_inv (g : Matrix.GeneralLinearGroup (Fin n) K) :
    (g : Matrix (Fin n) (Fin n) K) *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- Left-inverse cancellation for the underlying matrix of an element of `GL_n(K)`. -/
lemma gl_inv_mul (g : Matrix.GeneralLinearGroup (Fin n) K) :
    ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
      (g : Matrix (Fin n) (Fin n) K) = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

end GLHelpers

section FrobNorm

variable {n : ℕ} {K : Type*} [NormedField K]

/-- View an `n × n` matrix as an element of `PiLp 2` indexed by `Fin n × Fin n`. -/
noncomputable def toFrobLp (M : Matrix (Fin n) (Fin n) K) :
    PiLp 2 (fun _ : Fin n × Fin n ↦ K) :=
  (WithLp.equiv 2 (Fin n × Fin n → K)).symm (fun p ↦ M p.1 p.2)

@[simp]
lemma toFrobLp_zero : toFrobLp (0 : Matrix (Fin n) (Fin n) K) = 0 := by
  ext p
  rfl

@[simp]
lemma toFrobLp_add (A B : Matrix (Fin n) (Fin n) K) :
    toFrobLp (A + B) = toFrobLp A + toFrobLp B := by
  ext p
  rfl

@[simp]
lemma toFrobLp_sub (A B : Matrix (Fin n) (Fin n) K) :
    toFrobLp (A - B) = toFrobLp A - toFrobLp B := by
  ext p
  rfl

@[simp]
lemma toFrobLp_smul (c : K) (A : Matrix (Fin n) (Fin n) K) :
    toFrobLp (c • A) = c • toFrobLp A := by
  ext p
  rfl

omit [NormedField K] in
lemma toFrobLp_injective : Function.Injective (toFrobLp (n := n) (K := K)) := by
  intro A B h
  ext i j
  exact congrArg (fun x ↦ x (i, j)) h

/-- The Frobenius norm equals the `PiLp 2` norm of the flattened matrix. -/
lemma frobNorm_eq_norm_toFrobLp (M : Matrix (Fin n) (Fin n) K) :
    frobNorm M = ‖toFrobLp M‖ := by
  rw [frobNorm, PiLp.norm_eq_of_L2]
  congr 1
  rw [Fintype.sum_prod_type]
  rfl

/-- The square of the Frobenius norm is the sum of squared entry norms. -/
lemma frobNorm_sq (M : Matrix (Fin n) (Fin n) K) :
    frobNorm M ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2 := by
  rw [frobNorm, Real.sq_sqrt]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma frobNorm_nonneg (M : Matrix (Fin n) (Fin n) K) : 0 ≤ frobNorm M := by
  rw [frobNorm_eq_norm_toFrobLp]
  exact norm_nonneg _

lemma frobNorm_eq_zero_iff (M : Matrix (Fin n) (Fin n) K) :
    frobNorm M = 0 ↔ M = 0 := by
  rw [frobNorm_eq_norm_toFrobLp, norm_eq_zero]
  constructor
  · intro h
    exact toFrobLp_injective (h.trans toFrobLp_zero.symm)
  · rintro rfl
    exact toFrobLp_zero

lemma frobNorm_pos_iff (M : Matrix (Fin n) (Fin n) K) :
    0 < frobNorm M ↔ M ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, and_iff_right (frobNorm_nonneg M)]
  exact not_congr (frobNorm_eq_zero_iff M)

lemma frobNorm_smul (c : K) (M : Matrix (Fin n) (Fin n) K) :
    frobNorm (c • M) = ‖c‖ * frobNorm M := by
  rw [frobNorm_eq_norm_toFrobLp, toFrobLp_smul, norm_smul, frobNorm_eq_norm_toFrobLp]

lemma frobNorm_add_le (A B : Matrix (Fin n) (Fin n) K) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  rw [frobNorm_eq_norm_toFrobLp, toFrobLp_add, frobNorm_eq_norm_toFrobLp,
    frobNorm_eq_norm_toFrobLp]
  exact norm_add_le _ _

/-- Every invertible `n × n` matrix with `1 ≤ n` has strictly positive Frobenius norm. -/
lemma frobNorm_gl_pos (hn : 1 ≤ n) (g : Matrix.GeneralLinearGroup (Fin n) K) :
    0 < frobNorm (g : Matrix (Fin n) (Fin n) K) := by
  rw [frobNorm_pos_iff]
  intro h0
  have h1 : (1 : Matrix (Fin n) (Fin n) K) = 0 := by
    have hm := gl_mul_inv g
    rw [h0, zero_mul] at hm
    exact hm.symm
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact one_ne_zero h1

/-- Strict convexity of `frobNorm` over `ℝ` or `ℂ`: equality in the triangle inequality forces
positive proportionality. -/
lemma eq_of_frobNorm_add_eq {K : Type*} [RCLike K] {A B : Matrix (Fin n) (Fin n) K}
    (h : frobNorm (A + B) = frobNorm A + frobNorm B) :
    (frobNorm B : K) • A = (frobNorm A : K) • B := by
  have hsq : ‖toFrobLp A + toFrobLp B‖ ^ 2 = (‖toFrobLp A‖ + ‖toFrobLp B‖) ^ 2 := by
    rw [← toFrobLp_add, ← frobNorm_eq_norm_toFrobLp, ← frobNorm_eq_norm_toFrobLp,
      ← frobNorm_eq_norm_toFrobLp, h]
  have hinner : @inner ℝ _ _ (toFrobLp A) (toFrobLp B) = ‖toFrobLp A‖ * ‖toFrobLp B‖ := by
    rw [norm_add_sq_real] at hsq
    linarith
  have hsub : ‖‖toFrobLp B‖ • toFrobLp A - ‖toFrobLp A‖ • toFrobLp B‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (norm_nonneg _), inner_smul_left, inner_smul_right, hinner]
    simp only [conj_trivial]
    ring
  have hz : ‖toFrobLp B‖ • toFrobLp A - ‖toFrobLp A‖ • toFrobLp B = 0 := by
    have h0 : ‖‖toFrobLp B‖ • toFrobLp A - ‖toFrobLp A‖ • toFrobLp B‖ = 0 := by
      nlinarith [norm_nonneg (‖toFrobLp B‖ • toFrobLp A - ‖toFrobLp A‖ • toFrobLp B)]
    exact norm_eq_zero.mp h0
  have heq : ‖toFrobLp B‖ • toFrobLp A = ‖toFrobLp A‖ • toFrobLp B := sub_eq_zero.mp hz
  apply toFrobLp_injective
  rw [toFrobLp_smul, toFrobLp_smul, frobNorm_eq_norm_toFrobLp, frobNorm_eq_norm_toFrobLp]
  simpa [RCLike.real_smul_eq_coe_smul] using heq

/-- Passing from `GL_n(ℝ)` to `GL_n(ℂ)` preserves the Frobenius norm. -/
lemma frobNorm_map_ofReal (M : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (M.map Complex.ofRealHom) = frobNorm M := by
  simp only [frobNorm, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.norm_real]

lemma frobNorm_toComplexGL (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    frobNorm ((toComplexGL g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      frobNorm (g : Matrix (Fin n) (Fin n) ℝ) := by
  simpa [toComplexGL] using frobNorm_map_ofReal (g : Matrix (Fin n) (Fin n) ℝ)

end FrobNorm

section ExtremalRatio

variable {n : ℕ} {K : Type*} [NormedField K]

lemma frobExtremalRatio_nonneg (h a b : Matrix.GeneralLinearGroup (Fin n) K) :
    0 ≤ frobExtremalRatio h a b := by
  unfold frobExtremalRatio
  exact div_nonneg (le_trans (frobNorm_nonneg _) (le_max_left _ _)) (frobNorm_nonneg _)

lemma frobExtremalRatio_pos (hn : 1 ≤ n) (h a b : Matrix.GeneralLinearGroup (Fin n) K) :
    0 < frobExtremalRatio h a b := by
  unfold frobExtremalRatio
  exact div_pos (lt_of_lt_of_le (frobNorm_gl_pos hn (a * h * b)) (le_max_left _ _))
    (frobNorm_gl_pos hn (a * b))

lemma bddBelow_range_frobExtremalRatio (h : Matrix.GeneralLinearGroup (Fin n) K) :
    BddBelow (Set.range fun p : Matrix.GeneralLinearGroup (Fin n) K ×
      Matrix.GeneralLinearGroup (Fin n) K ↦ frobExtremalRatio h p.1 p.2) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact frobExtremalRatio_nonneg h p.1 p.2⟩

lemma muF_nonneg (h : Matrix.GeneralLinearGroup (Fin n) K) : 0 ≤ muF h := by
  unfold muF
  exact le_ciInf fun p ↦ frobExtremalRatio_nonneg h p.1 p.2

lemma muF_le_frobExtremalRatio (h a b : Matrix.GeneralLinearGroup (Fin n) K) :
    muF h ≤ frobExtremalRatio h a b :=
  ciInf_le (bddBelow_range_frobExtremalRatio h) (a, b)

lemma le_muF {c : ℝ} {h : Matrix.GeneralLinearGroup (Fin n) K}
    (hc : ∀ a b : Matrix.GeneralLinearGroup (Fin n) K, c ≤ frobExtremalRatio h a b) :
    c ≤ muF h :=
  le_ciInf fun p ↦ hc p.1 p.2

lemma muF_le_of_forall_pos {c : ℝ} {h : Matrix.GeneralLinearGroup (Fin n) K}
    (hc : ∀ ε > 0, ∃ a b : Matrix.GeneralLinearGroup (Fin n) K,
      frobExtremalRatio h a b ≤ c + ε) :
    muF h ≤ c := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, b, hab⟩ := hc ((muF h - c) / 2) (by linarith)
  have hle := muF_le_frobExtremalRatio h a b
  linarith

lemma frobExtremalRatio_toComplexGL (h a b : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    frobExtremalRatio (toComplexGL h) (toComplexGL a) (toComplexGL b) =
      frobExtremalRatio h a b := by
  unfold frobExtremalRatio
  rw [← map_mul, ← map_mul, ← map_inv, ← map_mul, ← map_mul, ← map_mul,
    frobNorm_toComplexGL, frobNorm_toComplexGL, frobNorm_toComplexGL]

lemma muF_toComplexGL_le (h : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    muF (toComplexGL h) ≤ muF h :=
  le_muF fun a b ↦ by
    rw [← frobExtremalRatio_toComplexGL]
    exact muF_le_frobExtremalRatio (toComplexGL h) (toComplexGL a) (toComplexGL b)

end ExtremalRatio

section MinPolyBasic

variable {n : ℕ} {K : Type*} [Field K]

lemma isIntegral_matrix (M : Matrix (Fin n) (Fin n) K) : IsIntegral K M :=
  Algebra.IsIntegral.isIntegral M

lemma minpoly_matrix_monic (M : Matrix (Fin n) (Fin n) K) :
    (minpoly K M).Monic :=
  minpoly.monic (isIntegral_matrix M)

lemma minpoly_matrix_ne_zero (M : Matrix (Fin n) (Fin n) K) :
    minpoly K M ≠ 0 :=
  minpoly.ne_zero (isIntegral_matrix M)

lemma natDegree_minpoly_pos (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) K) :
    1 ≤ (minpoly K M).natDegree := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact minpoly.natDegree_pos (isIntegral_matrix M)

/-- A matrix whose minimal polynomial is `X - C α` is the scalar matrix `α • 1`. -/
lemma eq_smul_one_of_minpoly_deg_one {M : Matrix (Fin n) (Fin n) K} {α : K}
    (hm : minpoly K M = Polynomial.X - Polynomial.C α) :
    M = α • (1 : Matrix (Fin n) (Fin n) K) := by
  have h0 : Polynomial.aeval M (minpoly K M) = 0 := minpoly.aeval K M
  rw [hm, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    sub_eq_zero] at h0
  exact h0

/-- If `minpoly K M` has degree `1`, then `M` is a scalar matrix `α • 1` with
`minpoly K M = X - C α`. -/
lemma exists_minpoly_eq_X_sub_C_of_natDegree_eq_one {M : Matrix (Fin n) (Fin n) K}
    (hd : (minpoly K M).natDegree = 1) :
    ∃ α : K, minpoly K M = Polynomial.X - Polynomial.C α := by
  have hmon := minpoly_matrix_monic M
  have hc1 : (minpoly K M).coeff 1 = 1 := by
    rw [← hd]
    exact hmon.coeff_natDegree
  refine ⟨-(minpoly K M).coeff 0, ?_⟩
  conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hd.le, hc1]
  simp [sub_eq_add_neg]

/-- An invertible scalar matrix `α • 1` (with `1 ≤ n`) has `α ≠ 0`. -/
lemma scalar_ne_zero_of_gl (hn : 1 ≤ n) (h : Matrix.GeneralLinearGroup (Fin n) K) {α : K}
    (hα : (h : Matrix (Fin n) (Fin n) K) = α • (1 : Matrix (Fin n) (Fin n) K)) :
    α ≠ 0 := by
  intro h0
  rw [h0, zero_smul] at hα
  have hm := gl_mul_inv h
  rw [hα, zero_mul] at hm
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact one_ne_zero hm.symm

/-- If `M = α • 1` (with `1 ≤ n`), then `minpoly K M = X - C α`. -/
lemma minpoly_smul_one (hn : 1 ≤ n) (α : K) :
    minpoly K (α • (1 : Matrix (Fin n) (Fin n) K)) = Polynomial.X - Polynomial.C α := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 : (minpoly K (α • (1 : Matrix (Fin n) (Fin n) K))).Monic := minpoly_matrix_monic _
  have hdvd : minpoly K (α • (1 : Matrix (Fin n) (Fin n) K)) ∣ Polynomial.X - Polynomial.C α := by
    apply minpoly.dvd
    simp [Algebra.algebraMap_eq_smul_one]
  have hdeg_le : (minpoly K (α • (1 : Matrix (Fin n) (Fin n) K))).natDegree ≤ 1 := by
    have hne : Polynomial.X - Polynomial.C α ≠ 0 := Polynomial.X_sub_C_ne_zero α
    simpa [Polynomial.natDegree_X_sub_C] using Polynomial.natDegree_le_of_dvd hdvd hne
  have hdeg_ge : 1 ≤ (minpoly K (α • (1 : Matrix (Fin n) (Fin n) K))).natDegree :=
    natDegree_minpoly_pos hn _
  have hdeg : (minpoly K (α • (1 : Matrix (Fin n) (Fin n) K))).natDegree = 1 :=
    le_antisymm hdeg_le hdeg_ge
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le h1 (Polynomial.monic_X_sub_C α) hdvd
    (by simp [hdeg])).symm

/-- If `minpoly K h = X^2 - C s * X + C p` for `h ∈ GL_n(K)` (`1 ≤ n`), then `p ≠ 0`. -/
lemma coeff_zero_ne_zero_of_minpoly_quad (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K) {s p : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) =
      Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p) :
    p ≠ 0 := by
  intro hp
  have h0 : Polynomial.aeval (h : Matrix (Fin n) (Fin n) K) (minpoly K _) = 0 := minpoly.aeval K _
  rw [hm, hp, map_zero, add_zero] at h0
  simp only [map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul] at h0
  have hmul : ((h : Matrix (Fin n) (Fin n) K) - s • (1 : Matrix (Fin n) (Fin n) K)) = 0 := by
    have hfact : (h : Matrix (Fin n) (Fin n) K) *
        ((h : Matrix (Fin n) (Fin n) K) - s • 1) = 0 := by
      rw [mul_sub, ← sq, mul_smul_comm, mul_one]
      exact h0
    have := congrArg (((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) * ·) hfact
    simp only [← Matrix.mul_assoc, gl_inv_mul, Matrix.one_mul, Matrix.mul_zero] at this
    exact this
  have hheq : (h : Matrix (Fin n) (Fin n) K) = s • (1 : Matrix (Fin n) (Fin n) K) :=
    sub_eq_zero.mp hmul
  have hm1 : minpoly K (h : Matrix (Fin n) (Fin n) K) = Polynomial.X - Polynomial.C s := by
    rw [hheq]
    exact minpoly_smul_one hn s
  have hdeg1 : (minpoly K (h : Matrix (Fin n) (Fin n) K)).natDegree = 1 := by
    rw [hm1, Polynomial.natDegree_X_sub_C]
  have hdeg2 : (minpoly K (h : Matrix (Fin n) (Fin n) K)).natDegree = 2 := by
    rw [hm, hp, map_zero, add_zero]
    compute_degree!
  omega

/-- Fundamental minimal-polynomial identity for degree-2 invertible matrices:
`h + p • h⁻¹ = s • 1`. -/
lemma add_smul_inv_eq_of_minpoly_quad {h : Matrix.GeneralLinearGroup (Fin n) K} {s p : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) =
      Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p) :
    (h : Matrix (Fin n) (Fin n) K) + p • ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = s • (1 : Matrix (Fin n) (Fin n) K) := by
  have h0 : Polynomial.aeval (h : Matrix (Fin n) (Fin n) K) (minpoly K _) = 0 := minpoly.aeval K _
  rw [hm] at h0
  simp only [map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one] at h0
  have h1 := congrArg (· * ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) :
    Matrix (Fin n) (Fin n) K)) h0
  simp only [add_mul, sub_mul, sq, Matrix.mul_assoc, gl_mul_inv, Matrix.mul_one,
    smul_mul_assoc, Matrix.one_mul, Matrix.zero_mul] at h1
  apply eq_of_sub_eq_zero
  calc (h : Matrix (Fin n) (Fin n) K) + p • ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) - s • (1 : Matrix (Fin n) (Fin n) K)
      = (h : Matrix (Fin n) (Fin n) K) - s • (1 : Matrix (Fin n) (Fin n) K) +
        p • ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by abel
    _ = 0 := h1

end MinPolyBasic

section DegreeOne

variable {n : ℕ} {K : Type*} [NormedField K]

/-- For a scalar matrix `minpoly K h = X - C α`, every pair `(a, b)` gives extremal ratio
`max ‖α‖ ‖α‖⁻¹`. -/
lemma frobExtremalRatio_eq_of_minpoly_deg_one (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K) {α : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) = Polynomial.X - Polynomial.C α)
    (a b : Matrix.GeneralLinearGroup (Fin n) K) :
    frobExtremalRatio h a b = max ‖α‖ ‖α‖⁻¹ := by
  have hval : (h : Matrix (Fin n) (Fin n) K) = α • 1 := eq_smul_one_of_minpoly_deg_one hm
  have hα : α ≠ 0 := scalar_ne_zero_of_gl hn h hval
  have hinv : ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      α⁻¹ • 1 := by
    have hm' := gl_mul_inv h
    rw [hval, smul_mul_assoc, Matrix.one_mul] at hm'
    have := congrArg (α⁻¹ • ·) hm'
    rw [smul_smul, inv_mul_cancel₀ hα, one_smul] at this
    exact this
  have hpos : 0 < frobNorm ((a * b : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) := frobNorm_gl_pos hn (a * b)
  have h1 : ((a * h * b : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      α • ((a * b : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    simp [Units.val_mul, hval]
  have h2 : ((a * h⁻¹ * b : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      α⁻¹ • ((a * b : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    simp [Units.val_mul, hinv]
  unfold frobExtremalRatio
  rw [h1, h2, frobNorm_smul, frobNorm_smul, norm_inv, ← max_mul_of_nonneg _ _ hpos.le,
    mul_div_cancel_right₀ _ hpos.ne']

/-- Degree-1 (scalar) case over any normed field `K`. -/
lemma muF_eq_of_minpoly_deg_one_field (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K) {α : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) = Polynomial.X - Polynomial.C α) :
    muF h = max ‖α‖ ‖α‖⁻¹ := by
  unfold muF
  simp_rw [frobExtremalRatio_eq_of_minpoly_deg_one hn h hm]
  exact ciInf_const

/-- Proved version of `MuPoly.muF_eq_of_minpoly_deg_one`. -/
theorem muF_eq_of_minpoly_deg_one_proved (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) ℂ) {α : ℂ}
    (hm : minpoly ℂ (h : Matrix (Fin n) (Fin n) ℂ) = Polynomial.X - Polynomial.C α) :
    muF h = max ‖α‖ ‖α‖⁻¹ :=
  muF_eq_of_minpoly_deg_one_field hn h hm

/-- Proved version of `MuPoly.frobExtremalRatio_eq_muF_of_minpoly_deg_one`. -/
theorem frobExtremalRatio_eq_muF_of_minpoly_deg_one_proved (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) ℂ) {α : ℂ}
    (hm : minpoly ℂ (h : Matrix (Fin n) (Fin n) ℂ) = Polynomial.X - Polynomial.C α)
    (a b : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    frobExtremalRatio h a b = muF h := by
  rw [frobExtremalRatio_eq_of_minpoly_deg_one hn h hm, muF_eq_of_minpoly_deg_one_proved hn h hm]

end DegreeOne

section DegreeTwoLower

variable {n : ℕ} {K : Type*} [RCLike K]

/-- **Strict degree-2 lower bound over `ℝ` or `ℂ`.** If `minpoly K h = X² - s X + p`, then
`‖s‖ / (1 + ‖p‖) < frobExtremalRatio h a b` for every `a, b ∈ GL_n(K)`. -/
lemma norm_div_one_add_norm_lt_frobExtremalRatio_of_minpoly_quad (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K) {s p : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) =
      Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p)
    (a b : Matrix.GeneralLinearGroup (Fin n) K) :
    ‖s‖ / (1 + ‖p‖) < frobExtremalRatio h a b := by
  have hp : p ≠ 0 := coeff_zero_ne_zero_of_minpoly_quad hn h hm
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hden_pos : 0 < 1 + ‖p‖ := by linarith
  by_cases hs : s = 0
  · rw [hs, norm_zero, zero_div]
    exact frobExtremalRatio_pos hn h a b
  have hid := add_smul_inv_eq_of_minpoly_quad hm
  let X : Matrix (Fin n) (Fin n) K :=
    ((a * h * b : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)
  let Y : Matrix (Fin n) (Fin n) K :=
    p • ((a * h⁻¹ * b : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)
  let Z : Matrix (Fin n) (Fin n) K :=
    ((a * b : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hXY : X + Y = s • Z := by
    have hmul := congrArg (fun M ↦ (a : Matrix (Fin n) (Fin n) K) * M *
      (b : Matrix (Fin n) (Fin n) K)) hid
    simpa [X, Y, Z, Units.val_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      Matrix.mul_assoc] using hmul
  have hZpos : 0 < frobNorm Z := frobNorm_gl_pos hn (a * b)
  have hXpos : 0 < frobNorm X := frobNorm_gl_pos hn (a * h * b)
  have hYnorm : frobNorm Y = ‖p‖ * frobNorm ((a * h⁻¹ * b : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) := frobNorm_smul p _
  set M := max (frobNorm X)
    (frobNorm ((a * h⁻¹ * b : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K))
  have htri : ‖s‖ * frobNorm Z ≤ frobNorm X + frobNorm Y := by
    rw [← frobNorm_smul, ← hXY]
    exact frobNorm_add_le X Y
  have hmax_le : frobNorm X + frobNorm Y ≤ (1 + ‖p‖) * M := by
    rw [hYnorm]
    have h1 : frobNorm X ≤ M := le_max_left _ _
    have h2 : frobNorm ((a * h⁻¹ * b : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) ≤ M := le_max_right _ _
    nlinarith
  have hle : ‖s‖ / (1 + ‖p‖) ≤ frobExtremalRatio h a b := by
    change ‖s‖ / (1 + ‖p‖) ≤ M / frobNorm Z
    rw [div_le_div_iff₀ hden_pos hZpos]
    linarith
  refine lt_of_le_of_ne hle ?_
  intro heq
  change ‖s‖ / (1 + ‖p‖) = M / frobNorm Z at heq
  have hmul_eq : ‖s‖ * frobNorm Z = (1 + ‖p‖) * M := by
    have := (div_eq_div_iff hden_pos.ne' hZpos.ne').mp heq
    linarith
  have htri_eq : frobNorm (X + Y) = frobNorm X + frobNorm Y := by
    rw [hXY, frobNorm_smul]
    linarith
  have hmax_eq : frobNorm X + frobNorm Y = (1 + ‖p‖) * M := by linarith
  have hXeqM : frobNorm X = M := by
    have h1 : frobNorm X ≤ M := le_max_left _ _
    have h2 : frobNorm ((a * h⁻¹ * b : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) ≤ M := le_max_right _ _
    rw [hYnorm] at hmax_eq
    nlinarith
  have hYeqM : frobNorm ((a * h⁻¹ * b : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = M := by
    have h1 : frobNorm X ≤ M := le_max_left _ _
    have h2 : frobNorm ((a * h⁻¹ * b : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) ≤ M := le_max_right _ _
    rw [hYnorm] at hmax_eq
    nlinarith
  have hprop := eq_of_frobNorm_add_eq htri_eq
  rw [hYnorm, hYeqM, hXeqM] at hprop
  have hMne : (M : K) ≠ 0 := by
    rw [← hXeqM]
    exact_mod_cast hXpos.ne'
  have hcancel : (‖p‖ : K) • X = Y := by
    have hprop' : (M : K) • ((‖p‖ : K) • X) = (M : K) • Y := by
      rw [smul_smul, mul_comm, ← RCLike.ofReal_mul]
      exact hprop
    have := congrArg ((M : K)⁻¹ • ·) hprop'
    rw [inv_smul_smul₀ hMne, inv_smul_smul₀ hMne] at this
    exact this
  -- Cancel `a` on the left and `b` on the right to obtain `‖p‖ • h = p • h⁻¹`.
  have hcancel_ab : (‖p‖ : K) • (h : Matrix (Fin n) (Fin n) K) =
      p • ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    have h1 := congrArg (fun T ↦ ((a⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) * T * ((b⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K)) hcancel
    simp only [X, Y, Units.val_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc,
      gl_mul_inv, Matrix.mul_one] at h1
    simpa only [← Matrix.mul_assoc, gl_inv_mul, Matrix.one_mul] using h1
  -- Substitute into `h + p • h⁻¹ = s • 1` to get `(1 + ‖p‖) • h = s • 1`, contradicting deg 2.
  have hscalar_eq : (1 + (‖p‖ : K)) • (h : Matrix (Fin n) (Fin n) K) =
      s • (1 : Matrix (Fin n) (Fin n) K) := by
    rw [add_smul, one_smul, hcancel_ab]
    exact hid
  have h1p_ne : (1 + (‖p‖ : K)) ≠ 0 := by
    rw [← RCLike.ofReal_one, ← RCLike.ofReal_add]
    exact_mod_cast hden_pos.ne'
  have hscalar : (h : Matrix (Fin n) (Fin n) K) =
      ((1 + (‖p‖ : K))⁻¹ * s) • (1 : Matrix (Fin n) (Fin n) K) := by
    have := congrArg ((1 + (‖p‖ : K))⁻¹ • ·) hscalar_eq
    simpa [smul_smul, inv_mul_cancel₀ h1p_ne] using this
  have hdeg1 : (minpoly K (h : Matrix (Fin n) (Fin n) K)).natDegree = 1 := by
    rw [hscalar, minpoly_smul_one hn, Polynomial.natDegree_X_sub_C]
  have hdeg2 : (minpoly K (h : Matrix (Fin n) (Fin n) K)).natDegree = 2 := by
    rw [hm]
    compute_degree!
  omega

/-- Degree-2 lower bound on `μ_F(h)` over `ℝ` or `ℂ`. -/
lemma norm_div_one_add_norm_le_muF_of_minpoly_quad (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K) {s p : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) =
      Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p) :
    ‖s‖ / (1 + ‖p‖) ≤ muF h :=
  le_muF fun a b ↦ (norm_div_one_add_norm_lt_frobExtremalRatio_of_minpoly_quad hn h hm a b).le

end DegreeTwoLower

end MuPoly
end
