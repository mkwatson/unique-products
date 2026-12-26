/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Extremal.Padic.Statement
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Basic ultrametric matrix-norm lemmas, degree-1 formula, and degree-2 lower bound

This file develops the basic calculus of the entrywise max norm `maxNorm`, the extremal ratio
`maxExtremalRatio`, and the universal infimum `muUltra` over a nontrivially valued non-archimedean
field `K`. It proves:

* Ultrametric triangle inequality, submultiplicativity, and `SL_n(𝒪_K)` adjugate/inverse bounds.
* The degree-1 (scalar) exact formula `muUltra_eq_of_minpoly_deg_one_proved` and universal
  attainment `maxExtremalRatio_eq_muUltra_of_minpoly_deg_one_proved`.
* The degree-2 lower bound `‖s‖ / max 1 ‖p‖ ≤ muUltra h` from `h + p • h⁻¹ = s • 1` and the
  ultrametric inequality.
* Strict non-attainment whenever `muUltra h = 0` (`muUltra_lt_maxExtremalRatio_of_zero_proved`).
-/

@[expose] public section

namespace PadicMu

open Matrix

section GLBasics

variable {n : ℕ} {K : Type*} [CommRing K]

/-- Product of a `GL_n` element with its inverse as matrices. -/
lemma gl_mul_inv (g : Matrix.GeneralLinearGroup (Fin n) K) :
    (g : Matrix (Fin n) (Fin n) K) * ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- Product of the inverse of a `GL_n` element with itself as matrices. -/
lemma gl_inv_mul (g : Matrix.GeneralLinearGroup (Fin n) K) :
    ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
      (g : Matrix (Fin n) (Fin n) K) = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

end GLBasics

section GeneralNormedField

variable {n : ℕ} {K : Type*} [NormedField K]

/-- `maxNorm` is always nonnegative. -/
lemma maxNorm_nonneg (M : Matrix (Fin n) (Fin n) K) : 0 ≤ maxNorm M :=
  NNReal.coe_nonneg _

/-- Entrywise bound `‖M i j‖ ≤ maxNorm M`. -/
lemma norm_entry_le_maxNorm (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    ‖M i j‖ ≤ maxNorm M := by
  unfold maxNorm
  exact_mod_cast Finset.le_sup (f := fun p : Fin n × Fin n ↦ ‖M p.1 p.2‖₊)
    (Finset.mem_univ (i, j))

/-- Characterization of `maxNorm M ≤ c` for `0 ≤ c`. -/
lemma maxNorm_le_iff {M : Matrix (Fin n) (Fin n) K} {c : ℝ} (hc : 0 ≤ c) :
    maxNorm M ≤ c ↔ ∀ i j : Fin n, ‖M i j‖ ≤ c := by
  constructor
  · intro h i j
    exact (norm_entry_le_maxNorm M i j).trans h
  · intro h
    unfold maxNorm
    lift c to NNReal using hc
    exact_mod_cast Finset.sup_le fun p _ ↦ by exact_mod_cast h p.1 p.2

/-- Lower bound on `maxNorm M` from a single entry. -/
lemma le_maxNorm_of_entry {M : Matrix (Fin n) (Fin n) K} {c : ℝ} (i j : Fin n)
    (h : c ≤ ‖M i j‖) : c ≤ maxNorm M :=
  h.trans (norm_entry_le_maxNorm M i j)

/-- `maxNorm 0 = 0`. -/
@[simp]
lemma maxNorm_zero : maxNorm (0 : Matrix (Fin n) (Fin n) K) = 0 := by
  apply le_antisymm _ (maxNorm_nonneg _)
  rw [maxNorm_le_iff le_rfl]
  intro i j
  simp

/-- `maxNorm M = 0 ↔ M = 0`. -/
lemma maxNorm_eq_zero_iff (M : Matrix (Fin n) (Fin n) K) :
    maxNorm M = 0 ↔ M = 0 := by
  constructor
  · intro h
    ext i j
    have hle : ‖M i j‖ ≤ 0 := h ▸ norm_entry_le_maxNorm M i j
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  · rintro rfl
    exact maxNorm_zero

/-- `0 < maxNorm M ↔ M ≠ 0`. -/
lemma maxNorm_pos_iff (M : Matrix (Fin n) (Fin n) K) :
    0 < maxNorm M ↔ M ≠ 0 := by
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨_, hne⟩ h0
    exact hne (maxNorm_eq_zero_iff M |>.mpr h0).symm
  · intro hne
    exact ⟨maxNorm_nonneg M, fun h0 ↦ hne ((maxNorm_eq_zero_iff M).mp h0.symm)⟩

/-- Scalar homogeneity of `maxNorm`. -/
lemma maxNorm_smul (c : K) (M : Matrix (Fin n) (Fin n) K) :
    maxNorm (c • M) = ‖c‖ * maxNorm M := by
  apply le_antisymm
  · rw [maxNorm_le_iff (mul_nonneg (norm_nonneg c) (maxNorm_nonneg M))]
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_entry_le_maxNorm M i j) (norm_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hcpos]
      rw [maxNorm_le_iff (div_nonneg (maxNorm_nonneg _) hcpos.le)]
      intro i j
      rw [le_div_iff₀' hcpos, ← norm_mul]
      simpa [Matrix.smul_apply, smul_eq_mul] using norm_entry_le_maxNorm (c • M) i j

/-- `maxNorm (-M) = maxNorm M`. -/
@[simp]
lemma maxNorm_neg (M : Matrix (Fin n) (Fin n) K) : maxNorm (-M) = maxNorm M := by
  have h := maxNorm_smul (-1 : K) M
  simpa using h

/-- `maxNorm Mᵀ = maxNorm M`. -/
@[simp]
lemma maxNorm_transpose (M : Matrix (Fin n) (Fin n) K) : maxNorm Mᵀ = maxNorm M := by
  apply le_antisymm
  · rw [maxNorm_le_iff (maxNorm_nonneg M)]
    intro i j
    exact norm_entry_le_maxNorm M j i
  · rw [maxNorm_le_iff (maxNorm_nonneg Mᵀ)]
    intro i j
    exact norm_entry_le_maxNorm Mᵀ j i

/-- `maxNorm 1 = 1` whenever `1 ≤ n`. -/
lemma maxNorm_one (hn : 1 ≤ n) : maxNorm (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  apply le_antisymm
  · rw [maxNorm_le_iff zero_le_one]
    intro i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · refine le_maxNorm_of_entry ⟨0, hn⟩ ⟨0, hn⟩ ?_
    simp

/-- Every invertible matrix of size `n ≥ 1` has strictly positive `maxNorm`. -/
lemma maxNorm_gl_pos (hn : 1 ≤ n) (g : Matrix.GeneralLinearGroup (Fin n) K) :
    0 < maxNorm (g : Matrix (Fin n) (Fin n) K) := by
  rw [maxNorm_pos_iff]
  intro h0
  have h1 : (1 : Matrix (Fin n) (Fin n) K) = 0 := by
    rw [← gl_mul_inv g, h0, Matrix.zero_mul]
  have h00 := congrFun (congrFun h1 ⟨0, hn⟩) ⟨0, hn⟩
  simp at h00

/-- Every `maxExtremalRatio` is nonnegative. -/
lemma maxExtremalRatio_nonneg (h a b : Matrix.GeneralLinearGroup (Fin n) K) :
    0 ≤ maxExtremalRatio h a b := by
  unfold maxExtremalRatio
  exact div_nonneg (le_trans (maxNorm_nonneg _) (le_max_left _ _)) (maxNorm_nonneg _)

/-- Every `maxExtremalRatio` is strictly positive for `n ≥ 1`. -/
lemma maxExtremalRatio_pos (hn : 1 ≤ n) (h a b : Matrix.GeneralLinearGroup (Fin n) K) :
    0 < maxExtremalRatio h a b := by
  unfold maxExtremalRatio
  exact div_pos (lt_of_lt_of_le (maxNorm_gl_pos hn (a * h * b)) (le_max_left _ _))
    (maxNorm_gl_pos hn (a * b))

/-- The set of extremal ratios is bounded below by `0`. -/
lemma bddBelow_range_maxExtremalRatio (h : Matrix.GeneralLinearGroup (Fin n) K) :
    BddBelow (Set.range fun p : Matrix.GeneralLinearGroup (Fin n) K ×
      Matrix.GeneralLinearGroup (Fin n) K ↦ maxExtremalRatio h p.1 p.2) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact maxExtremalRatio_nonneg h p.1 p.2⟩

/-- `0 ≤ muUltra h`. -/
lemma muUltra_nonneg (h : Matrix.GeneralLinearGroup (Fin n) K) : 0 ≤ muUltra h :=
  le_ciInf fun p ↦ maxExtremalRatio_nonneg h p.1 p.2

/-- `muUltra h ≤ maxExtremalRatio h a b` for all `a, b ∈ GL_n(K)`. -/
lemma muUltra_le_maxExtremalRatio (h a b : Matrix.GeneralLinearGroup (Fin n) K) :
    muUltra h ≤ maxExtremalRatio h a b :=
  ciInf_le (bddBelow_range_maxExtremalRatio h) (a, b)

/-- Lower bound criterion for `muUltra h`. -/
lemma le_muUltra {c : ℝ} {h : Matrix.GeneralLinearGroup (Fin n) K}
    (hc : ∀ a b : Matrix.GeneralLinearGroup (Fin n) K, c ≤ maxExtremalRatio h a b) :
    c ≤ muUltra h :=
  le_ciInf fun p ↦ hc p.1 p.2

/-- Upper bound criterion for `muUltra h` via arbitrary positive slack. -/
lemma muUltra_le_of_forall_pos {c : ℝ} {h : Matrix.GeneralLinearGroup (Fin n) K}
    (hc : ∀ ε : ℝ, 0 < ε → ∃ a b : Matrix.GeneralLinearGroup (Fin n) K,
      maxExtremalRatio h a b ≤ c + ε) :
    muUltra h ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨a, b, hab⟩ := hc ε hε
  exact (muUltra_le_maxExtremalRatio h a b).trans hab

/-- **Strict non-attainment when `μ_∞(h) = 0`.** -/
theorem muUltra_lt_maxExtremalRatio_of_zero_proved (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K)
    (h0 : muUltra h = 0) (a b : Matrix.GeneralLinearGroup (Fin n) K) :
    muUltra h < maxExtremalRatio h a b := by
  rw [h0]
  exact maxExtremalRatio_pos hn h a b

end GeneralNormedField

section UltrametricNorm

variable {n : ℕ} {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- Ultrametric inequality for `maxNorm`: `‖A + B‖_∞ ≤ max ‖A‖_∞ ‖B‖_∞`. -/
lemma maxNorm_add_le (A B : Matrix (Fin n) (Fin n) K) :
    maxNorm (A + B) ≤ max (maxNorm A) (maxNorm B) := by
  rw [maxNorm_le_iff (le_trans (maxNorm_nonneg A) (le_max_left _ _))]
  intro i j
  rw [Matrix.add_apply]
  exact (IsUltrametricDist.norm_add_le_max (A i j) (B i j)).trans
    (max_le_max (norm_entry_le_maxNorm A i j) (norm_entry_le_maxNorm B i j))

/-- Ultrametric inequality for subtraction in `maxNorm`. -/
lemma maxNorm_sub_le (A B : Matrix (Fin n) (Fin n) K) :
    maxNorm (A - B) ≤ max (maxNorm A) (maxNorm B) := by
  rw [sub_eq_add_neg]
  simpa [maxNorm_neg] using maxNorm_add_le A (-B)

/-- Ultrametric norm bound for finite sums in `K`. -/
lemma norm_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → K) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ c) : ‖∑ i ∈ s, f i‖ ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

/-- Ultrametric submultiplicativity of `maxNorm`: `‖A * B‖_∞ ≤ ‖A‖_∞ * ‖B‖_∞`. -/
lemma maxNorm_mul_le (A B : Matrix (Fin n) (Fin n) K) :
    maxNorm (A * B) ≤ maxNorm A * maxNorm B := by
  rw [maxNorm_le_iff (mul_nonneg (maxNorm_nonneg A) (maxNorm_nonneg B))]
  intro i j
  rw [Matrix.mul_apply]
  refine norm_finset_sum_le Finset.univ _ (mul_nonneg (maxNorm_nonneg A) (maxNorm_nonneg B)) ?_
  intro k _
  rw [norm_mul]
  exact mul_le_mul (norm_entry_le_maxNorm A i k) (norm_entry_le_maxNorm B k j)
    (norm_nonneg _) (maxNorm_nonneg A)

/-- In an ultrametric normed field, every natural number cast has norm at most `1`. -/
lemma norm_natCast_le_one (m : ℕ) : ‖(m : K)‖ ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp))

/-- In an ultrametric normed field, every integer cast has norm at most `1`. -/
lemma norm_intCast_le_one (z : ℤ) : ‖(z : K)‖ ≤ 1 := by
  cases z with
  | ofNat m => simpa using norm_natCast_le_one (K := K) m
  | negSucc m =>
    rw [Int.cast_negSucc, norm_neg]
    exact norm_natCast_le_one (K := K) (m + 1)

/-- In an ultrametric normed field, the norm of a determinant is bounded by the `r`-th power of an
entrywise bound. -/
lemma norm_det_le_pow {r : ℕ} (M : Matrix (Fin r) (Fin r) K) {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ i j, ‖M i j‖ ≤ c) : ‖M.det‖ ≤ c ^ r := by
  rw [Matrix.det_apply]
  refine norm_finset_sum_le Finset.univ _ (pow_nonneg hc r) fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, norm_mul, norm_prod]
  have hsign : ‖((Equiv.Perm.sign σ : ℤ) : K)‖ ≤ 1 := norm_intCast_le_one _
  calc ‖((Equiv.Perm.sign σ : ℤ) : K)‖ * ∏ i : Fin r, ‖M (σ i) i‖
      ≤ 1 * ∏ _i : Fin r, c := by
        refine mul_le_mul hsign ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
        gcongr with i
        exact hM (σ i) i
    _ = c ^ r := by simp

/-- If `maxNorm M ≤ 1`, then `maxNorm (adjugate M) ≤ 1`. -/
lemma maxNorm_adjugate_le_one (M : Matrix (Fin n) (Fin n) K) (hM : maxNorm M ≤ 1) :
    maxNorm (Matrix.adjugate M) ≤ 1 := by
  rw [maxNorm_le_iff zero_le_one]
  intro i j
  rw [Matrix.adjugate_apply]
  have hsub : ∀ a b : Fin n, ‖Matrix.updateRow M j (Pi.single i (1 : K)) a b‖ ≤ 1 := by
    intro a b
    by_cases ha : a = j
    · subst ha
      rw [Matrix.updateRow_self]
      by_cases hb : b = i <;> simp [hb]
    · rw [Matrix.updateRow_ne ha]
      exact (norm_entry_le_maxNorm M a b).trans hM
  simpa using norm_det_le_pow (Matrix.updateRow M j (Pi.single i (1 : K))) zero_le_one hsub

/-- If `h ∈ SL_n(K)` has integral entries (`maxNorm h ≤ 1`), then `h⁻¹` also has
`maxNorm h⁻¹ ≤ 1`. -/
lemma maxNorm_sl_inv_le_one (h : Matrix.SpecialLinearGroup (Fin n) K)
    (hint : maxNorm (h : Matrix (Fin n) (Fin n) K) ≤ 1) :
    maxNorm ((h⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) ≤ 1 := by
  have hinv : ((h⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      Matrix.adjugate (h : Matrix (Fin n) (Fin n) K) := by
    rfl
  rw [hinv]
  exact maxNorm_adjugate_le_one _ hint

/-- Every `h ∈ SL_n(K)` with `maxNorm h ≤ 1` and `1 ≤ n` satisfies `maxNorm h = 1`. -/
lemma maxNorm_sl_eq_one_of_le_one (hn : 1 ≤ n) (h : Matrix.SpecialLinearGroup (Fin n) K)
    (hint : maxNorm (h : Matrix (Fin n) (Fin n) K) ≤ 1) :
    maxNorm (h : Matrix (Fin n) (Fin n) K) = 1 := by
  apply le_antisymm hint
  have hinv : maxNorm ((h⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) ≤ 1 := maxNorm_sl_inv_le_one h hint
  have hprod : (h : Matrix (Fin n) (Fin n) K) *
      ((h⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
    have := congrArg Subtype.val (mul_inv_cancel h)
    exact this
  have h1 : (1 : ℝ) ≤ maxNorm (h : Matrix (Fin n) (Fin n) K) *
      maxNorm ((h⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    rw [← maxNorm_one (K := K) hn, ← hprod]
    exact maxNorm_mul_le _ _
  calc (1 : ℝ)
      ≤ maxNorm (h : Matrix (Fin n) (Fin n) K) *
          maxNorm ((h⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := h1
    _ ≤ maxNorm (h : Matrix (Fin n) (Fin n) K) * 1 :=
        mul_le_mul_of_nonneg_left hinv (maxNorm_nonneg _)
    _ = maxNorm (h : Matrix (Fin n) (Fin n) K) := mul_one _

end UltrametricNorm

section MinpolyBasics

variable {n : ℕ} {K : Type*} [Field K]

/-- Every finite square matrix over a field is integral over that field. -/
lemma isIntegral_matrix (M : Matrix (Fin n) (Fin n) K) : IsIntegral K M :=
  Algebra.IsIntegral.isIntegral M

/-- The minimal polynomial of a matrix over a field is monic. -/
lemma minpoly_matrix_monic (M : Matrix (Fin n) (Fin n) K) : (minpoly K M).Monic :=
  minpoly.monic (isIntegral_matrix M)

/-- The minimal polynomial of a matrix over a field is nonzero. -/
lemma minpoly_matrix_ne_zero (M : Matrix (Fin n) (Fin n) K) : minpoly K M ≠ 0 :=
  (minpoly_matrix_monic M).ne_zero

/-- For `n ≥ 1`, the minimal polynomial of any `n × n` matrix has positive degree. -/
lemma natDegree_minpoly_pos (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) K) :
    0 < (minpoly K M).natDegree := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact minpoly.natDegree_pos (isIntegral_matrix M)

/-- If `minpoly K M = X - C α`, then `M = α • 1`. -/
lemma eq_smul_one_of_minpoly_deg_one {M : Matrix (Fin n) (Fin n) K} {α : K}
    (hm : minpoly K M = Polynomial.X - Polynomial.C α) :
    M = α • (1 : Matrix (Fin n) (Fin n) K) := by
  have h0 : Polynomial.aeval M (minpoly K M) = 0 := minpoly.aeval K M
  rw [hm, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    sub_eq_zero] at h0
  exact h0

/-- A monic polynomial of degree `1` is `X - C α`. -/
lemma exists_minpoly_eq_X_sub_C_of_natDegree_eq_one {M : Matrix (Fin n) (Fin n) K}
    (hdeg : (minpoly K M).natDegree = 1) :
    ∃ α : K, minpoly K M = Polynomial.X - Polynomial.C α := by
  have hmon := minpoly_matrix_monic M
  refine ⟨-(minpoly K M).coeff 0, ?_⟩
  have hlc : (minpoly K M).coeff 1 = 1 := by
    rw [← hdeg]
    exact hmon.leadingCoeff
  conv_lhs =>
    rw [Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le hdeg.le)]
  rw [hlc, map_one, one_mul, map_neg, sub_neg_eq_add]

/-- A scalar matrix in `GL_n(K)` (`n ≥ 1`) has nonzero scalar. -/
lemma scalar_ne_zero_of_gl (hn : 1 ≤ n) (h : Matrix.GeneralLinearGroup (Fin n) K) {α : K}
    (hα : (h : Matrix (Fin n) (Fin n) K) = α • (1 : Matrix (Fin n) (Fin n) K)) :
    α ≠ 0 := by
  intro h0
  have hzero : (h : Matrix (Fin n) (Fin n) K) = 0 := by simpa [h0] using hα
  have h1 : (1 : Matrix (Fin n) (Fin n) K) = 0 := by
    rw [← gl_mul_inv h, hzero, Matrix.zero_mul]
  have h00 := congrFun (congrFun h1 ⟨0, hn⟩) ⟨0, hn⟩
  simp at h00

/-- For `n ≥ 1`, `minpoly K (α • 1) = X - C α`. -/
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

/-- The constant term of a quadratic minimal polynomial of `h ∈ GL_n(K)` is nonzero. -/
lemma coeff_zero_ne_zero_of_minpoly_quad (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K) {s p : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) =
      Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p) :
    p ≠ 0 := by
  intro hp
  have h0 : Polynomial.aeval (h : Matrix (Fin n) (Fin n) K)
      (minpoly K (h : Matrix (Fin n) (Fin n) K)) = 0 := minpoly.aeval K _
  rw [hm, hp, map_zero, add_zero, map_sub, map_pow, map_mul, Polynomial.aeval_X,
    Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, sq] at h0
  have h1 : ((h : Matrix (Fin n) (Fin n) K) - s • (1 : Matrix (Fin n) (Fin n) K)) *
      (h : Matrix (Fin n) (Fin n) K) = 0 := by
    rw [Matrix.sub_mul]
    exact h0
  have h2 : (h : Matrix (Fin n) (Fin n) K) - s • (1 : Matrix (Fin n) (Fin n) K) = 0 := by
    have := congrArg (· * ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K)) h1
    simpa [Matrix.mul_assoc, gl_mul_inv] using this
  have heq : (h : Matrix (Fin n) (Fin n) K) = s • (1 : Matrix (Fin n) (Fin n) K) :=
    sub_eq_zero.mp h2
  have hdeg1 : (minpoly K (h : Matrix (Fin n) (Fin n) K)).natDegree = 1 := by
    rw [heq, minpoly_smul_one hn s, Polynomial.natDegree_X_sub_C]
  have hdeg2 : (minpoly K (h : Matrix (Fin n) (Fin n) K)).natDegree = 2 := by
    rw [hm]
    compute_degree!
  omega

/-- From `minpoly K h = X² - C s * X + C p`, we deduce the fundamental identity
`h + p • h⁻¹ = s • 1`. -/
lemma add_smul_inv_eq_of_minpoly_quad {h : Matrix.GeneralLinearGroup (Fin n) K} {s p : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) =
      Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p) :
    (h : Matrix (Fin n) (Fin n) K) +
      p • ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
    s • (1 : Matrix (Fin n) (Fin n) K) := by
  have h0 : Polynomial.aeval (h : Matrix (Fin n) (Fin n) K)
      (minpoly K (h : Matrix (Fin n) (Fin n) K)) = 0 := minpoly.aeval K _
  rw [hm] at h0
  simp only [map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one] at h0
  have hmul := congrArg (· * ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) :
    Matrix (Fin n) (Fin n) K)) h0
  simp only [add_mul, sub_mul, sq, Matrix.mul_assoc, gl_mul_inv, Matrix.mul_one,
    smul_mul_assoc, Matrix.one_mul, Matrix.zero_mul] at hmul
  apply eq_of_sub_eq_zero
  calc (h : Matrix (Fin n) (Fin n) K) +
        p • ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) -
        s • (1 : Matrix (Fin n) (Fin n) K)
      = (h : Matrix (Fin n) (Fin n) K) - s • (1 : Matrix (Fin n) (Fin n) K) +
        p • ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by abel
    _ = 0 := hmul

/-- Expansion of `(X - C α) * (X - C β)` as `X² - C (α + β) * X + C (α * β)`. -/
lemma prod_X_sub_C_eq_quad {R : Type*} [CommRing R] (α β : R) :
    (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) =
      Polynomial.X ^ 2 - Polynomial.C (α + β) * Polynomial.X + Polynomial.C (α * β) := by
  simp only [map_add, map_mul]
  ring

end MinpolyBasics

section DegreeOne

variable {n : ℕ} {K : Type*} [NontriviallyNormedField K]

/-- For a scalar matrix `minpoly K h = X - C α`, every pair `(a, b)` gives exact ratio
`max ‖α‖ ‖α‖⁻¹`. -/
lemma maxExtremalRatio_eq_of_minpoly_deg_one (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K) {α : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) = Polynomial.X - Polynomial.C α)
    (a b : Matrix.GeneralLinearGroup (Fin n) K) :
    maxExtremalRatio h a b = max ‖α‖ ‖α‖⁻¹ := by
  have hmat : (h : Matrix (Fin n) (Fin n) K) = α • (1 : Matrix (Fin n) (Fin n) K) :=
    eq_smul_one_of_minpoly_deg_one hm
  have hα : α ≠ 0 := scalar_ne_zero_of_gl hn h hmat
  have hinv : ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      α⁻¹ • (1 : Matrix (Fin n) (Fin n) K) := by
    have h1 := gl_mul_inv h
    rw [hmat, Matrix.smul_mul, Matrix.one_mul] at h1
    have h2 := congrArg (α⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hα, one_smul] at h2
    exact h2
  have hahb : ((a * h * b : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      α • ((a * b : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    simp only [Units.val_mul, hmat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hahib : ((a * h⁻¹ * b : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      α⁻¹ • ((a * b : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    simp only [Units.val_mul, hinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hpos : 0 < maxNorm ((a * b : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) := maxNorm_gl_pos hn (a * b)
  unfold maxExtremalRatio
  rw [hahb, hahib, maxNorm_smul, maxNorm_smul, norm_inv, ← max_mul_of_nonneg _ _ hpos.le,
    mul_div_cancel_right₀ _ hpos.ne']

/-- **Degree-1 (scalar) case.** If `minpoly K h = X - C α`, then `μ_∞(h) = max ‖α‖ ‖α‖⁻¹`. -/
theorem muUltra_eq_of_minpoly_deg_one_proved (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K) {α : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) = Polynomial.X - Polynomial.C α) :
    muUltra h = max ‖α‖ ‖α‖⁻¹ := by
  apply le_antisymm
  · exact (muUltra_le_maxExtremalRatio h 1 1).trans_eq
      (maxExtremalRatio_eq_of_minpoly_deg_one hn h hm 1 1)
  · exact le_muUltra fun a b ↦ (maxExtremalRatio_eq_of_minpoly_deg_one hn h hm a b).ge

/-- For a scalar matrix (`minpoly K h = X - C α`), every pair `(a, b)` attains `μ_∞(h)`. -/
theorem maxExtremalRatio_eq_muUltra_of_minpoly_deg_one_proved (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K) {α : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) = Polynomial.X - Polynomial.C α)
    (a b : Matrix.GeneralLinearGroup (Fin n) K) :
    maxExtremalRatio h a b = muUltra h := by
  rw [maxExtremalRatio_eq_of_minpoly_deg_one hn h hm a b,
    muUltra_eq_of_minpoly_deg_one_proved hn h hm]

end DegreeOne

section QuadLowerBound

variable {n : ℕ} {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- **Degree-2 pointwise lower bound.** From `h + p • h⁻¹ = s • 1` and the ultrametric inequality,
`‖s‖ / max 1 ‖p‖ ≤ maxExtremalRatio h a b` for every `a, b ∈ GL_n(K)`. -/
lemma norm_div_max_one_norm_le_maxExtremalRatio_of_minpoly_quad (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K) {s p : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) =
      Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p)
    (a b : Matrix.GeneralLinearGroup (Fin n) K) :
    ‖s‖ / max 1 ‖p‖ ≤ maxExtremalRatio h a b := by
  have hid := add_smul_inv_eq_of_minpoly_quad hm
  have hmul : s • ((a * b : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      ((a * h * b : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) +
      p • ((a * h⁻¹ * b : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    have h1 := congrArg (fun X ↦ (a : Matrix (Fin n) (Fin n) K) * X *
      (b : Matrix (Fin n) (Fin n) K)) hid
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Units.val_mul] at h1 ⊢
    exact h1.symm
  have hnorm : ‖s‖ * maxNorm ((a * b : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) ≤
      max 1 ‖p‖ * max
        (maxNorm ((a * h * b : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K))
        (maxNorm ((a * h⁻¹ * b : Matrix.GeneralLinearGroup (Fin n) K) :
          Matrix (Fin n) (Fin n) K)) := by
    calc ‖s‖ * maxNorm ((a * b : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)
        = maxNorm (s • ((a * b : Matrix.GeneralLinearGroup (Fin n) K) :
            Matrix (Fin n) (Fin n) K)) := (maxNorm_smul s _).symm
      _ ≤ max (maxNorm ((a * h * b : Matrix.GeneralLinearGroup (Fin n) K) :
            Matrix (Fin n) (Fin n) K))
            (maxNorm (p • ((a * h⁻¹ * b : Matrix.GeneralLinearGroup (Fin n) K) :
              Matrix (Fin n) (Fin n) K))) := by
          rw [hmul]
          exact maxNorm_add_le _ _
      _ = max (maxNorm ((a * h * b : Matrix.GeneralLinearGroup (Fin n) K) :
            Matrix (Fin n) (Fin n) K))
            (‖p‖ * maxNorm ((a * h⁻¹ * b : Matrix.GeneralLinearGroup (Fin n) K) :
              Matrix (Fin n) (Fin n) K)) := by
          rw [maxNorm_smul]
      _ ≤ max (max 1 ‖p‖ * maxNorm ((a * h * b : Matrix.GeneralLinearGroup (Fin n) K) :
            Matrix (Fin n) (Fin n) K))
            (max 1 ‖p‖ * maxNorm ((a * h⁻¹ * b : Matrix.GeneralLinearGroup (Fin n) K) :
              Matrix (Fin n) (Fin n) K)) := by
          refine max_le_max ?_ ?_
          · calc maxNorm ((a * h * b : Matrix.GeneralLinearGroup (Fin n) K) :
                  Matrix (Fin n) (Fin n) K)
                = 1 * maxNorm _ := (one_mul _).symm
              _ ≤ max 1 ‖p‖ * maxNorm _ :=
                  mul_le_mul_of_nonneg_right (le_max_left 1 ‖p‖) (maxNorm_nonneg _)
          · exact mul_le_mul_of_nonneg_right (le_max_right 1 ‖p‖) (maxNorm_nonneg _)
      _ = max 1 ‖p‖ * max
            (maxNorm ((a * h * b : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K))
            (maxNorm ((a * h⁻¹ * b : Matrix.GeneralLinearGroup (Fin n) K) :
              Matrix (Fin n) (Fin n) K)) := by
          rw [mul_max_of_nonneg _ _ (le_trans zero_le_one (le_max_left 1 ‖p‖))]
  have hden1 : 0 < max (1 : ℝ) ‖p‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖p‖)
  have hden2 : 0 < maxNorm ((a * b : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) := maxNorm_gl_pos hn (a * b)
  unfold maxExtremalRatio
  rw [div_le_div_iff₀ hden1 hden2]
  linarith

/-- **Degree-2 lower bound on `μ_∞(h)`.** -/
lemma norm_div_max_one_norm_le_muUltra_of_minpoly_quad (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) K) {s p : K}
    (hm : minpoly K (h : Matrix (Fin n) (Fin n) K) =
      Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p) :
    ‖s‖ / max 1 ‖p‖ ≤ muUltra h :=
  le_muUltra fun a b ↦ norm_div_max_one_norm_le_maxExtremalRatio_of_minpoly_quad hn h hm a b

/-- In a nontrivially normed field, there exists an element `π` with `0 < ‖π‖ < 1`. -/
lemma exists_norm_lt_one_pos (K : Type*) [NontriviallyNormedField K] :
    ∃ π : K, 0 < ‖π‖ ∧ ‖π‖ < 1 := by
  obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
  refine ⟨x⁻¹, ?_, ?_⟩
  · rw [norm_inv]
    exact inv_pos.mpr (zero_lt_one.trans hx)
  · rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hx

/-- In a nontrivially normed field, there exist elements of arbitrarily large norm. -/
lemma exists_large_norm (K : Type*) [NontriviallyNormedField K] (C : ℝ) :
    ∃ M : K, M ≠ 0 ∧ C ≤ ‖M‖ := by
  obtain ⟨M, hM⟩ := NormedField.exists_lt_norm K (max C 0)
  have hMpos : 0 < ‖M‖ := lt_of_le_of_lt (le_max_right C 0) hM
  exact ⟨M, norm_pos_iff.mp hMpos, (le_max_left C 0).trans hM.le⟩

/-- In a nontrivially normed field, there exist nonzero elements of arbitrarily small norm. -/
lemma exists_small_norm (K : Type*) [NontriviallyNormedField K] {ε : ℝ} (hε : 0 < ε) :
    ∃ c : K, c ≠ 0 ∧ ‖c‖ ≤ ε := by
  obtain ⟨M, hM0, hM⟩ := exists_large_norm K ε⁻¹
  refine ⟨M⁻¹, inv_ne_zero hM0, ?_⟩
  rw [norm_inv]
  exact (inv_le_comm₀ (norm_pos_iff.mpr hM0) hε).mpr hM

end QuadLowerBound

end PadicMu
end
