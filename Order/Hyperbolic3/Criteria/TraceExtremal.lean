module

public import Order.Hyperbolic3.Criteria.Statement
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod

/-!
# Complex-Trace Extremal Principle and Ultrametric Diffuseness Criterion

This module proves the complex-trace extremal principle for subgroups of `SL₂(ℂ)` via the
Frobenius parallelogram identity, its sharpness equivalence with hyperbolic complex length, and the
non-Archimedean ultrametric companion over an arbitrary ultrametric normed field.
-/

@[expose] public section

namespace HyperbolicUP.Proof

open Finset Matrix

section ComplexTrace

/-- Squared Frobenius norm of a `2 × 2` complex matrix. -/
noncomputable def frobSq (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ‖M i j‖ ^ 2

private lemma complex_parallelogram (z w : ℂ) :
    ‖z + w‖ ^ 2 + ‖z - w‖ ^ 2 = 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

private lemma frobSq_parallelogram (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    frobSq (X + Y) + frobSq (X - Y) = 2 * frobSq X + 2 * frobSq Y := by
  simp only [frobSq, Matrix.add_apply, Matrix.sub_apply, Fin.sum_univ_two]
  linarith [complex_parallelogram (X 0 0) (Y 0 0), complex_parallelogram (X 0 1) (Y 0 1),
    complex_parallelogram (X 1 0) (Y 1 0), complex_parallelogram (X 1 1) (Y 1 1)]

private lemma frobSq_smul (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    frobSq (c • M) = ‖c‖ ^ 2 * frobSq M := by
  simp only [frobSq, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Fin.sum_univ_two]
  ring

private lemma frobSq_pos_of_ne_zero {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M ≠ 0) :
    0 < frobSq M := by
  have hex : ∃ i j : Fin 2, M i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hM (Matrix.ext fun i j ↦ h i j)
  obtain ⟨i, j, hij⟩ := hex
  have hpos : 0 < ‖M i j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hij)
  have hle : ‖M i j‖ ^ 2 ≤ frobSq M := by
    simp only [frobSq, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      nlinarith [sq_nonneg ‖M 0 0‖, sq_nonneg ‖M 0 1‖, sq_nonneg ‖M 1 0‖, sq_nonneg ‖M 1 1‖]
  exact lt_of_lt_of_le hpos hle

private lemma sl2C_coe_ne_zero (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (M : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
  intro h
  have hdet := M.2
  rw [h, Matrix.det_zero] at hdet
  exact zero_ne_one hdet

private lemma sl2C_add_inv (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) + ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  rw [Matrix.add_apply, Matrix.SpecialLinearGroup.coe_inv]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two, add_comm]

private lemma sl2C_trace_lt_two_of_parallelogram
    {g : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    {M X Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : 0 < frobSq M)
    (hsum : X + Y = Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) • M)
    (hne : X ≠ Y)
    (hX : frobSq X ≤ frobSq M)
    (hY : frobSq Y ≤ frobSq M) :
    ‖Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)‖ < 2 := by
  have hpar := frobSq_parallelogram X Y
  rw [hsum, frobSq_smul] at hpar
  have hdiff : 0 < frobSq (X - Y) := frobSq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hsq : ‖Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)‖ ^ 2 * frobSq M < 4 * frobSq M := by
    linarith
  have hsq' : ‖Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)‖ ^ 2 < 2 ^ 2 := by
    nlinarith
  nlinarith [norm_nonneg (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ))]

/-- **Complex-Trace Extremal Principle for ravels in `SL₂(ℂ)`.** -/
theorem sl2C_ravel_trace_lt_two
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hno2 : ∀ g : Γ, g ^ 2 = 1 → g = 1)
    {A : Finset Γ} (hA : Collision.IsRavel A) :
    ∃ g : Γ, g ≠ 1 ∧
      ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ)‖ < 2 := by
  let f : Γ → ℝ := fun a ↦
    frobSq ((a : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
  obtain ⟨a₀, ha₀, hmax⟩ := exists_max_image A f hA.1
  obtain ⟨g, hg, hga, hgia⟩ := hA.2 a₀ ha₀
  refine ⟨g, hg, ?_⟩
  have hne : (g * a₀ : Γ) ≠ (g⁻¹ * a₀ : Γ) := by
    intro heq
    have hg2 : g ^ 2 = 1 := by
      have h1 : g = g⁻¹ := mul_right_cancel heq
      calc g ^ 2 = g * g := sq g
        _ = g * g⁻¹ := congrArg (g * ·) h1
        _ = 1 := mul_inv_cancel g
    exact hg (hno2 g hg2)
  have hneM : (((g * a₀ : Γ) : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ≠
      (((g⁻¹ * a₀ : Γ) : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro h
    exact hne (Subtype.ext (Subtype.ext h))
  have hsum :
      (((g * a₀ : Γ) : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) +
      (((g⁻¹ * a₀ : Γ) : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) •
        ((a₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Matrix.SpecialLinearGroup.coe_mul, ← add_mul,
      sl2C_add_inv, Matrix.smul_mul, Matrix.one_mul]
  exact sl2C_trace_lt_two_of_parallelogram
    (frobSq_pos_of_ne_zero (sl2C_coe_ne_zero a₀.1)) hsum hneM (hmax _ hga) (hmax _ hgia)

/-- **Complex-Trace Extremal Principle for `UniqueProds` in `SL₂(ℂ)`.** -/
theorem sl2C_not_uniqueProds_trace_lt_two
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hno2 : ∀ g : Γ, g ^ 2 = 1 → g = 1)
    (hnu : ¬ UniqueProds Γ) :
    ∃ g : Γ, g ≠ 1 ∧
      ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ)‖ < 2 := by
  classical
  have hfail : ∃ A B : Finset Γ, A.Nonempty ∧ B.Nonempty ∧
      ∀ a ∈ A, ∀ b ∈ B, ¬ UniqueMul A B a b := by
    by_contra hall
    push Not at hall
    exact hnu ⟨fun {A B} hA hB ↦ hall A B hA hB⟩
  obtain ⟨A, B, hAne, hBne, hfail⟩ := hfail
  let f : Γ × Γ → ℝ := fun p ↦
    frobSq (((p.1 * p.2 : Γ) : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
  obtain ⟨⟨a₀, b₀⟩, hp₀, hmax⟩ := exists_max_image (A ×ˢ B) f (hAne.product hBne)
  obtain ⟨ha₀, hb₀⟩ := mem_product.mp hp₀
  have hnotu := hfail a₀ ha₀ b₀ hb₀
  simp only [UniqueMul, not_forall, not_and] at hnotu
  obtain ⟨a₁, b₁, ha₁, hb₁, hprod, hne_pair⟩ := hnotu
  have ha_ne : a₁ ≠ a₀ := by
    intro h
    subst h
    exact hne_pair rfl (mul_left_cancel hprod)
  let g : Γ := a₀⁻¹ * a₁
  have hg : g ≠ 1 := by
    intro h
    exact ha_ne (inv_mul_eq_one.mp h).symm
  have hginv : g⁻¹ = b₁ * b₀⁻¹ := by
    have h1 : g = b₀ * b₁⁻¹ := by
      dsimp [g]
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hprod, mul_inv_cancel_right]
    rw [h1, _root_.mul_inv_rev, inv_inv]
  have h1_eq : a₁ * b₀ = a₀ * g * b₀ := by simp [g]
  have h2_eq : a₀ * b₁ = a₀ * g⁻¹ * b₀ := by simp [hginv, mul_assoc]
  have hne : (a₁ * b₀ : Γ) ≠ (a₀ * b₁ : Γ) := by
    intro heq
    rw [h1_eq, h2_eq] at heq
    have hg_eq : g = g⁻¹ := mul_left_cancel (mul_right_cancel heq)
    have hg2 : g ^ 2 = 1 := by
      calc g ^ 2 = g * g := sq g
        _ = g * g⁻¹ := congrArg (g * ·) hg_eq
        _ = 1 := mul_inv_cancel g
    exact hg (hno2 g hg2)
  have hneM : (((a₁ * b₀ : Γ) : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ≠
      (((a₀ * b₁ : Γ) : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro h
    exact hne (Subtype.ext (Subtype.ext h))
  have hsum :
      (((a₁ * b₀ : Γ) : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) +
      (((a₀ * b₁ : Γ) : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) •
        (((a₀ * b₀ : Γ) : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [h1_eq, h2_eq]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Matrix.SpecialLinearGroup.coe_mul,
      ← add_mul, ← mul_add, sl2C_add_inv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  refine ⟨g, hg, sl2C_trace_lt_two_of_parallelogram
    (frobSq_pos_of_ne_zero (sl2C_coe_ne_zero (a₀ * b₀).1)) hsum hneM ?_ ?_⟩
  · exact hmax (a₁, b₀) (mem_product.mpr ⟨ha₁, hb₀⟩)
  · exact hmax (a₀, b₁) (mem_product.mpr ⟨ha₀, hb₁⟩)

/-- **Sharp Complex-Trace Diffuseness Theorem for `SL₂(ℂ)`.** -/
theorem sl2C_diffuse_of_trace_ge_two
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hno2 : ∀ g : Γ, g ^ 2 = 1 → g = 1)
    (htr : ∀ g : Γ, g ≠ 1 →
      2 ≤ ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)‖) :
    Collision.Diffuse Γ := by
  rw [Collision.diffuse_iff_forall_not_isRavel]
  intro A hA
  obtain ⟨g, hg, hlt⟩ := sl2C_ravel_trace_lt_two Γ hno2 hA
  exact not_lt_of_ge (htr g hg) hlt

/-- **Sharp Complex-Trace Unique-Product Corollary for `SL₂(ℂ)`.** -/
theorem sl2C_uniqueProds_of_trace_ge_two
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hno2 : ∀ g : Γ, g ^ 2 = 1 → g = 1)
    (htr : ∀ g : Γ, g ≠ 1 →
      2 ≤ ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)‖) :
    UniqueProds Γ := by
  have : Collision.Diffuse Γ := sl2C_diffuse_of_trace_ge_two Γ hno2 htr
  infer_instance

/-- **Equivalence with hyperbolic complex length.** -/
theorem sl2C_trace_ge_two_iff_complexLength (ℓ θ : ℝ) :
    2 ≤ ‖2 * Complex.cosh (((ℓ : ℂ) + (θ : ℂ) * Complex.I) / 2)‖ ↔
      2 - Real.cos θ ≤ Real.cosh ℓ := by
  have hnorm_sq :
      ‖2 * Complex.cosh (((ℓ : ℂ) + (θ : ℂ) * Complex.I) / 2)‖ ^ 2 =
        2 * Real.cosh ℓ + 2 * Real.cos θ := by
    have hsplit : ((ℓ : ℂ) + (θ : ℂ) * Complex.I) / 2 =
        ((ℓ / 2 : ℝ) : ℂ) + ((θ / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hsplit, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat]
    have hcosh : Real.cosh ℓ = Real.cosh (ℓ / 2) ^ 2 + Real.sinh (ℓ / 2) ^ 2 := by
      have h1 := Real.cosh_two_mul (ℓ / 2)
      have h2 := Real.cosh_sq_sub_sinh_sq (ℓ / 2)
      rw [show 2 * (ℓ / 2) = ℓ by ring] at h1
      linarith
    have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (θ / 2)
      have h2 := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h1
      linarith
    have h1 := Real.cosh_sq_sub_sinh_sq (ℓ / 2)
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [hcosh, hcos]
    nlinarith [sq_nonneg (Real.cosh (ℓ / 2)), sq_nonneg (Real.sinh (ℓ / 2)),
      sq_nonneg (Real.cos (θ / 2)), sq_nonneg (Real.sin (θ / 2))]
  constructor
  · intro h
    have h4 : (4 : ℝ) ≤ ‖2 * Complex.cosh (((ℓ : ℂ) + (θ : ℂ) * Complex.I) / 2)‖ ^ 2 := by
      nlinarith
    linarith
  · intro h
    have h4 : (2 : ℝ) ^ 2 ≤ ‖2 * Complex.cosh (((ℓ : ℂ) + (θ : ℂ) * Complex.I) / 2)‖ ^ 2 := by
      linarith
    nlinarith [norm_nonneg (2 * Complex.cosh (((ℓ : ℂ) + (θ : ℂ) * Complex.I) / 2))]

end ComplexTrace

section Ultrametric

/-- Entrywise maximum norm of a `2 × 2` matrix over a normed field. -/
noncomputable def maxNorm {K : Type*} [NormedField K] (M : Matrix (Fin 2) (Fin 2) K) : ℝ :=
  max (max ‖M 0 0‖ ‖M 0 1‖) (max ‖M 1 0‖ ‖M 1 1‖)

private lemma maxNorm_smul {K : Type*} [NormedField K] (c : K) (M : Matrix (Fin 2) (Fin 2) K) :
    maxNorm (c • M) = ‖c‖ * maxNorm M := by
  simp only [maxNorm, Matrix.smul_apply, smul_eq_mul, norm_mul,
    mul_max_of_nonneg _ _ (norm_nonneg c)]

private lemma ultra_norm_add_le {K : Type*} [NormedField K] [IsUltrametricDist K] (x y : K) :
    ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  have h := IsUltrametricDist.dist_triangle_max x 0 (-y)
  simpa [dist_eq_norm, sub_neg_eq_add] using h

private lemma maxNorm_add_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    (X Y : Matrix (Fin 2) (Fin 2) K) :
    maxNorm (X + Y) ≤ max (maxNorm X) (maxNorm Y) := by
  simp only [maxNorm, Matrix.add_apply]
  have h00 := ultra_norm_add_le (X 0 0) (Y 0 0)
  have h01 := ultra_norm_add_le (X 0 1) (Y 0 1)
  have h10 := ultra_norm_add_le (X 1 0) (Y 1 0)
  have h11 := ultra_norm_add_le (X 1 1) (Y 1 1)
  exact max_le (max_le (le_trans h00 (max_le_max (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_left _ _) (le_max_left _ _))))
    (le_trans h01 (max_le_max (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) (le_max_left _ _)))))
    (max_le (le_trans h10 (max_le_max (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_left _ _) (le_max_right _ _))))
    (le_trans h11 (max_le_max (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _)))))

private lemma maxNorm_pos_of_sl2 {K : Type*} [NormedField K]
    (M : Matrix.SpecialLinearGroup (Fin 2) K) :
    0 < maxNorm (M : Matrix (Fin 2) (Fin 2) K) := by
  have hne : (M : Matrix (Fin 2) (Fin 2) K) ≠ 0 := by
    intro h
    have hdet := M.2
    rw [h, Matrix.det_zero] at hdet
    exact zero_ne_one hdet
  have hex : ∃ i j : Fin 2, (M : Matrix (Fin 2) (Fin 2) K) i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Matrix.ext fun i j ↦ h i j)
  obtain ⟨i, j, hij⟩ := hex
  have hpos : 0 < ‖(M : Matrix (Fin 2) (Fin 2) K) i j‖ := norm_pos_iff.mpr hij
  fin_cases i <;> fin_cases j <;> simp only [maxNorm]
  · exact lt_of_lt_of_le hpos (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact lt_of_lt_of_le hpos (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact lt_of_lt_of_le hpos (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact lt_of_lt_of_le hpos (le_trans (le_max_right _ _) (le_max_right _ _))

private lemma sl2_add_inv {K : Type*} [CommRing K]
    (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    (g : Matrix (Fin 2) (Fin 2) K) + ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K) =
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) K) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  ext i j
  rw [Matrix.add_apply, Matrix.SpecialLinearGroup.coe_inv]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two, add_comm]

/-- **Ultrametric Trace Diffuseness Theorem.** -/
theorem sl2_ultrametric_diffuse {K : Type*} [NormedField K] [IsUltrametricDist K]
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K))
    (htr : ∀ g : Γ, g ≠ 1 →
      1 < ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)‖) :
    Collision.Diffuse Γ := by
  refine ⟨fun {A} hA ↦ ?_⟩
  let f : Γ → ℝ := fun a ↦
    maxNorm ((a : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)
  obtain ⟨a₀, ha₀, hmax⟩ := exists_max_image A f hA
  refine ⟨a₀, Collision.isExtremal_iff.mpr ⟨ha₀, fun g h₁ h₂ ↦ ?_⟩⟩
  by_contra hg
  have hsum :
      (((g * a₀ : Γ) : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) +
      (((g⁻¹ * a₀ : Γ) : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) •
        ((a₀ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Matrix.SpecialLinearGroup.coe_mul, ← add_mul,
      sl2_add_inv, Matrix.smul_mul, Matrix.one_mul]
  have hle :
      ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)‖ *
        f a₀ ≤ f a₀ := by
    calc ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)‖ *
            f a₀
        = maxNorm (Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) K) :
            Matrix (Fin 2) (Fin 2) K) •
            ((a₀ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) :=
          (maxNorm_smul _ _).symm
      _ = maxNorm ((((g * a₀ : Γ) : Matrix.SpecialLinearGroup (Fin 2) K) :
              Matrix (Fin 2) (Fin 2) K) +
            (((g⁻¹ * a₀ : Γ) : Matrix.SpecialLinearGroup (Fin 2) K) :
              Matrix (Fin 2) (Fin 2) K)) := by rw [hsum]
      _ ≤ max (f (g * a₀)) (f (g⁻¹ * a₀)) := maxNorm_add_le _ _
      _ ≤ f a₀ := max_le (hmax _ h₁) (hmax _ h₂)
  have hpos : 0 < f a₀ := maxNorm_pos_of_sl2 a₀.1
  have hlt : f a₀ <
      ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)‖ *
        f a₀ := by
    simpa [one_mul] using mul_lt_mul_of_pos_right (htr g hg) hpos
  exact not_lt_of_ge hle hlt

end Ultrametric

end HyperbolicUP.Proof
end
