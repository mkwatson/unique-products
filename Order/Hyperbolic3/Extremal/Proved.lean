/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Extremal.Statement
public import Order.Hyperbolic3.Extremal.Basic
public import Order.Hyperbolic3.Extremal.Dichotomy
public import Order.Hyperbolic3.Extremal.Real
public import Order.Hyperbolic3.Extremal.Collision
public import Order.Hyperbolic3.Extremal.SL2
public import Order.Hyperbolic3.Extremal.Bowditch

/-!
# Minimal-polynomial dichotomy for universal Frobenius extremal ratios

Re-exports all 22 headline theorems in `namespace MuPoly.Proved` on the definitions of
`Order.Hyperbolic3.Extremal.Statement` and `Collision`.
-/

@[expose] public section

namespace MuPoly.Proved

open Matrix

/-! ### Section 1: Minimal-polynomial dichotomy over `ℂ` and `ℝ` -/

/-- **Degree-1 (scalar) case over `ℂ`.** If `minpoly ℂ h = X - C α`, then
`μ_F(h) = max ‖α‖ ‖α‖⁻¹`. -/
theorem muF_eq_of_minpoly_deg_one {n : ℕ} (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) ℂ) {α : ℂ}
    (hm : minpoly ℂ (h : Matrix (Fin n) (Fin n) ℂ) = Polynomial.X - Polynomial.C α) :
    muF h = max ‖α‖ ‖α‖⁻¹ :=
  MuPoly.muF_eq_of_minpoly_deg_one_proved hn h hm

/-- For a scalar matrix (`minpoly ℂ h = X - C α`), every pair `(a, b) ∈ GL_n(ℂ) × GL_n(ℂ)` attains
the infimum `μ_F(h)`. -/
theorem frobExtremalRatio_eq_muF_of_minpoly_deg_one {n : ℕ} (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) ℂ) {α : ℂ}
    (hm : minpoly ℂ (h : Matrix (Fin n) (Fin n) ℂ) = Polynomial.X - Polynomial.C α)
    (a b : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    frobExtremalRatio h a b = muF h :=
  MuPoly.frobExtremalRatio_eq_muF_of_minpoly_deg_one_proved hn h hm a b

/-- **Degree-2 case over `ℂ`.** If `minpoly ℂ h = (X - C α) * (X - C β)`, then
`μ_F(h) = ‖α + β‖ / (1 + ‖α * β‖)`. -/
theorem muF_eq_of_minpoly_deg_two {n : ℕ} (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) ℂ) {α β : ℂ}
    (hm : minpoly ℂ (h : Matrix (Fin n) (Fin n) ℂ) =
      (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β)) :
    muF h = ‖α + β‖ / (1 + ‖α * β‖) :=
  MuPoly.muF_eq_of_minpoly_deg_two_proved hn h hm

/-- **Degree-`≥ 3` vanishing over `ℂ`.** If `3 ≤ (minpoly ℂ h).natDegree`, then `μ_F(h) = 0`. -/
theorem muF_eq_zero_of_three_le_natDegree_minpoly {n : ℕ} (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hm : 3 ≤ (minpoly ℂ (h : Matrix (Fin n) (Fin n) ℂ)).natDegree) :
    muF h = 0 :=
  MuPoly.muF_eq_zero_of_three_le_natDegree_minpoly_proved hn h hm

/-- **Strict non-attainment for non-scalar matrices.** Whenever `2 ≤ (minpoly ℂ h).natDegree`, the
infimum `μ_F(h)` is strictly smaller than `frobExtremalRatio h a b` for every
`a, b ∈ GL_n(ℂ)`. -/
theorem muF_lt_frobExtremalRatio {n : ℕ} (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hm : 2 ≤ (minpoly ℂ (h : Matrix (Fin n) (Fin n) ℂ)).natDegree)
    (a b : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    muF h < frobExtremalRatio h a b :=
  MuPoly.muF_lt_frobExtremalRatio_proved hn h hm a b

/-- **Invariance between `GL_n(ℝ)` and `GL_n(ℂ)`.** For every real invertible matrix `h ∈ GL_n(ℝ)`,
its universal Frobenius extremal ratio over `GL_n(ℝ)` equals that of its image in `GL_n(ℂ)`. -/
theorem muF_real_eq_complex {n : ℕ} (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    muF h = muF (toComplexGL h) :=
  MuPoly.muF_real_eq_complex_proved hn h

/-- **Degree-2 case over `ℝ` (including irreducible real quadratics).** If
`minpoly ℝ h = X² - C s * X + C p`, then `μ_F(h) = |s| / (1 + |p|)`. -/
theorem muF_real_eq_of_minpoly_deg_two {n : ℕ} (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) ℝ) {s p : ℝ}
    (hm : minpoly ℝ (h : Matrix (Fin n) (Fin n) ℝ) =
      Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p) :
    muF h = |s| / (1 + |p|) :=
  MuPoly.muF_real_eq_of_minpoly_deg_two_proved hn h hm

/-- **Degree-`≥ 3` vanishing over `ℝ`.** If `3 ≤ (minpoly ℝ h).natDegree`, then `μ_F(h) = 0`. -/
theorem muF_real_eq_zero_of_three_le_natDegree_minpoly {n : ℕ} (hn : 1 ≤ n)
    (h : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (hm : 3 ≤ (minpoly ℝ (h : Matrix (Fin n) (Fin n) ℝ)).natDegree) :
    muF h = 0 :=
  MuPoly.muF_real_eq_zero_of_three_le_natDegree_minpoly_proved hn h hm

/-! ### Section 2: Collision steps, 2-Jordan exclusion, and diffuseness in `Collision` -/

/-- **Collision-step bound at shifted Frobenius maximizers.** -/
theorem collision_step_muF_lt_one {n : ℕ} (hn : 1 ≤ n)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (u v : Matrix.GeneralLinearGroup (Fin n) ℂ)
    {A B : Finset Γ} {a₀ b₀ a₁ b₁ : Γ}
    (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ B)
    (hmax : ∀ a ∈ A, ∀ b ∈ B,
      frobNorm ((u * (a * b : Γ).1 * v : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) ≤
      frobNorm ((u * (a₀ * b₀ : Γ).1 * v : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ))
    (hcoll : a₁ * b₁ = a₀ * b₀)
    (hdeg : 2 ≤ (minpoly ℂ (((a₀⁻¹ * a₁ : Γ) : Matrix.GeneralLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ)).natDegree) :
    muF ((a₀⁻¹ * a₁ : Γ) : Matrix.GeneralLinearGroup (Fin n) ℂ) < 1 :=
  MuPoly.collision_step_muF_lt_one_proved hn Γ u v ha₀ hb₀ ha₁ hb₁ hmax hcoll hdeg

/-- **Exclusion of `2`-Jordan unipotents as collision steps at Frobenius maximizers.** -/
theorem not_twoJordan_collision_step {n : ℕ} (hn : 1 ≤ n)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (u v : Matrix.GeneralLinearGroup (Fin n) ℂ)
    {A B : Finset Γ} {a₀ b₀ a₁ b₁ : Γ}
    (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ B)
    (hmax : ∀ a ∈ A, ∀ b ∈ B,
      frobNorm ((u * (a * b : Γ).1 * v : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) ≤
      frobNorm ((u * (a₀ * b₀ : Γ).1 * v : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ))
    (hcoll : a₁ * b₁ = a₀ * b₀) :
    minpoly ℂ (((a₀⁻¹ * a₁ : Γ) : Matrix.GeneralLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) ≠ (Polynomial.X - 1) ^ 2 :=
  MuPoly.not_twoJordan_collision_step_proved hn Γ u v ha₀ hb₀ ha₁ hb₁ hmax hcoll

/-- **Midpoint-step bound at shifted Frobenius maximizers of finite sets (and ravels).** -/
theorem ravel_midpoint_muF_lt_one {n : ℕ} (hn : 1 ≤ n)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (u v : Matrix.GeneralLinearGroup (Fin n) ℂ)
    {A : Finset Γ} {a₀ g : Γ}
    (hmax : ∀ a ∈ A,
      frobNorm ((u * a.1 * v : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) ≤
      frobNorm ((u * a₀.1 * v : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ))
    (h₁ : g * a₀ ∈ A) (h₂ : g⁻¹ * a₀ ∈ A)
    (hdeg : 2 ≤ (minpoly ℂ ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ)).natDegree) :
    muF (g : Matrix.GeneralLinearGroup (Fin n) ℂ) < 1 :=
  MuPoly.ravel_midpoint_muF_lt_one_proved hn Γ u v hmax h₁ h₂ hdeg

/-- **Exclusion of `2`-Jordan unipotents as midpoint steps at Frobenius maximizers.** -/
theorem not_twoJordan_ravel_midpoint {n : ℕ} (hn : 1 ≤ n)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (u v : Matrix.GeneralLinearGroup (Fin n) ℂ)
    {A : Finset Γ} {a₀ g : Γ}
    (hmax : ∀ a ∈ A,
      frobNorm ((u * a.1 * v : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) ≤
      frobNorm ((u * a₀.1 * v : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ))
    (h₁ : g * a₀ ∈ A) (h₂ : g⁻¹ * a₀ ∈ A) :
    minpoly ℂ ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) ≠ (Polynomial.X - 1) ^ 2 :=
  MuPoly.not_twoJordan_ravel_midpoint_proved hn Γ u v hmax h₁ h₂

/-- **General `GL_n(ℂ)` Frobenius Diffuseness Criterion.** -/
theorem diffuse_of_muF_ge_one {n : ℕ} (hn : 1 ≤ n)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (hns : ∀ g : Γ, g ≠ 1 → ∀ α : ℂ, ‖α‖ = 1 →
      ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ≠ α • 1)
    (hmu : ∀ g : Γ, g ≠ 1 → 1 ≤ muF (g : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
    Collision.Diffuse Γ :=
  MuPoly.diffuse_of_muF_ge_one_proved hn Γ hns hmu

/-- **General `GL_n(ℂ)` Frobenius Unique-Product Corollary.** -/
theorem uniqueProds_of_muF_ge_one {n : ℕ} (hn : 1 ≤ n)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (hns : ∀ g : Γ, g ≠ 1 → ∀ α : ℂ, ‖α‖ = 1 →
      ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ≠ α • 1)
    (hmu : ∀ g : Γ, g ≠ 1 → 1 ≤ muF (g : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
    UniqueProds Γ :=
  MuPoly.uniqueProds_of_muF_ge_one_proved hn Γ hns hmu

/-! ### Section 3: Specialization at `n = 2` (matching `Order/Hyperbolic3/Criteria`) -/

/-- **Exact `SL₂(ℂ)` formula.** For every `h ∈ SL₂(ℂ)` (including `±I`),
`μ_F(h) = ‖tr h‖ / 2`. -/
theorem muF_sl2C (h : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    muF h.toGL = ‖Matrix.trace (h : Matrix (Fin 2) (Fin 2) ℂ)‖ / 2 :=
  MuPoly.muF_sl2C_proved h

/-- **Complex-Trace Extremal Principle for ravels in `SL₂(ℂ)`.** -/
theorem sl2C_ravel_trace_lt_two
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hno2 : ∀ g : Γ, g ^ 2 = 1 → g = 1)
    {A : Finset Γ} (hA : Collision.IsRavel A) :
    ∃ g : Γ, g ≠ 1 ∧
      ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ)‖ < 2 :=
  MuPoly.sl2C_ravel_trace_lt_two_proved Γ hno2 hA

/-- **Complex-Trace Extremal Principle for `UniqueProds` in `SL₂(ℂ)`.** -/
theorem sl2C_not_uniqueProds_trace_lt_two
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hno2 : ∀ g : Γ, g ^ 2 = 1 → g = 1)
    (hnu : ¬ UniqueProds Γ) :
    ∃ g : Γ, g ≠ 1 ∧
      ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ)‖ < 2 :=
  MuPoly.sl2C_not_uniqueProds_trace_lt_two_proved Γ hno2 hnu

/-- **Sharp Complex-Trace Diffuseness Theorem for `SL₂(ℂ)`.** -/
theorem sl2C_diffuse_of_trace_ge_two
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hno2 : ∀ g : Γ, g ^ 2 = 1 → g = 1)
    (htr : ∀ g : Γ, g ≠ 1 →
      2 ≤ ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)‖) :
    Collision.Diffuse Γ :=
  MuPoly.sl2C_diffuse_of_trace_ge_two_proved Γ hno2 htr

/-- **Sharp Complex-Trace Unique-Product Corollary for `SL₂(ℂ)`.** -/
theorem sl2C_uniqueProds_of_trace_ge_two
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hno2 : ∀ g : Γ, g ^ 2 = 1 → g = 1)
    (htr : ∀ g : Γ, g ≠ 1 →
      2 ≤ ‖Matrix.trace ((g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)‖) :
    UniqueProds Γ :=
  MuPoly.sl2C_uniqueProds_of_trace_ge_two_proved Γ hno2 htr

/-! ### Section 4: Universal failure of Bowditch bisector separation on `SL_n(ℝ)/SO(n)` (`n ≥ 3`) -/

/-- The Riemannian distance `symSpaceRiemannianDist` is invariant under right multiplication by
`SO(n)` in both arguments. -/
theorem symSpaceRiemannianDist_right_orthogonal {n : ℕ}
    (p q k₁ k₂ : Matrix.SpecialLinearGroup (Fin n) ℝ)
    (hk₁ : (k₁ : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hk₂ : (k₂ : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    symSpaceRiemannianDist (p * k₁) (q * k₂) = symSpaceRiemannianDist p q :=
  MuPoly.symSpaceRiemannianDist_right_orthogonal_proved p q k₁ k₂ hk₁ hk₂

/-- **Universal failure of Bowditch bisector separation on `SL_n(ℝ)/SO(n)` (`n ≥ 3`) for
`S_n`-invariant Finsler metrics.** -/
theorem symSpaceFinsler_bowditch_failure {n : ℕ} (hn : 3 ≤ n)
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
      N (logSingularValues (p⁻¹ * (h⁻¹ * q))) ≤ N (logSingularValues (p⁻¹ * q)) - R :=
  MuPoly.symSpaceFinsler_bowditch_failure_proved hn N hpos_hom hperm hpos hdiff h hdeg R

/-- **Universal failure of Bowditch bisector separation on `SL_n(ℝ)/SO(n)` (`n ≥ 3`) for the
`CAT(0)` Riemannian metric.** -/
theorem symSpaceRiemannian_bowditch_failure {n : ℕ} (hn : 3 ≤ n)
    (h : Matrix.SpecialLinearGroup (Fin n) ℝ)
    (hdeg : 3 ≤ (minpoly ℝ (h : Matrix (Fin n) (Fin n) ℝ)).natDegree)
    (R : ℝ) :
    ∃ p q : Matrix.SpecialLinearGroup (Fin n) ℝ,
      symSpaceRiemannianDist p (h * q) ≤ symSpaceRiemannianDist p q - R ∧
      symSpaceRiemannianDist p (h⁻¹ * q) ≤ symSpaceRiemannianDist p q - R :=
  MuPoly.symSpaceRiemannian_bowditch_failure_proved hn h hdeg R

end MuPoly.Proved
end
