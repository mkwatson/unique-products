/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Extremal.Padic.Basic

/-!
# Collision steps, midpoint bounds, diffuseness, and unique products

This file proves the non-archimedean collision-step and midpoint bounds at shifted max-norm
maximizers, together with the resulting diffuseness (`Collision.Diffuse`) and unique-product
(`UniqueProds`) criteria for subgroups of `GL_n(K)`.
-/

@[expose] public section

namespace PadicMu

open Matrix

section CollisionAndDiffuseness

variable {n : ℕ} {K : Type*} [NormedField K]

/-- **Collision-step bound at shifted max-norm maximizers.** If `(a₀, b₀) ∈ A × B` maximizes
`‖u (a b) v‖_∞` on `A × B`, then every collision `a₁ * b₁ = a₀ * b₀` has collision step
`h = a₀⁻¹ * a₁` satisfying `μ_∞(h) ≤ 1`. -/
theorem collision_step_muUltra_le_one_proved (hn : 1 ≤ n)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (u v : Matrix.GeneralLinearGroup (Fin n) K)
    {A B : Finset Γ} {a₀ b₀ a₁ b₁ : Γ}
    (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ B)
    (hmax : ∀ a ∈ A, ∀ b ∈ B,
      maxNorm ((u * (a * b : Γ).1 * v : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) ≤
      maxNorm ((u * (a₀ * b₀ : Γ).1 * v : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K))
    (hcoll : a₁ * b₁ = a₀ * b₀) :
    muUltra ((a₀⁻¹ * a₁ : Γ) : Matrix.GeneralLinearGroup (Fin n) K) ≤ 1 := by
  let h : Matrix.GeneralLinearGroup (Fin n) K :=
    ((a₀⁻¹ * a₁ : Γ) : Matrix.GeneralLinearGroup (Fin n) K)
  let a' : Matrix.GeneralLinearGroup (Fin n) K := u * (a₀ : Matrix.GeneralLinearGroup (Fin n) K)
  let b' : Matrix.GeneralLinearGroup (Fin n) K := (b₀ : Matrix.GeneralLinearGroup (Fin n) K) * v
  have h1 : a' * h * b' = u * (a₁ * b₀ : Γ).1 * v := by
    simp only [a', b', h, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  have hinv_step : (a₀⁻¹ * a₁ : Γ)⁻¹ = b₁ * b₀⁻¹ := by
    have hstep : a₁⁻¹ * a₀ = b₁ * b₀⁻¹ := by
      calc a₁⁻¹ * a₀ = a₁⁻¹ * (a₀ * b₀) * b₀⁻¹ := by group
        _ = a₁⁻¹ * (a₁ * b₁) * b₀⁻¹ := by rw [← hcoll]
        _ = b₁ * b₀⁻¹ := by group
    simpa [_root_.mul_inv_rev] using hstep
  have h2 : a' * h⁻¹ * b' = u * (a₀ * b₁ : Γ).1 * v := by
    have hinv_coe : h⁻¹ = ((b₁ * b₀⁻¹ : Γ) : Matrix.GeneralLinearGroup (Fin n) K) := by
      dsimp only [h]
      rw [← Subgroup.coe_inv, hinv_step]
    rw [hinv_coe]
    simp only [a', b', Subgroup.coe_mul, Subgroup.coe_inv]
    group
  have h0 : a' * b' = u * (a₀ * b₀ : Γ).1 * v := by
    simp only [a', b', Subgroup.coe_mul]
    group
  have hle1 : maxNorm ((a' * h * b' : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) ≤
      maxNorm ((a' * b' : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    rw [h1, h0]
    exact hmax a₁ ha₁ b₀ hb₀
  have hle2 : maxNorm ((a' * h⁻¹ * b' : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) ≤
      maxNorm ((a' * b' : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    rw [h2, h0]
    exact hmax a₀ ha₀ b₁ hb₁
  have hpos : 0 < maxNorm ((a' * b' : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) := maxNorm_gl_pos hn (a' * b')
  have hratio : maxExtremalRatio h a' b' ≤ 1 := by
    unfold maxExtremalRatio
    rw [div_le_one hpos]
    exact max_le hle1 hle2
  exact (muUltra_le_maxExtremalRatio h a' b').trans hratio

/-- **Midpoint-step bound at shifted max-norm maximizers of finite sets.** -/
theorem ravel_midpoint_muUltra_le_one_proved (hn : 1 ≤ n)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (u v : Matrix.GeneralLinearGroup (Fin n) K)
    {A : Finset Γ} {a₀ g : Γ}
    (hmax : ∀ a ∈ A,
      maxNorm ((u * a.1 * v : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) ≤
      maxNorm ((u * a₀.1 * v : Matrix.GeneralLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K))
    (h₁ : g * a₀ ∈ A) (h₂ : g⁻¹ * a₀ ∈ A) :
    muUltra (g : Matrix.GeneralLinearGroup (Fin n) K) ≤ 1 := by
  let b' : Matrix.GeneralLinearGroup (Fin n) K := (a₀ : Matrix.GeneralLinearGroup (Fin n) K) * v
  have hb1 : u * (g : Matrix.GeneralLinearGroup (Fin n) K) * b' = u * (g * a₀ : Γ).1 * v := by
    simp only [b', Subgroup.coe_mul]
    group
  have hb2 : u * (g : Matrix.GeneralLinearGroup (Fin n) K)⁻¹ * b' =
      u * (g⁻¹ * a₀ : Γ).1 * v := by
    simp only [b', Subgroup.coe_mul, Subgroup.coe_inv]
    group
  have hb0 : u * b' = u * a₀.1 * v := by
    simp only [b']
    group
  have hle1 : maxNorm ((u * (g : Matrix.GeneralLinearGroup (Fin n) K) * b' :
        Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) ≤
      maxNorm ((u * b' : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    rw [hb1, hb0]
    exact hmax (g * a₀) h₁
  have hle2 : maxNorm ((u * (g : Matrix.GeneralLinearGroup (Fin n) K)⁻¹ * b' :
        Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) ≤
      maxNorm ((u * b' : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    rw [hb2, hb0]
    exact hmax (g⁻¹ * a₀) h₂
  have hpos : 0 < maxNorm ((u * b' : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) := maxNorm_gl_pos hn (u * b')
  have hratio : maxExtremalRatio (g : Matrix.GeneralLinearGroup (Fin n) K) u b' ≤ 1 := by
    unfold maxExtremalRatio
    rw [div_le_one hpos]
    exact max_le hle1 hle2
  exact (muUltra_le_maxExtremalRatio (g : Matrix.GeneralLinearGroup (Fin n) K) u b').trans hratio

/-- **Non-archimedean Diffuseness Criterion.** Any subgroup `Γ ≤ GL_n(K)` in which every
nontrivial element satisfies `1 < μ_∞(g)` is diffuse (`Collision.Diffuse Γ`). -/
theorem diffuse_of_one_lt_muUltra_proved (hn : 1 ≤ n)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hmu : ∀ g : Γ, g ≠ 1 → 1 < muUltra (g : Matrix.GeneralLinearGroup (Fin n) K)) :
    Collision.Diffuse Γ := by
  refine ⟨fun A hA ↦ ?_⟩
  obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image A
    (fun a : Γ ↦ maxNorm ((a.1 : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K)) hA
  refine ⟨a₀, Collision.isExtremal_iff.mpr ⟨ha₀, fun g h₁ h₂ ↦ ?_⟩⟩
  by_contra hg
  have hlt : 1 < muUltra (g : Matrix.GeneralLinearGroup (Fin n) K) := hmu g hg
  have hle : muUltra (g : Matrix.GeneralLinearGroup (Fin n) K) ≤ 1 := by
    refine ravel_midpoint_muUltra_le_one_proved hn Γ 1 1 ?_ h₁ h₂
    intro a ha
    simpa using hmax a ha
  linarith

/-- **Non-archimedean Unique-Product Corollary.** -/
theorem uniqueProds_of_one_lt_muUltra_proved (hn : 1 ≤ n)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hmu : ∀ g : Γ, g ≠ 1 → 1 < muUltra (g : Matrix.GeneralLinearGroup (Fin n) K)) :
    UniqueProds Γ := by
  have : Collision.Diffuse Γ := diffuse_of_one_lt_muUltra_proved hn Γ hmu
  exact Collision.Diffuse.toUniqueProds (G := Γ)

end CollisionAndDiffuseness

end PadicMu
end
