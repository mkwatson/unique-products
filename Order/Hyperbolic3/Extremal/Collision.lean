/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Extremal.Dichotomy

/-!
# Collision steps, 2-Jordan exclusion, and diffuseness in `Collision`

This file derives the six collision-theory and diffuseness theorems from the minimal-polynomial
dichotomy and strict non-attainment:
* `collision_step_muF_lt_one_proved`, `not_twoJordan_collision_step_proved`
* `ravel_midpoint_muF_lt_one_proved`, `not_twoJordan_ravel_midpoint_proved`
* `diffuse_of_muF_ge_one_proved`, `uniqueProds_of_muF_ge_one_proved`
-/

@[expose] public section

namespace MuPoly

open Matrix

section CollisionCorollaries

variable {n : ℕ}

/-- Proved version of `MuPoly.collision_step_muF_lt_one`. -/
theorem collision_step_muF_lt_one_proved (hn : 1 ≤ n)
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
    muF ((a₀⁻¹ * a₁ : Γ) : Matrix.GeneralLinearGroup (Fin n) ℂ) < 1 := by
  let h : Matrix.GeneralLinearGroup (Fin n) ℂ := (a₀⁻¹ * a₁ : Γ)
  let a : Matrix.GeneralLinearGroup (Fin n) ℂ := u * a₀.1
  let b : Matrix.GeneralLinearGroup (Fin n) ℂ := b₀.1 * v
  have hab : a * b = u * (a₀ * b₀ : Γ).1 * v := by
    simp [a, b, mul_assoc]
  have hahb : a * h * b = u * (a₁ * b₀ : Γ).1 * v := by
    simp [a, b, h, mul_assoc]
  have hinv_eq : (a₀⁻¹ * a₁ : Γ)⁻¹ * b₀ = b₁ := by
    have h1 : a₁⁻¹ * (a₁ * b₁) = a₁⁻¹ * (a₀ * b₀) := congrArg (a₁⁻¹ * ·) hcoll
    simpa [mul_assoc] using h1.symm
  have hahinvb : a * h⁻¹ * b = u * (a₀ * b₁ : Γ).1 * v := by
    have hsub : (a₀ * ((a₀⁻¹ * a₁)⁻¹ * b₀) : Γ).1 = (a₀ * b₁ : Γ).1 := by rw [hinv_eq]
    calc a * h⁻¹ * b = u * (a₀ * ((a₀⁻¹ * a₁)⁻¹ * b₀) : Γ).1 * v := by
          simp [a, b, h, mul_assoc]
      _ = u * (a₀ * b₁ : Γ).1 * v := by rw [hsub]
  have hratio : frobExtremalRatio h a b ≤ 1 := by
    unfold frobExtremalRatio
    have hden_pos : 0 < frobNorm ((a * b : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) := frobNorm_gl_pos hn (a * b)
    rw [div_le_one hden_pos, max_le_iff, hab, hahb, hahinvb]
    exact ⟨hmax a₁ ha₁ b₀ hb₀, hmax a₀ ha₀ b₁ hb₁⟩
  exact lt_of_lt_of_le (muF_lt_frobExtremalRatio_proved hn h hdeg a b) hratio

/-- Proved version of `MuPoly.not_twoJordan_collision_step`. -/
theorem not_twoJordan_collision_step_proved (hn : 1 ≤ n)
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
      Matrix (Fin n) (Fin n) ℂ) ≠ (Polynomial.X - 1) ^ 2 := by
  intro hm
  have hm' : minpoly ℂ (((a₀⁻¹ * a₁ : Γ) : Matrix.GeneralLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 1) := by
    rw [hm, sq, map_one]
  have hdeg : 2 ≤ (minpoly ℂ (((a₀⁻¹ * a₁ : Γ) : Matrix.GeneralLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ)).natDegree := by
    have hd : ((Polynomial.X - 1 : Polynomial ℂ) ^ 2).natDegree = 2 := by compute_degree!
    rw [hm, hd]
  have hlt := collision_step_muF_lt_one_proved hn Γ u v ha₀ hb₀ ha₁ hb₁ hmax hcoll hdeg
  have heq := muF_eq_of_minpoly_deg_two_proved hn _ hm'
  have hone : ‖(1 : ℂ) + 1‖ / (1 + ‖(1 : ℂ) * 1‖) = 1 := by
    norm_num [show (1 : ℂ) + 1 = (2 : ℂ) by norm_num]
  linarith

/-- Proved version of `MuPoly.ravel_midpoint_muF_lt_one`. -/
theorem ravel_midpoint_muF_lt_one_proved (hn : 1 ≤ n)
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
    muF (g : Matrix.GeneralLinearGroup (Fin n) ℂ) < 1 := by
  let b : Matrix.GeneralLinearGroup (Fin n) ℂ := a₀.1 * v
  have hratio : frobExtremalRatio (g : Matrix.GeneralLinearGroup (Fin n) ℂ) u b ≤ 1 := by
    unfold frobExtremalRatio
    have hden_pos : 0 < frobNorm ((u * b : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) := frobNorm_gl_pos hn (u * b)
    rw [div_le_one hden_pos, max_le_iff]
    constructor
    · simpa [b, mul_assoc] using hmax (g * a₀) h₁
    · simpa [b, mul_assoc] using hmax (g⁻¹ * a₀) h₂
  exact lt_of_lt_of_le (muF_lt_frobExtremalRatio_proved hn g.1 hdeg u b) hratio

/-- Proved version of `MuPoly.not_twoJordan_ravel_midpoint`. -/
theorem not_twoJordan_ravel_midpoint_proved (hn : 1 ≤ n)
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
      Matrix (Fin n) (Fin n) ℂ) ≠ (Polynomial.X - 1) ^ 2 := by
  intro hm
  have hm' : minpoly ℂ ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 1) := by
    rw [hm, sq, map_one]
  have hdeg : 2 ≤ (minpoly ℂ ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ)).natDegree := by
    have hd : ((Polynomial.X - 1 : Polynomial ℂ) ^ 2).natDegree = 2 := by compute_degree!
    rw [hm, hd]
  have hlt := ravel_midpoint_muF_lt_one_proved hn Γ u v hmax h₁ h₂ hdeg
  have heq := muF_eq_of_minpoly_deg_two_proved hn _ hm'
  have hone : ‖(1 : ℂ) + 1‖ / (1 + ‖(1 : ℂ) * 1‖) = 1 := by
    norm_num [show (1 : ℂ) + 1 = (2 : ℂ) by norm_num]
  linarith

/-- Proved version of `MuPoly.diffuse_of_muF_ge_one`. -/
theorem diffuse_of_muF_ge_one_proved (hn : 1 ≤ n)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (hns : ∀ g : Γ, g ≠ 1 → ∀ α : ℂ, ‖α‖ = 1 →
      ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ≠ α • 1)
    (hmu : ∀ g : Γ, g ≠ 1 → 1 ≤ muF (g : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
    Collision.Diffuse Γ := by
  refine ⟨fun A hA ↦ ?_⟩
  obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image A
    (fun a : Γ ↦
      frobNorm ((a : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) hA
  refine ⟨a₀, Collision.isExtremal_iff.mpr ⟨ha₀, fun g h₁ h₂ ↦ ?_⟩⟩
  by_contra hg
  have hmax1 : ∀ a ∈ A,
      frobNorm ((1 * a.1 * 1 : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) ≤
      frobNorm ((1 * a₀.1 * 1 : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) := by
    intro a ha
    simpa using hmax a ha
  by_cases hdeg2 : 2 ≤ (minpoly ℂ ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ)).natDegree
  · have hlt := ravel_midpoint_muF_lt_one_proved hn Γ 1 1 hmax1 h₁ h₂ hdeg2
    linarith [hmu g hg]
  · have hdeg_pos : 1 ≤ (minpoly ℂ ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ)).natDegree := natDegree_minpoly_pos hn _
    have hdeg1 : (minpoly ℂ ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ)).natDegree = 1 := by omega
    obtain ⟨α, hα⟩ := exists_minpoly_eq_X_sub_C_of_natDegree_eq_one hdeg1
    have hval : ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = α • 1 :=
      eq_smul_one_of_minpoly_deg_one hα
    have hα_ne : α ≠ 0 := scalar_ne_zero_of_gl hn g.1 hval
    have hnorm_ne1 : ‖α‖ ≠ 1 := fun h1 ↦ hns g hg α h1 hval
    have hnorm_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα_ne
    have hmax_gt1 : 1 < max ‖α‖ ‖α‖⁻¹ := by
      rcases lt_or_gt_of_ne hnorm_ne1 with hlt | hgt
      · exact lt_of_lt_of_le (one_lt_inv_iff₀.mpr ⟨hnorm_pos, hlt⟩) (le_max_right _ _)
      · exact lt_of_lt_of_le hgt (le_max_left _ _)
    have hratio_eq : frobExtremalRatio (g : Matrix.GeneralLinearGroup (Fin n) ℂ) 1 a₀.1 =
        max ‖α‖ ‖α‖⁻¹ := frobExtremalRatio_eq_of_minpoly_deg_one hn g.1 hα 1 a₀.1
    have hratio_le : frobExtremalRatio (g : Matrix.GeneralLinearGroup (Fin n) ℂ) 1 a₀.1 ≤ 1 := by
      unfold frobExtremalRatio
      have hden_pos : 0 < frobNorm ((1 * a₀.1 : Matrix.GeneralLinearGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) := frobNorm_gl_pos hn (1 * a₀.1)
      rw [div_le_one hden_pos, max_le_iff]
      exact ⟨by simpa using hmax (g * a₀) h₁, by simpa using hmax (g⁻¹ * a₀) h₂⟩
    linarith

/-- Proved version of `MuPoly.uniqueProds_of_muF_ge_one`. -/
theorem uniqueProds_of_muF_ge_one_proved (hn : 1 ≤ n)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (hns : ∀ g : Γ, g ≠ 1 → ∀ α : ℂ, ‖α‖ = 1 →
      ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ≠ α • 1)
    (hmu : ∀ g : Γ, g ≠ 1 → 1 ≤ muF (g : Matrix.GeneralLinearGroup (Fin n) ℂ)) :
    UniqueProds Γ := by
  have : Collision.Diffuse Γ := diffuse_of_muF_ge_one_proved hn Γ hns hmu
  exact Collision.Diffuse.toUniqueProds

end CollisionCorollaries

end MuPoly
end
