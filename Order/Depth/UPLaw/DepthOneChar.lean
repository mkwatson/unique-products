/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Depth.UPLaw.Statement

import Mathlib.Tactic.Group

/-!
# Exact 10-offset combinatorial characterization of `DepthInv.IsDepthObstacle 1`

This module proves **Theorem 5** (`UPLaw.DepthOneChar.depthObstacle_one_iff_tenOffset`):
in any group `G`, `DepthInv.IsDepthObstacle 1 A` holds if and only if `A` is nonempty and every
`a ∈ A` admits `g, h₁, h₂ ∈ G \ {1}` such that the ten symmetric left-translated elements
`g a, g⁻¹ a`, `{h₁ g a, g⁻¹ h₁ g a, h₁⁻¹ a, h₁⁻¹ g a}`, and
`{h₂ g⁻¹ a, g h₂ g⁻¹ a, h₂⁻¹ a, h₂⁻¹ g⁻¹ a}` all lie in `A`.
-/

@[expose] public section

universe u

namespace UPLaw.DepthOneChar

open Finset DepthInv

/-- **Theorem 5 (Exact 10-offset combinatorial characterization of
`DepthInv.IsDepthObstacle 1`)**. -/
theorem depthObstacle_one_iff_tenOffset
    {G : Type u} [Group G] (A : Finset G) :
    DepthInv.IsDepthObstacle 1 A ↔
      A.Nonempty ∧ ∀ a ∈ A, ∃ g h₁ h₂ : G,
        g ≠ 1 ∧ h₁ ≠ 1 ∧ h₂ ≠ 1 ∧
        g * a ∈ A ∧ g⁻¹ * a ∈ A ∧
        h₁ * g * a ∈ A ∧ g⁻¹ * h₁ * g * a ∈ A ∧ h₁⁻¹ * a ∈ A ∧ h₁⁻¹ * g * a ∈ A ∧
        h₂ * g⁻¹ * a ∈ A ∧ g * h₂ * g⁻¹ * a ∈ A ∧ h₂⁻¹ * a ∈ A ∧ h₂⁻¹ * g⁻¹ * a ∈ A := by
  let _ : DecidableEq G := Classical.decEq G
  constructor
  · rintro ⟨hAne, hobs⟩
    refine ⟨hAne, fun a ha ↦ ?_⟩
    obtain ⟨g, hg, hbase, hstep⟩ := hobs a ha
    have hga : g * a ∈ A := by simpa using hbase 1 (by simp) g (by simp)
    have hgia : g⁻¹ * a ∈ A := by simpa using hbase g (by simp) 1 (by simp)
    obtain ⟨h₁, hh₁, htree₁⟩ := hstep 1 (by simp) g (by simp)
    obtain ⟨k, hk, htree₂⟩ := hstep g (by simp) 1 (by simp)
    let h₂ : G := g⁻¹ * k * g
    have hh₂ : h₂ ≠ 1 := by
      intro h1
      apply hk
      have h1' : g⁻¹ * k * g = 1 := h1
      calc k = g * (g⁻¹ * k * g) * g⁻¹ := by group
        _ = g * 1 * g⁻¹ := by rw [h1']
        _ = 1 := by group
    refine ⟨g, h₁, h₂, hg, hh₁, hh₂, hga, hgia, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [mul_assoc] using htree₁ 1 (by simp) (h₁ * g) (by simp)
    · simpa [mul_assoc] using htree₁ g (by simp) (h₁ * g) (by simp)
    · simpa [mul_assoc] using htree₁ (h₁ * 1) (by simp) 1 (by simp)
    · simpa [mul_assoc] using htree₁ (h₁ * 1) (by simp) g (by simp)
    · have hm := htree₂ g (by simp) (k * 1) (by simp)
      have heq : g⁻¹ * (k * 1) * a = h₂ * g⁻¹ * a := by dsimp only [h₂]; group
      rwa [heq] at hm
    · have hm := htree₂ 1 (by simp) (k * 1) (by simp)
      have heq : (1 : G)⁻¹ * (k * 1) * a = g * h₂ * g⁻¹ * a := by dsimp only [h₂]; group
      rwa [heq] at hm
    · have hm := htree₂ (k * g) (by simp) g (by simp)
      have heq : (k * g)⁻¹ * g * a = h₂⁻¹ * a := by dsimp only [h₂]; group
      rwa [heq] at hm
    · have hm := htree₂ (k * g) (by simp) 1 (by simp)
      have heq : (k * g)⁻¹ * 1 * a = h₂⁻¹ * g⁻¹ * a := by dsimp only [h₂]; group
      rwa [heq] at hm
  · rintro ⟨hAne, hten⟩
    refine ⟨hAne, fun a ha ↦ ?_⟩
    obtain ⟨g, h₁, h₂, hg, hh₁, hh₂, hga, hgia,
      h1a, h1b, h1c, h1d, h2a, h2b, h2c, h2d⟩ := hten a ha
    have hbase : ∀ s ∈ ({1, g} : Finset G), ∀ t ∈ ({1, g} : Finset G), s⁻¹ * t * a ∈ A := by
      intro s hs t ht
      simp only [mem_insert, mem_singleton] at hs ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · simpa using ha
      · simpa using hga
      · simpa using hgia
      · simpa using ha
    refine ⟨g, hg, hbase, fun x hx y hy ↦ ?_⟩
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]
    · -- Cell `(1, 1)`: mate `h = g` keeps `{1, g}` unchanged.
      refine ⟨g, hg, fun s hs t ht ↦ ?_⟩
      have hs' : s ∈ ({1, g} : Finset G) := by
        simp only [mul_one, mem_insert, mem_singleton] at hs ⊢
        rcases hs with hs | hs | hs <;> simp [hs]
      have ht' : t ∈ ({1, g} : Finset G) := by
        simp only [mul_one, mem_insert, mem_singleton] at ht ⊢
        rcases ht with ht | ht | ht <;> simp [ht]
      exact hbase s hs' t ht'
    · -- Cell `(1, g)`: mate `h = h₁`.
      refine ⟨h₁, hh₁, fun s hs t ht ↦ ?_⟩
      simp only [mul_one, mem_insert, mem_singleton] at hs ht
      rcases hs with hs | hs | hs <;> rcases ht with ht | ht | ht <;> rw [hs, ht]
      · simpa [mul_assoc] using hga
      · simpa [mul_assoc] using h1c
      · simpa [mul_assoc] using h1d
      · simpa [mul_assoc] using h1a
      · simpa using ha
      · simpa using hga
      · simpa [mul_assoc] using h1b
      · simpa using hgia
      · simpa using ha
    · -- Cell `(g, 1)`: mate `k = g * h₂ * g⁻¹`.
      let k : G := g * h₂ * g⁻¹
      have hk : k ≠ 1 := by
        intro h1
        apply hh₂
        have h1' : g * h₂ * g⁻¹ = 1 := h1
        calc h₂ = g⁻¹ * (g * h₂ * g⁻¹) * g := by group
          _ = g⁻¹ * 1 * g := by rw [h1']
          _ = 1 := by group
      refine ⟨k, hk, fun s hs t ht ↦ ?_⟩
      simp only [mul_one, mem_insert, mem_singleton] at hs ht
      rcases hs with hs | hs | hs <;> rcases ht with ht | ht | ht <;> rw [hs, ht]
      · have heq : (k * g)⁻¹ * k * a = g⁻¹ * a := by group
        rwa [heq]
      · have heq : (k * g)⁻¹ * 1 * a = h₂⁻¹ * g⁻¹ * a := by dsimp only [k]; group
        rwa [heq]
      · have heq : (k * g)⁻¹ * g * a = h₂⁻¹ * a := by dsimp only [k]; group
        rwa [heq]
      · have heq : (1 : G)⁻¹ * k * a = g * h₂ * g⁻¹ * a := by dsimp only [k]; group
        rwa [heq]
      · simpa using ha
      · simpa using hga
      · have heq : g⁻¹ * k * a = h₂ * g⁻¹ * a := by dsimp only [k]; group
        rwa [heq]
      · simpa using hgia
      · simpa using ha
    · -- Cell `(g, g)`: mate `h = g⁻¹` keeps `{1, g}` unchanged.
      refine ⟨g⁻¹, inv_ne_one.mpr hg, fun s hs t ht ↦ ?_⟩
      have hs' : s ∈ ({1, g} : Finset G) := by
        simp only [inv_mul_cancel, mem_insert, mem_singleton] at hs ⊢
        rcases hs with hs | hs | hs <;> simp [hs]
      have ht' : t ∈ ({1, g} : Finset G) := by
        simp only [inv_mul_cancel, mem_insert, mem_singleton] at ht ⊢
        rcases ht with ht | ht | ht <;> simp [ht]
      exact hbase s hs' t ht'

end UPLaw.DepthOneChar
