/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Uniform.D3.Statement
public import Order.Uniform.D3.Criterion
public import Order.Uniform.D3.Frobenius
public import Order.Uniform.D3.TorsionFree
public import Order.Uniform.D3.Seven
public import Order.Uniform.D3.Five
public import Order.Uniform.D3.Three
public import Order.Uniform.D3.Two

/-!
# Certified Re-Exports of All 11 Headline Theorems

This module re-exports all 11 headline theorems in `namespace Collision.D3.Proved` on the
definitions of `Order.Uniform.D3.Statement` and `Collision`, backed by kernel-checked proofs
using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Collision.D3.Proved

/-- **Theorem 1 (Finite-Automorphism Two-Chain Ravel Criterion).** -/
theorem not_diffuse_of_twoChain_aut {G : Type*} [Group G]
    (H : Subgroup (MulAut G)) [Finite H]
    (τ₁ τ₂ : H) {y g h : G} (hg : g ≠ 1) (hh : h ≠ 1)
    {L M m₁ m₂ n₁ n₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₁L : m₁ < L) (hm₂ : 1 ≤ m₂) (hm₂L : m₂ < L)
    (hn₁ : 1 ≤ n₁) (hn₁M : n₁ < M) (hn₂ : 1 ≤ n₂) (hn₂M : n₂ < M)
    (hE₁ : y = τ₁.1 (y * h ^ n₁ * g ^ m₁))
    (hE₂ : y * h ^ n₁ * g ^ L = τ₂.1 (y * h ^ n₂))
    (hE₃ : y * h ^ M = (τ₁ * τ₂).1 (y * h ^ n₁ * g ^ m₂)) :
    (∃ A : Finset G, Collision.IsRavel A ∧ A.card ≤ Nat.card H * (L + M - 2)) ∧
      ¬ Collision.Diffuse G :=
  Collision.D3.Proof.not_diffuse_of_twoChain_aut H τ₁ τ₂ hg hh hm₁ hm₁L hm₂ hm₂L hn₁ hn₁M hn₂ hn₂M
    hE₁ hE₂ hE₃

/-- **Theorem 2a (Existence of Frobenius lift at `p = 7`).** -/
theorem exists_frobeniusLift_seven [Fact (Nat.Prime 7)] :
    ∃ σ : CubicPadicInt 7 (-2) 0 ≃+* CubicPadicInt 7 (-2) 0,
      IsFrobeniusLift 7 (-2) 0 σ :=
  Collision.D3.Proof.exists_frobeniusLift_seven

/-- **Theorem 2b (Existence of Frobenius lift at `p = 5`).** -/
theorem exists_frobeniusLift_five [Fact (Nat.Prime 5)] :
    ∃ σ : CubicPadicInt 5 1 1 ≃+* CubicPadicInt 5 1 1,
      IsFrobeniusLift 5 1 1 σ :=
  Collision.D3.Proof.exists_frobeniusLift_five

/-- **Theorem 2c (Existence of Frobenius lift at `p = 3`).** -/
theorem exists_frobeniusLift_three [Fact (Nat.Prime 3)] :
    ∃ σ : CubicPadicInt 3 1 (-1) ≃+* CubicPadicInt 3 1 (-1),
      IsFrobeniusLift 3 1 (-1) σ :=
  Collision.D3.Proof.exists_frobeniusLift_three

/-- **Theorem 2d (Existence of Frobenius lift at `p = 2`).** -/
theorem exists_frobeniusLift_two [Fact (Nat.Prime 2)] :
    ∃ σ : CubicPadicInt 2 1 1 ≃+* CubicPadicInt 2 1 1,
      IsFrobeniusLift 2 1 1 σ :=
  Collision.D3.Proof.exists_frobeniusLift_two

/-- **Theorem 3 (Torsion-freeness of `SL₁^k(𝒪_{D₃})`).** -/
theorem sl1D3GammaK_isMulTorsionFree (p : ℕ) [Fact p.Prime] (c₀ c₁ : ℤ_[p])
    (σ : CubicPadicInt p c₀ c₁ ≃+* CubicPadicInt p c₀ c₁) (k : ℕ)
    (hpk : (p ≠ 2 ∧ 1 ≤ k) ∨ (p = 2 ∧ 2 ≤ k)) :
    IsMulTorsionFree (SL1D3GammaK p c₀ c₁ σ k) :=
  Collision.D3.Proof.sl1D3GammaK_isMulTorsionFree p c₀ c₁ σ k hpk

/-- **Theorem 4 (Non-diffuseness of `SL₁^k(𝒪_{D₃})` at `p = 7` for all `k ≥ 1`).** -/
theorem sl1D3GammaK_seven_not_diffuse [Fact (Nat.Prime 7)]
    (σ : CubicPadicInt 7 (-2) 0 ≃+* CubicPadicInt 7 (-2) 0)
    (hσ : IsFrobeniusLift 7 (-2) 0 σ) (k : ℕ) (hk : 1 ≤ k) :
    ¬ Collision.Diffuse (SL1D3GammaK 7 (-2) 0 σ k) :=
  Collision.D3.Proof.sl1D3GammaK_seven_not_diffuse σ hσ k hk

/-- **Theorem 5 (Non-diffuseness of `SL₁¹(𝒪_{D₃})` at `p = 5`).** -/
theorem sl1D3GammaK_five_not_diffuse [Fact (Nat.Prime 5)]
    (σ : CubicPadicInt 5 1 1 ≃+* CubicPadicInt 5 1 1)
    (hσ : IsFrobeniusLift 5 1 1 σ) :
    ¬ Collision.Diffuse (SL1D3GammaK 5 1 1 σ 1) :=
  Collision.D3.Proof.sl1D3GammaK_five_not_diffuse σ hσ

/-- **Theorem 6 (Non-diffuseness of `SL₁¹(𝒪_{D₃})` at `p = 3`).** -/
theorem sl1D3GammaK_three_not_diffuse [Fact (Nat.Prime 3)]
    (σ : CubicPadicInt 3 1 (-1) ≃+* CubicPadicInt 3 1 (-1))
    (hσ : IsFrobeniusLift 3 1 (-1) σ) :
    ¬ Collision.Diffuse (SL1D3GammaK 3 1 (-1) σ 1) :=
  Collision.D3.Proof.sl1D3GammaK_three_not_diffuse σ hσ

/-- **Theorem 7 (Non-diffuseness of `SL₁²(𝒪_{D₃})` at `p = 2`).** -/
theorem sl1D3GammaK_two_not_diffuse [Fact (Nat.Prime 2)]
    (σ : CubicPadicInt 2 1 1 ≃+* CubicPadicInt 2 1 1)
    (hσ : IsFrobeniusLift 2 1 1 σ) :
    ¬ Collision.Diffuse (SL1D3GammaK 2 1 1 σ 2) :=
  Collision.D3.Proof.sl1D3GammaK_two_not_diffuse σ hσ

/-- **Corollary 8 (Non-left-orderability of `SL₁^k(𝒪_{D₃})` at `p = 7` for all `k ≥ 1`).** -/
theorem sl1D3GammaK_seven_not_isLeftOrderable [Fact (Nat.Prime 7)]
    (σ : CubicPadicInt 7 (-2) 0 ≃+* CubicPadicInt 7 (-2) 0)
    (hσ : IsFrobeniusLift 7 (-2) 0 σ) (k : ℕ) (hk : 1 ≤ k) :
    ¬ Collision.IsLeftOrderable (SL1D3GammaK 7 (-2) 0 σ k) :=
  Collision.D3.Proof.sl1D3GammaK_seven_not_isLeftOrderable σ hσ k hk

end Collision.D3.Proved
