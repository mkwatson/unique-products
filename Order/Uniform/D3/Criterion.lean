/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Uniform.D3.Statement
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite-Automorphism Two-Chain Ravel Criterion (Theorem 1)

We prove `Collision.D3.Proof.not_diffuse_of_twoChain_aut`: if a group `G` admits a finite
subgroup `H ≤ MulAut G`, automorphisms `τ₁, τ₂ ∈ H`, nontrivial shifts `g, h ∈ G`, and positive
integers `1 ≤ m₁, m₂ < L`, `1 ≤ n₁, n₂ < M` satisfying the three two-chain endpoint gluing
relations, then the inverse `H`-orbit of the interior chain points forms an explicit finite ravel
of cardinality at most `Nat.card H * (L + M - 2)`, so `G` fails `Collision.Diffuse`.
-/

@[expose] public section

namespace Collision.D3.Proof

open Finset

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
      ¬ Collision.Diffuse G := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let x : G := y * h ^ n₁
  let Pint : Finset G := (Finset.Ico 1 L).image fun m ↦ x * g ^ m
  let Qint : Finset G := (Finset.Ico 1 M).image fun n ↦ y * h ^ n
  let base : Finset G := Pint ∪ Qint
  let Aright : Finset G := Finset.univ.biUnion fun σ : H ↦ base.image fun w ↦ σ.1 w
  let A : Finset G := Aright.image fun w ↦ w⁻¹
  have hmemP : ∀ {m : ℕ}, 1 ≤ m → m < L → x * g ^ m ∈ base := fun {m} h1 h2 ↦
    mem_union_left _ (mem_image.mpr ⟨m, mem_Ico.mpr ⟨h1, h2⟩, rfl⟩)
  have hmemQ : ∀ {n : ℕ}, 1 ≤ n → n < M → y * h ^ n ∈ base := fun {n} h1 h2 ↦
    mem_union_right _ (mem_image.mpr ⟨n, mem_Ico.mpr ⟨h1, h2⟩, rfl⟩)
  have hmemAright : ∀ (σ : H) {w : G}, w ∈ base → σ.1 w ∈ Aright := fun σ _ hw ↦
    mem_biUnion.mpr ⟨σ, mem_univ σ, mem_image.mpr ⟨_, hw, rfl⟩⟩
  have hmemA : ∀ {w : G}, w ∈ Aright → w⁻¹ ∈ A := fun hw ↦
    mem_image.mpr ⟨_, hw, rfl⟩
  have hAne : A.Nonempty := by
    refine ⟨((1 : H).1 (x * g ^ m₁))⁻¹, hmemA (hmemAright 1 (hmemP hm₁ hm₁L))⟩
  have hravel : Collision.IsRavel A := by
    refine ⟨hAne, fun a ha ↦ ?_⟩
    obtain ⟨w, hw, rfl⟩ := mem_image.mp ha
    obtain ⟨σ, -, hwσ⟩ := mem_biUnion.mp hw
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hwσ
    rcases mem_union.mp hz with hzP | hzQ
    · obtain ⟨m, hm, rfl⟩ := mem_image.mp hzP
      rw [mem_Ico] at hm
      refine ⟨σ.1 g, ?_, ?_, ?_⟩
      · intro h1
        apply hg
        exact σ.1.injective (h1.trans (map_one σ.1).symm)
      · -- `σ g * (σ (x * g^m))⁻¹ = (σ (x * g^(m - 1)))⁻¹`
        have hstep : σ.1 g * (σ.1 (x * g ^ m))⁻¹ = (σ.1 (x * g ^ (m - 1)))⁻¹ := by
          have hpow : x * g ^ m = x * g ^ (m - 1) * g := by
            calc x * g ^ m = x * (g ^ (m - 1) * g) := by rw [← pow_succ, Nat.sub_add_cancel hm.1]
              _ = x * g ^ (m - 1) * g := (mul_assoc _ _ _).symm
          rw [hpow, map_mul, mul_inv_rev, mul_inv_cancel_left]
        rw [hstep]
        apply hmemA
        by_cases hm1 : m = 1
        · subst hm1
          simpa [x] using hmemAright σ (hmemQ hn₁ hn₁M)
        · exact hmemAright σ (hmemP (by omega) (by omega))
      · -- `(σ g)⁻¹ * (σ (x * g^m))⁻¹ = (σ (x * g^(m + 1)))⁻¹`
        have hstep : (σ.1 g)⁻¹ * (σ.1 (x * g ^ m))⁻¹ = (σ.1 (x * g ^ (m + 1)))⁻¹ := by
          rw [← mul_inv_rev, ← map_mul, mul_assoc, ← pow_succ]
        rw [hstep]
        apply hmemA
        by_cases htop : m + 1 = L
        · rw [htop]
          have heq : σ.1 (x * g ^ L) = (σ * τ₂).1 (y * h ^ n₂) := by
            change σ.1 (y * h ^ n₁ * g ^ L) = σ.1 (τ₂.1 (y * h ^ n₂))
            rw [hE₂]
          rw [heq]
          exact hmemAright (σ * τ₂) (hmemQ hn₂ hn₂M)
        · exact hmemAright σ (hmemP (by omega) (by omega))
    · obtain ⟨n, hn, rfl⟩ := mem_image.mp hzQ
      rw [mem_Ico] at hn
      refine ⟨σ.1 h, ?_, ?_, ?_⟩
      · intro h1
        apply hh
        exact σ.1.injective (h1.trans (map_one σ.1).symm)
      · -- `σ h * (σ (y * h^n))⁻¹ = (σ (y * h^(n - 1)))⁻¹`
        have hstep : σ.1 h * (σ.1 (y * h ^ n))⁻¹ = (σ.1 (y * h ^ (n - 1)))⁻¹ := by
          have hpow : y * h ^ n = y * h ^ (n - 1) * h := by
            calc y * h ^ n = y * (h ^ (n - 1) * h) := by rw [← pow_succ, Nat.sub_add_cancel hn.1]
              _ = y * h ^ (n - 1) * h := (mul_assoc _ _ _).symm
          rw [hpow, map_mul, mul_inv_rev, mul_inv_cancel_left]
        rw [hstep]
        apply hmemA
        by_cases hn1 : n = 1
        · subst hn1
          have heq : σ.1 (y * h ^ (1 - 1)) = (σ * τ₁).1 (x * g ^ m₁) := by
            simp only [Nat.sub_self, pow_zero, mul_one]
            change σ.1 y = σ.1 (τ₁.1 (y * h ^ n₁ * g ^ m₁))
            exact congrArg σ.1 hE₁
          rw [heq]
          exact hmemAright (σ * τ₁) (hmemP hm₁ hm₁L)
        · exact hmemAright σ (hmemQ (by omega) (by omega))
      · -- `(σ h)⁻¹ * (σ (y * h^n))⁻¹ = (σ (y * h^(n + 1)))⁻¹`
        have hstep : (σ.1 h)⁻¹ * (σ.1 (y * h ^ n))⁻¹ = (σ.1 (y * h ^ (n + 1)))⁻¹ := by
          rw [← mul_inv_rev, ← map_mul, mul_assoc, ← pow_succ]
        rw [hstep]
        apply hmemA
        by_cases htop : n + 1 = M
        · rw [htop]
          have heq : σ.1 (y * h ^ M) = (σ * (τ₁ * τ₂)).1 (x * g ^ m₂) := by
            change σ.1 (y * h ^ M) = σ.1 ((τ₁ * τ₂).1 (y * h ^ n₁ * g ^ m₂))
            rw [hE₃]
          rw [heq]
          exact hmemAright (σ * (τ₁ * τ₂)) (hmemP hm₂ hm₂L)
        · exact hmemAright σ (hmemQ (by omega) (by omega))
  have hcard : A.card ≤ Nat.card H * (L + M - 2) := by
    have hP : Pint.card ≤ L - 1 := by
      calc Pint.card ≤ (Finset.Ico 1 L).card := card_image_le
        _ = L - 1 := Nat.card_Ico 1 L
    have hQ : Qint.card ≤ M - 1 := by
      calc Qint.card ≤ (Finset.Ico 1 M).card := card_image_le
        _ = M - 1 := Nat.card_Ico 1 M
    have hbase : base.card ≤ L + M - 2 := by
      calc base.card ≤ Pint.card + Qint.card := card_union_le Pint Qint
        _ ≤ (L - 1) + (M - 1) := Nat.add_le_add hP hQ
        _ = L + M - 2 := by omega
    calc A.card ≤ Aright.card := card_image_le
      _ ≤ ∑ _σ : H, (base.image fun w ↦ _σ.1 w).card := card_biUnion_le
      _ ≤ ∑ _σ : H, base.card := Finset.sum_le_sum fun _ _ ↦ card_image_le
      _ = Fintype.card H * base.card := by simp [Finset.sum_const, smul_eq_mul]
      _ = Nat.card H * base.card := by rw [Nat.card_eq_fintype_card]
      _ ≤ Nat.card H * (L + M - 2) := Nat.mul_le_mul_left _ hbase
  refine ⟨⟨A, hravel, hcard⟩, fun hdiff ↦ ?_⟩
  exact (Collision.diffuse_iff_forall_not_isRavel.mp hdiff) A hravel

end Collision.D3.Proof
end
