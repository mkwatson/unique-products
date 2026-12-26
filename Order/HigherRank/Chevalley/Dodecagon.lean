/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.CollisionBridge
public import Order.HigherRank.Chevalley.Bending
public import Order.HigherRank.RavelWhy
public import Mathlib.Tactic.FinCases

/-!
# The `G₂` dodecagon criterion

Reuses the published Heisenberg hexagon criterion (`HigherRank.IsHeisenbergHexagon`,
`HigherRank.Proved.heisenbergHexagon_exists_ravel`, and
`HigherRank.Proved.heisenbergHexagon_not_diffuse`) bridged to `Collision` via
`Order.CollisionBridge`, and proves the four `G₂` dodecagon headline theorems:
* `g2Dodecagon_exists_ravel`
* `g2Dodecagon_not_diffuse`
* `g2DodecagonGroup_hom_not_diffuse`
* `g2ChevalleyDodecagonGroup_embed_not_diffuse`
-/

@[expose] public section

namespace Collision.Chevalley.Proof

open Finset

/-! ### Bridge from published `HigherRank` hexagon theorems to `Collision` -/

lemma heisenbergHexagon_exists_ravel {H : Type*} [Group H]
    {s : ZMod 6 → H} {m : ZMod 6 → ℤ} (h : HigherRank.IsHeisenbergHexagon s m)
    (hinf : ∀ i : ZMod 6, ∀ n : ℤ, n ≠ 0 → s i ^ n ≠ 1) :
    ∃ A : Finset H, Collision.IsRavel A ∧
      A.card ≤ 920 * Nat.log 2 (Finset.univ.sup fun i : ZMod 6 => (m i).natAbs) + 1610 := by
  obtain ⟨A, hA, hcard⟩ := HigherRank.Proved.heisenbergHexagon_exists_ravel h hinf
  refine ⟨A, Collision.isRavel_iff_no_isExtremal.mpr ⟨hA.1, fun a ha => ?_⟩, hcard⟩
  exact hA.2 a ha.1 ((Collision.isExtremal_iff_higherRank A a).mp ha)

lemma heisenbergHexagon_not_diffuse {H : Type*} [Group H]
    {s : ZMod 6 → H} {m : ZMod 6 → ℤ} (h : HigherRank.IsHeisenbergHexagon s m) :
    ¬ Collision.Diffuse H :=
  fun hd => HigherRank.Proved.heisenbergHexagon_not_diffuse h
    (Collision.diffuse_iff_higherRank.mp hd)

/-! ### Index arithmetic for `longIdx12` -/

lemma longIdx12_add_one (j : ZMod 6) : longIdx12 (j + 1) = longIdx12 j + 2 := by
  fin_cases j <;> decide

lemma longIdx12_sub_one (j : ZMod 6) : longIdx12 (j - 1) = longIdx12 j - 2 := by
  fin_cases j <;> decide

lemma zmod12_even_or_odd (i : ZMod 12) :
    (∃ j : ZMod 6, i = longIdx12 j) ∨ (∃ j : ZMod 6, i = longIdx12 j + 1) := by
  fin_cases i
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inl ⟨2, rfl⟩
  · exact Or.inr ⟨2, rfl⟩
  · exact Or.inl ⟨3, rfl⟩
  · exact Or.inr ⟨3, rfl⟩
  · exact Or.inl ⟨4, rfl⟩
  · exact Or.inr ⟨4, rfl⟩
  · exact Or.inl ⟨5, rfl⟩
  · exact Or.inr ⟨5, rfl⟩

/-! ### Headlines 3–6: The `G₂` dodecagon criterion -/

/-- The six long roots of a `G₂` dodecagon form a Heisenberg hexagon whenever at least one long
root is nontrivial. -/
lemma isHeisenbergHexagon_long_of_isG2Dodecagon {H : Type*} [Group H]
    {s : ZMod 12 → H} {lam alpha beta1 beta2 gamma : ZMod 6 → ℤ}
    (h : IsG2Dodecagon s lam alpha beta1 beta2 gamma)
    (hlong : ∃ j : ZMod 6, s (longIdx12 j) ≠ 1) :
    HigherRank.IsHeisenbergHexagon (fun j => s (longIdx12 j)) lam where
  comm_adj j := by
    rw [longIdx12_add_one]
    exact h.comm_long_adj j
  comm_dist2 j := by
    rw [longIdx12_sub_one, longIdx12_add_one]
    exact h.comm_long_dist2 j
  exp_ne_zero := h.lam_ne_zero
  nontrivial := hlong

/-- Quantitative `G₂` dodecagon criterion (Headline 3). -/
theorem g2Dodecagon_exists_ravel {H : Type*} [Group H]
    {s : ZMod 12 → H} {lam alpha beta1 beta2 gamma : ZMod 6 → ℤ}
    (h : IsG2Dodecagon s lam alpha beta1 beta2 gamma)
    (hinf : ∀ i : ZMod 12, ∀ n : ℤ, n ≠ 0 → s i ^ n ≠ 1) :
    ∃ A : Finset H, Collision.IsRavel A ∧
      A.card ≤ 920 * Nat.log 2 (Finset.univ.sup fun j : ZMod 6 => (lam j).natAbs) + 1610 := by
  have hlong_ne : ∃ j : ZMod 6, s (longIdx12 j) ≠ 1 :=
    ⟨0, by simpa using hinf (longIdx12 0) 1 one_ne_zero⟩
  have hhex := isHeisenbergHexagon_long_of_isG2Dodecagon h hlong_ne
  exact heisenbergHexagon_exists_ravel hhex (fun j n hn => hinf (longIdx12 j) n hn)

/-- Any group containing a nontrivial `G₂` dodecagon is not diffuse (Headline 4). -/
theorem g2Dodecagon_not_diffuse {H : Type*} [Group H]
    {s : ZMod 12 → H} {lam alpha beta1 beta2 gamma : ZMod 6 → ℤ}
    (h : IsG2Dodecagon s lam alpha beta1 beta2 gamma) :
    ¬ Collision.Diffuse H := by
  by_cases hlong : ∃ j : ZMod 6, s (longIdx12 j) ≠ 1
  · exact heisenbergHexagon_not_diffuse (isHeisenbergHexagon_long_of_isG2Dodecagon h hlong)
  · push Not at hlong
    have hshort_ne : ∃ j : ZMod 6, s (longIdx12 j + 1) ≠ 1 := by
      rcases h.nontrivial with ⟨i, hi⟩
      rcases zmod12_even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact absurd (hlong j) hi
      · exact ⟨j, hi⟩
    have hhex_short : HigherRank.IsHeisenbergHexagon (fun j => s (longIdx12 j + 1)) alpha := by
      refine ⟨?_, ?_, h.alpha_ne_zero, hshort_ne⟩
      · intro j
        have hc := h.comm_short_adj (j + 1)
        rw [hlong (j + 1), one_zpow] at hc
        have h1 : longIdx12 (j + 1) - 1 = longIdx12 j + 1 := by
          rw [longIdx12_add_one]; ring
        rw [h1] at hc
        have hmul := congrArg (· * s (longIdx12 (j + 1) + 1) * s (longIdx12 j + 1)) hc
        simpa [Commute, SemiconjBy, mul_assoc] using hmul
      · intro j
        have hc := h.comm_short_dist2 j
        rw [hlong j, one_zpow, mul_one] at hc
        have h2 : longIdx12 j + 2 = longIdx12 (j + 1) := (longIdx12_add_one j).symm
        rw [h2, hlong (j + 1), one_zpow, mul_one] at hc
        have hsub : longIdx12 (j - 1) + 1 = longIdx12 j - 1 := by
          rw [longIdx12_sub_one]; ring
        have hadd : longIdx12 (j + 1) + 1 = longIdx12 j + 3 := by
          rw [longIdx12_add_one]; ring
        rw [hsub, hadd]
        exact hc
    exact heisenbergHexagon_not_diffuse hhex_short

/-- Homomorphism from `G2DodecagonGroup` nontrivial on a generator rules out diffuseness
(Headline 5). -/
theorem g2DodecagonGroup_hom_not_diffuse {H : Type*} [Group H]
    {lam alpha beta1 beta2 gamma : ZMod 6 → ℤ}
    (hzd₁ : ∀ j : ZMod 6, 2 * beta1 j = alpha j * gamma j)
    (hzd₂ : ∀ j : ZMod 6, 2 * beta2 j = -(alpha j * gamma (j + 1)))
    (hlam : ∀ j : ZMod 6, lam j ≠ 0)
    (halpha : ∀ j : ZMod 6, alpha j ≠ 0)
    (hgamma : ∀ j : ZMod 6, gamma j ≠ 0)
    (φ : G2DodecagonGroup lam alpha beta1 beta2 gamma →* H)
    (hφ : ∃ i : ZMod 12, φ (PresentedGroup.of i) ≠ 1) :
    ¬ Collision.Diffuse H := by
  let s : ZMod 12 → H := fun i => φ (PresentedGroup.of i)
  have hrel : ∀ r ∈ g2DodecagonRelators lam alpha beta1 beta2 gamma,
      (FreeGroup.lift s) r = 1 := by
    intro r hr
    have hmk : PresentedGroup.mk (rels := g2DodecagonRelators lam alpha beta1 beta2 gamma) r = 1 :=
      (QuotientGroup.eq_one_iff r).mpr (Subgroup.subset_normalClosure hr)
    have hcomp : FreeGroup.lift s =
        φ.comp (PresentedGroup.mk (rels := g2DodecagonRelators lam alpha beta1 beta2 gamma)) := by
      apply FreeGroup.ext_hom
      intro i
      simp [s, PresentedGroup.of]
    rw [hcomp, MonoidHom.comp_apply, hmk, map_one]
  have hof : ∀ x : ZMod 12, FreeGroup.lift s (FreeGroup.of x) = s x := fun x => by simp
  have hdod : IsG2Dodecagon s lam alpha beta1 beta2 gamma := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hzd₁, hzd₂, hlam, halpha, hgamma, hφ⟩
    · intro i
      have hr : FreeGroup.of i * FreeGroup.of (i + 1) * (FreeGroup.of i)⁻¹ *
          (FreeGroup.of (i + 1))⁻¹ ∈ g2DodecagonRelators lam alpha beta1 beta2 gamma :=
        Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
          (Set.mem_union_left _ (Set.mem_union_left _ ⟨i, rfl⟩))))
      have h1 := hrel _ hr
      simp only [map_mul, map_inv, hof] at h1
      have hmul := congrArg (· * s (i + 1) * s i) h1
      simpa [Commute, SemiconjBy, mul_assoc] using hmul
    · intro j
      have hr : FreeGroup.of (longIdx12 j) * FreeGroup.of (longIdx12 j + 2) *
          (FreeGroup.of (longIdx12 j))⁻¹ * (FreeGroup.of (longIdx12 j + 2))⁻¹ ∈
          g2DodecagonRelators lam alpha beta1 beta2 gamma :=
        Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
          (Set.mem_union_left _ (Set.mem_union_right _ ⟨j, rfl⟩))))
      have h1 := hrel _ hr
      simp only [map_mul, map_inv, hof] at h1
      have hmul := congrArg (· * s (longIdx12 j + 2) * s (longIdx12 j)) h1
      simpa [Commute, SemiconjBy, mul_assoc] using hmul
    · intro i
      have hr : FreeGroup.of i * FreeGroup.of (i + 3) * (FreeGroup.of i)⁻¹ *
          (FreeGroup.of (i + 3))⁻¹ ∈ g2DodecagonRelators lam alpha beta1 beta2 gamma :=
        Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
          (Set.mem_union_right _ ⟨i, rfl⟩)))
      have h1 := hrel _ hr
      simp only [map_mul, map_inv, hof] at h1
      have hmul := congrArg (· * s (i + 3) * s i) h1
      simpa [Commute, SemiconjBy, mul_assoc] using hmul
    · intro j
      have hr : FreeGroup.of (longIdx12 j - 1) * FreeGroup.of (longIdx12 j + 1) *
          (FreeGroup.of (longIdx12 j - 1))⁻¹ * (FreeGroup.of (longIdx12 j + 1))⁻¹ *
          (FreeGroup.of (longIdx12 j)) ^ (-gamma j) ∈
          g2DodecagonRelators lam alpha beta1 beta2 gamma :=
        Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨j, rfl⟩))
      have h1 := hrel _ hr
      simp only [map_mul, map_inv, map_zpow, hof] at h1
      have hmul := congrArg (· * s (longIdx12 j) ^ gamma j) h1
      simpa [mul_assoc, ← zpow_add] using hmul
    · intro j
      have hr : FreeGroup.of (longIdx12 j - 2) * FreeGroup.of (longIdx12 j + 2) *
          (FreeGroup.of (longIdx12 j - 2))⁻¹ * (FreeGroup.of (longIdx12 j + 2))⁻¹ *
          (FreeGroup.of (longIdx12 j)) ^ (-lam j) ∈
          g2DodecagonRelators lam alpha beta1 beta2 gamma :=
        Set.mem_union_left _ (Set.mem_union_right _ ⟨j, rfl⟩)
      have h1 := hrel _ hr
      simp only [map_mul, map_inv, map_zpow, hof] at h1
      have hmul := congrArg (· * s (longIdx12 j) ^ lam j) h1
      simpa [mul_assoc, ← zpow_add] using hmul
    · intro j
      have hr : FreeGroup.of (longIdx12 j - 1) * FreeGroup.of (longIdx12 j + 3) *
          (FreeGroup.of (longIdx12 j - 1))⁻¹ * (FreeGroup.of (longIdx12 j + 3))⁻¹ *
          (FreeGroup.of (longIdx12 j + 2)) ^ (-beta2 j) *
          (FreeGroup.of (longIdx12 j)) ^ (-beta1 j) *
          (FreeGroup.of (longIdx12 j + 1)) ^ (-alpha j) ∈
          g2DodecagonRelators lam alpha beta1 beta2 gamma :=
        Set.mem_union_right _ ⟨j, rfl⟩
      have h1 := hrel _ hr
      simp only [map_mul, map_inv, map_zpow, hof] at h1
      have hcancel : ∀ a x y z : H,
          a * z⁻¹ * y⁻¹ * x⁻¹ * x * y * z = a := fun a x y z => by
        simp [mul_assoc]
      have h1' : s (longIdx12 j - 1) * s (longIdx12 j + 3) * (s (longIdx12 j - 1))⁻¹ *
          (s (longIdx12 j + 3))⁻¹ * (s (longIdx12 j + 2) ^ beta2 j)⁻¹ *
          (s (longIdx12 j) ^ beta1 j)⁻¹ * (s (longIdx12 j + 1) ^ alpha j)⁻¹ = 1 := by
        simpa [zpow_neg] using h1
      calc
        s (longIdx12 j - 1) * s (longIdx12 j + 3) * (s (longIdx12 j - 1))⁻¹ *
            (s (longIdx12 j + 3))⁻¹
            = (s (longIdx12 j - 1) * s (longIdx12 j + 3) * (s (longIdx12 j - 1))⁻¹ *
              (s (longIdx12 j + 3))⁻¹ * (s (longIdx12 j + 2) ^ beta2 j)⁻¹ *
              (s (longIdx12 j) ^ beta1 j)⁻¹ * (s (longIdx12 j + 1) ^ alpha j)⁻¹) *
              s (longIdx12 j + 1) ^ alpha j * s (longIdx12 j) ^ beta1 j *
              s (longIdx12 j + 2) ^ beta2 j := (hcancel _ _ _ _).symm
        _ = s (longIdx12 j + 1) ^ alpha j * s (longIdx12 j) ^ beta1 j *
              s (longIdx12 j + 2) ^ beta2 j := by rw [h1', one_mul]
  exact g2Dodecagon_not_diffuse hdod

/-- Embedding `G2ChevalleyDodecagonGroup N` (`N ≠ 0`) rules out diffuseness (Headline 6). -/
theorem g2ChevalleyDodecagonGroup_embed_not_diffuse {H : Type*} [Group H]
    {N : ℤ} (hN : N ≠ 0) (φ : G2ChevalleyDodecagonGroup N →* H)
    (hφ : Function.Injective φ) :
    ¬ Collision.Diffuse H := by
  -- Map `G2ChevalleyDodecagonGroup N →* Multiplicative (ZMod 2)` sending even ↦ 0, odd ↦ 1.
  let f : ZMod 12 → Multiplicative (ZMod 2) := fun i =>
    Multiplicative.ofAdd (if i.val % 2 = 0 then (0 : ZMod 2) else 1)
  have hf_even : ∀ j : ZMod 6, f (longIdx12 j) = 1 := by
    intro j
    fin_cases j <;> rfl
  have hf_even2 : ∀ j : ZMod 6, f (longIdx12 j + 2) = 1 := by
    intro j
    rw [← longIdx12_add_one]
    exact hf_even (j + 1)
  have htwo : ∀ a : Multiplicative (ZMod 2), a ^ (2 : ℤ) = 1 := by
    intro a
    change Multiplicative.ofAdd ((2 : ℤ) • Multiplicative.toAdd a) = Multiplicative.ofAdd 0
    congr 1
    generalize Multiplicative.toAdd a = x
    fin_cases x <;> decide
  have hof : ∀ x : ZMod 12, FreeGroup.lift f (FreeGroup.of x) = f x := fun x => by simp
  have hrel : ∀ r ∈ g2DodecagonRelators (fun _ => N) (fun _ => -(2 * N)) (fun _ => 3 * N ^ 2)
      (fun _ => -(3 * N ^ 2)) (fun _ => -(3 * N)), FreeGroup.lift f r = 1 := by
    intro r hr
    simp only [g2DodecagonRelators, Set.mem_union, Set.mem_range] at hr
    rcases hr with (((((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · simp
    · simp
    · simp
    · simp [hf_even, mul_comm]
    · simp [hf_even, mul_comm]
    · simp only [map_mul, map_inv, map_zpow, hof, hf_even, hf_even2, one_zpow, mul_one]
      have hcomm : f (longIdx12 j - 1) * f (longIdx12 j + 3) * (f (longIdx12 j - 1))⁻¹ *
          (f (longIdx12 j + 3))⁻¹ = 1 := by
        rw [mul_comm (f (longIdx12 j - 1)) (f (longIdx12 j + 3))]; simp [mul_assoc]
      rw [hcomm, one_mul, show - -(2 * N) = 2 * N by ring, zpow_mul, htwo, one_zpow]
  let ψ : G2ChevalleyDodecagonGroup N →* Multiplicative (ZMod 2) :=
    PresentedGroup.toGroup hrel
  have hof1_ne : PresentedGroup.of (1 : ZMod 12) ≠ (1 : G2ChevalleyDodecagonGroup N) := by
    intro h1
    have hψ1 : ψ (PresentedGroup.of (1 : ZMod 12)) = 1 := by rw [h1, map_one]
    have hψ1' : f (1 : ZMod 12) = 1 := by simpa [ψ] using hψ1
    exact absurd hψ1' (by decide)
  have hφ1_ne : φ (PresentedGroup.of (1 : ZMod 12)) ≠ 1 := by
    intro h1
    exact hof1_ne (hφ (h1.trans (map_one φ).symm))
  exact g2DodecagonGroup_hom_not_diffuse
    (fun _ => by ring) (fun _ => by ring)
    (fun _ => hN) (fun _ => by omega) (fun _ => by omega)
    φ ⟨1, hφ1_ne⟩

end Collision.Chevalley.Proof
