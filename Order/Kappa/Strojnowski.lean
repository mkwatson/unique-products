module

public import Collision.Capacity
public import Collision.Units

import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-!
# Quantitative Strojnowski (two-floor) theorem

This file proves the quantitative two-floor theorem: if a product set `A * B` in a group `G`
has at least two elements and every element except at most one has representation count at least
`k + 1`, then `G` admits a witness `(A', B')` to `HasMinMult A' B' (k + 1)` with
`|A'|, |B'| ≤ |A| * |B|`.

As a direct corollary at `k = 1`, we obtain the quadratic converse to `Collision.mUnit_le_m2_two`:
`2 * m2 G 2 ≤ mUnit G * mUnit G`.
-/

@[expose] public section

namespace Kappa

open Collision Finset
open scoped Pointwise

section Strojnowski

variable {G : Type*} [Group G]

/-- Translating `A` on the left by `c` and `B` on the right by `d` preserves `repCount`. -/
lemma repCount_mulLeft_mulRight (A B : Finset G) (c d g : G) :
    repCount (A.map (Equiv.mulLeft c).toEmbedding)
      (B.map (Equiv.mulRight d).toEmbedding) (c * g * d) = repCount A B g := by
  classical
  rw [repCount_eq_card_filter, repCount_eq_card_filter]
  symm
  refine card_bij (fun p _ ↦ (c * p.1, p.2 * d)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [mem_filter, mem_product] at hp ⊢
    refine ⟨⟨(mem_map' (Equiv.mulLeft c).toEmbedding).mpr hp.1.1,
      (mem_map' (Equiv.mulRight d).toEmbedding).mpr hp.1.2⟩, ?_⟩
    rw [← hp.2]
    group
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    rw [Prod.mk.injEq] at heq
    exact Prod.ext (mul_left_cancel heq.1) (mul_right_cancel heq.2)
  · rintro ⟨x, y⟩ hp
    rw [mem_filter, mem_product] at hp
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hp.1.1
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hp.1.2
    refine ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, ?_⟩, rfl⟩
    have hmul : c * (a * b) * d = c * g * d := by
      simpa [mul_assoc] using hp.2
    exact mul_left_cancel (mul_right_cancel hmul)

/-- For any `w : G`, `repCount U V w ≤ V.card`. -/
lemma repCount_le_card_right (U V : Finset G) (w : G) : repCount U V w ≤ V.card := by
  classical
  rw [repCount_eq_card_filter]
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · rintro ⟨u, v⟩ hp
    exact (mem_product.mp (mem_filter.mp hp).1).2
  · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ hv
    have hv' : v₁ = v₂ := hv
    subst hv'
    have h1 := (mem_filter.mp hp₁).2
    have h2 := (mem_filter.mp hp₂).2
    exact Prod.ext (mul_right_cancel (h1.trans h2.symm)) rfl

open scoped Classical in
/-- **Quantitative Strojnowski (two-floor) theorem**: if `A, B ⊆ G` are nonempty finite subsets
with `2 ≤ |A * B|` such that every element of `A * B` except at most one has representation count
at least `k + 1`, then `G` admits a witness `(A', B')` to `HasMinMult A' B' (k + 1)` with
`|A'|, |B'| ≤ |A| * |B|`. -/
theorem exists_hasMinMult_of_at_most_one_low {G : Type*} [Group G] {A B : Finset G} {k : ℕ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hcard : 2 ≤ (A * B).card)
    (hlow : ∃ g₀ : G, ∀ g ∈ A * B, g ≠ g₀ → k + 1 ≤ repCount A B g) :
    ∃ A' B' : Finset G, HasMinMult A' B' (k + 1) ∧
      A'.card ≤ A.card * B.card ∧ B'.card ≤ A.card * B.card := by
  obtain ⟨g₀, hg₀⟩ := hlow
  by_cases hmem : g₀ ∈ A * B
  · -- Normalize so that `1 ∈ U ∩ V` and the exceptional element is `1`.
    obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := mem_mul.mp hmem
    let U : Finset G := A.map (Equiv.mulLeft a₀⁻¹).toEmbedding
    let V : Finset G := B.map (Equiv.mulRight b₀⁻¹).toEmbedding
    have hUcard : U.card = A.card := card_map _
    have hVcard : V.card = B.card := card_map _
    have h1U : (1 : G) ∈ U := by
      have : a₀⁻¹ * a₀ ∈ U := (mem_map' (Equiv.mulLeft a₀⁻¹).toEmbedding).mpr ha₀
      simpa using this
    have h1V : (1 : G) ∈ V := by
      have : b₀ * b₀⁻¹ ∈ V := (mem_map' (Equiv.mulRight b₀⁻¹).toEmbedding).mpr hb₀
      simpa using this
    have hUV_mem : ∀ w : G, w ∈ U * V ↔ a₀ * w * b₀ ∈ A * B := by
      intro w
      constructor
      · intro hw
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp hw
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hu
        obtain ⟨b, hb, rfl⟩ := mem_map.mp hv
        change a₀ * (a₀⁻¹ * a * (b * b₀⁻¹)) * b₀ ∈ A * B
        have heq : a₀ * (a₀⁻¹ * a * (b * b₀⁻¹)) * b₀ = a * b := by group
        rw [heq]
        exact mul_mem_mul ha hb
      · intro hw
        obtain ⟨a, ha, b, hb, hab⟩ := mem_mul.mp hw
        have hw' : w = (a₀⁻¹ * a) * (b * b₀⁻¹) := by
          have : a₀ * w * b₀ = a * b := hab.symm
          calc
            w = a₀⁻¹ * (a₀ * w * b₀) * b₀⁻¹ := by group
            _ = a₀⁻¹ * (a * b) * b₀⁻¹ := by rw [this]
            _ = (a₀⁻¹ * a) * (b * b₀⁻¹) := by group
        rw [hw']
        exact mul_mem_mul ((mem_map' (Equiv.mulLeft a₀⁻¹).toEmbedding).mpr ha)
          ((mem_map' (Equiv.mulRight b₀⁻¹).toEmbedding).mpr hb)
    have hUV_low : ∀ w ∈ U * V, w ≠ 1 → k + 1 ≤ repCount U V w := by
      intro w hw hw1
      have hrep : repCount U V w = repCount A B (a₀ * w * b₀) := by
        have h := repCount_mulLeft_mulRight A B a₀⁻¹ b₀⁻¹ (a₀ * w * b₀)
        have heq : a₀⁻¹ * (a₀ * w * b₀) * b₀⁻¹ = w := by group
        rwa [heq] at h
      rw [hrep]
      apply hg₀ _ ((hUV_mem w).mp hw)
      intro heq
      apply hw1
      have : a₀ * w * b₀ = a₀ * 1 * b₀ := by simpa [hab₀] using heq
      exact mul_left_cancel (mul_right_cancel this)
    have hUV_card : 2 ≤ (U * V).card := by
      have hle : (A * B).card ≤ (U * V).card := by
        refine card_le_card_of_injOn (fun g ↦ a₀⁻¹ * g * b₀⁻¹) ?_ ?_
        · intro g hg
          rw [mem_coe, hUV_mem]
          have : a₀ * (a₀⁻¹ * g * b₀⁻¹) * b₀ = g := by group
          rw [this]
          exact mem_coe.mp hg
        · intro g₁ _ g₂ _ h
          exact mul_left_cancel (mul_right_cancel h)
      exact hcard.trans hle
    -- Since `|U * V| ≥ 2`, there is a non-identity element in `U * V`, forcing `k + 1 ≤ |V|`.
    have hkV : k + 1 ≤ V.card := by
      obtain ⟨w, hw, hw1⟩ := exists_mem_ne (Nat.lt_of_lt_of_le Nat.one_lt_two hUV_card) (1 : G)
      exact (hUV_low w hw hw1).trans (repCount_le_card_right U V w)
    let A' : Finset G := V⁻¹ * U
    let B' : Finset G := V * U⁻¹
    have hA'ne : A'.Nonempty :=
      ⟨1, by simpa using mul_mem_mul (mem_inv.mpr (by simpa using h1V)) h1U⟩
    have hB'ne : B'.Nonempty :=
      ⟨1, by simpa using mul_mem_mul h1V (mem_inv.mpr (by simpa using h1U))⟩
    have hA'card : A'.card ≤ A.card * B.card := by
      calc
        A'.card ≤ V⁻¹.card * U.card := card_mul_le
        _ = V.card * U.card := by rw [card_inv]
        _ = A.card * B.card := by rw [hUcard, hVcard, Nat.mul_comm]
    have hB'card : B'.card ≤ A.card * B.card := by
      calc
        B'.card ≤ V.card * U⁻¹.card := card_mul_le
        _ = V.card * U.card := by rw [card_inv]
        _ = A.card * B.card := by rw [hUcard, hVcard, Nat.mul_comm]
    refine ⟨A', B', ⟨hA'ne, hB'ne, fun g hg ↦ ?_⟩, hA'card, hB'card⟩
    obtain ⟨a', ha', b', hb', rfl⟩ := mem_mul.mp hg
    obtain ⟨v₁', hv₁', u₁, hu₁, rfl⟩ := mem_mul.mp ha'
    obtain ⟨v₁, hv₁, rfl⟩ := mem_inv.mp hv₁'
    obtain ⟨v₂, hv₂, u₂', hu₂', rfl⟩ := mem_mul.mp hb'
    obtain ⟨u₂, hu₂, rfl⟩ := mem_inv.mp hu₂'
    by_cases huv : u₁ * v₂ = 1
    · by_cases hg1 : v₁⁻¹ * u₁ * (v₂ * u₂⁻¹) = 1
      · -- Case `u₁ * v₂ = 1` and `g = 1`: `v ↦ (v⁻¹, v)` gives `|V| ≥ k + 1` representations.
        rw [hg1]
        refine hkV.trans ?_
        rw [repCount_eq_card_filter]
        refine card_le_card_of_injOn (fun v ↦ (v⁻¹, v)) ?_ ?_
        · intro v hv
          have hv' : v ∈ V := mem_coe.mp hv
          rw [mem_coe, mem_filter, mem_product]
          refine ⟨⟨?_, ?_⟩, inv_mul_cancel v⟩
          · have : v⁻¹ * 1 ∈ A' := mul_mem_mul (mem_inv.mpr (by simpa using hv')) h1U
            simpa using this
          · have : v * 1⁻¹ ∈ B' := mul_mem_mul hv' (mem_inv.mpr (by simpa using h1U))
            simpa using this
        · intro x _ y _ hxy
          exact congrArg Prod.snd hxy
      · -- Case `u₁ * v₂ = 1` and `g ≠ 1`: `g⁻¹ = u₂ * v₁ ∈ U * V \ {1}`.
        have hginv : (v₁⁻¹ * u₁ * (v₂ * u₂⁻¹))⁻¹ = u₂ * v₁ := by
          have : v₁⁻¹ * u₁ * (v₂ * u₂⁻¹) = v₁⁻¹ * (u₁ * v₂) * u₂⁻¹ := by group
          rw [this, huv]
          group
        have hne1 : u₂ * v₁ ≠ 1 := by
          intro h1
          apply hg1
          have : (v₁⁻¹ * u₁ * (v₂ * u₂⁻¹))⁻¹ = 1 := hginv.trans h1
          exact inv_eq_one.mp this
        have hle := hUV_low (u₂ * v₁) (mul_mem_mul hu₂ hv₁) hne1
        refine hle.trans ?_
        rw [repCount_eq_card_filter, repCount_eq_card_filter]
        refine card_le_card_of_injOn (fun p ↦ (p.2⁻¹, p.1⁻¹)) ?_ ?_
        · rintro ⟨x, y⟩ hp
          rw [mem_coe, mem_filter, mem_product] at hp ⊢
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · have : y⁻¹ * 1 ∈ A' := mul_mem_mul (mem_inv.mpr (by simpa using hp.1.2)) h1U
            simpa using this
          · have : 1 * x⁻¹ ∈ B' := mul_mem_mul h1V (mem_inv.mpr (by simpa using hp.1.1))
            simpa using this
          · have : y⁻¹ * x⁻¹ = (x * y)⁻¹ := by group
            rw [this, hp.2, ← hginv, inv_inv]
        · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
          rw [Prod.mk.injEq, inv_inj, inv_inj] at heq
          exact Prod.ext heq.2 heq.1
    · -- Case `u₁ * v₂ ≠ 1`: lift each factorization `x * y = u₁ * v₂` to `(v₁⁻¹ * x, y * u₂⁻¹)`.
      have hle := hUV_low (u₁ * v₂) (mul_mem_mul hu₁ hv₂) huv
      refine hle.trans ?_
      rw [repCount_eq_card_filter, repCount_eq_card_filter]
      refine card_le_card_of_injOn (fun p ↦ (v₁⁻¹ * p.1, p.2 * u₂⁻¹)) ?_ ?_
      · rintro ⟨x, y⟩ hp
        rw [mem_coe, mem_filter, mem_product] at hp ⊢
        refine ⟨⟨mul_mem_mul (mem_inv.mpr (by simpa using hv₁)) hp.1.1,
          mul_mem_mul hp.1.2 (mem_inv.mpr (by simpa using hu₂))⟩, ?_⟩
        calc
          v₁⁻¹ * x * (y * u₂⁻¹) = v₁⁻¹ * (x * y) * u₂⁻¹ := by group
          _ = v₁⁻¹ * (u₁ * v₂) * u₂⁻¹ := by rw [hp.2]
          _ = v₁⁻¹ * u₁ * (v₂ * u₂⁻¹) := by group
      · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
        rw [Prod.mk.injEq] at heq
        exact Prod.ext (mul_left_cancel heq.1) (mul_right_cancel heq.2)
  · -- When `g₀ ∉ A * B`, `(A, B)` already has minimum multiplicity `k + 1`.
    have hApos : 1 ≤ A.card := Nat.succ_le_of_lt (card_pos.mpr hA)
    have hBpos : 1 ≤ B.card := Nat.succ_le_of_lt (card_pos.mpr hB)
    refine ⟨A, B, ⟨hA, hB, fun g hg ↦ hg₀ g hg (fun h ↦ hmem (h ▸ hg))⟩, ?_, ?_⟩
    · exact Nat.le_mul_of_pos_right A.card hBpos
    · exact Nat.le_mul_of_pos_left B.card hApos

/-- When `mUnit G ≠ ⊤`, the infimum is attained by a pair `(A, B)` with `|A|, |B| ≥ 2` and at most
one unique product. -/
lemma exists_eq_mUnit {G : Type*} [Mul G] (h : mUnit G ≠ ⊤) :
    ∃ A B : Finset G, 2 ≤ A.card ∧ 2 ≤ B.card ∧ uniqueProdCount A B ≤ 1 ∧
      ((A.card + B.card : ℕ) : ℕ∞) = mUnit G := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h
  rw [← hn]
  by_contra hno
  push Not at hno
  have hsucc : ((n + 1 : ℕ) : ℕ∞) ≤ mUnit G := by
    refine le_sInf ?_
    rintro _ ⟨A, B, hA, hB, huniq, rfl⟩
    have hle : n ≤ A.card + B.card := by
      have := hn ▸ mUnit_le hA hB huniq
      exact_mod_cast this
    have hne : A.card + B.card ≠ n := fun heq ↦ hno A B hA hB huniq (by exact_mod_cast heq)
    exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne hle hne.symm)
  rw [← hn] at hsucc
  have : n + 1 ≤ n := by exact_mod_cast hsucc
  omega

/-- Quadratic converse to `Collision.mUnit_le_m2_two`: for every group `G`,
`2 * m2 G 2 ≤ mUnit G * mUnit G`. -/
theorem two_mul_m2_two_le_mUnit_sq (G : Type*) [Group G] :
    2 * m2 G 2 ≤ mUnit G * mUnit G := by
  classical
  by_cases htop : mUnit G = ⊤
  · simp [htop]
  · obtain ⟨A, B, hA2, hB2, huniq, hcard⟩ := exists_eq_mUnit htop
    have hAne : A.Nonempty := card_pos.mp (by omega)
    have hBne : B.Nonempty := card_pos.mp (by omega)
    have ⟨b₀, hb₀⟩ := hBne
    have hAB_card : 2 ≤ (A * B).card := by
      have hle : A.card ≤ (A * B).card :=
        card_le_card_of_injOn (fun a ↦ a * b₀) (fun a ha ↦ mul_mem_mul ha hb₀)
          (fun _ _ _ _ h ↦ mul_right_cancel h)
      exact hA2.trans hle
    have hlow : ∃ g₀ : G, ∀ g ∈ A * B, g ≠ g₀ → 2 ≤ repCount A B g := by
      let S := (A * B).filter fun g ↦ repCount A B g = 1
      have hScard : S.card ≤ 1 := huniq
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hScard with h0 | h1
      · refine ⟨1, fun g hg _ ↦ ?_⟩
        have hnot1 : repCount A B g ≠ 1 := by
          intro heq
          have : g ∈ S := mem_filter.mpr ⟨hg, heq⟩
          rw [card_eq_zero.mp h0] at this
          exact notMem_empty g this
        have hpos : 0 < repCount A B g := by
          obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hg
          exact repCount_pos_iff.mpr ⟨a, ha, b, hb, rfl⟩
        omega
      · obtain ⟨g₀, hg₀⟩ := card_eq_one.mp h1
        refine ⟨g₀, fun g hg hne ↦ ?_⟩
        have hnot1 : repCount A B g ≠ 1 := by
          intro heq
          have : g ∈ S := mem_filter.mpr ⟨hg, heq⟩
          rw [hg₀, mem_singleton] at this
          exact hne this
        have hpos : 0 < repCount A B g := by
          obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hg
          exact repCount_pos_iff.mpr ⟨a, ha, b, hb, rfl⟩
        omega
    obtain ⟨A', B', hAB', hA'le, hB'le⟩ :=
      exists_hasMinMult_of_at_most_one_low (k := 1) hAne hBne hAB_card hlow
    have hnat : 2 * (A'.card + B'.card) ≤ (A.card + B.card) * (A.card + B.card) := by
      have h4 : 4 * (A.card * B.card) ≤ (A.card + B.card) * (A.card + B.card) := by
        zify
        nlinarith [sq_nonneg ((A.card : ℤ) - (B.card : ℤ))]
      omega
    calc
      2 * m2 G 2 ≤ 2 * ((A'.card + B'.card : ℕ) : ℕ∞) :=
        mul_le_mul_right (m2_le_of_hasMinMult hAB') 2
      _ = ((2 * (A'.card + B'.card) : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ (((A.card + B.card) * (A.card + B.card) : ℕ) : ℕ∞) := by exact_mod_cast hnat
      _ = ((A.card + B.card : ℕ) : ℕ∞) * ((A.card + B.card : ℕ) : ℕ∞) := by push_cast; rfl
      _ = mUnit G * mUnit G := by rw [hcard]

end Strojnowski

end Kappa
