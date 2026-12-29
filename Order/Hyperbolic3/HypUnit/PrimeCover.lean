/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.HypUnit.Statement

import Collision.Units
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group

/-!
# Prime-Index Cover Cauchy–Davenport Unit Law (Theorem 8)

This module proves `HypUnit.Proved.primeCover_unitSupport_cauchyDavenport`: for any prime `p`
and any group homomorphism `π : G →* Multiplicative (ZMod p)` whose kernel satisfies
`UniqueProds π.ker`, every nontrivial unit `u` in `MonoidAlgebra R G` (over a nontrivial semiring
`R` without zero divisors) satisfies `2 ≤ s`, `2 ≤ t`, `2 * min p (s + t - 1) - 1 ≤ s * t`,
2-coset saturation (`s = 2 → t = p` and `t = 2 → s = p`), and singleton identity fibres at sharp
equality.
-/

@[expose] public section

namespace HypUnit.Proved

open Finset MonoidAlgebra
open scoped Pointwise

private lemma uniqueMul_eq_one_of_unit
    {R G : Type*} [Semiring R] [NoZeroDivisors R] [Group G]
    (u : (MonoidAlgebra R G)ˣ) {a b : G}
    (ha : a ∈ (u : MonoidAlgebra R G).coeff.support)
    (hb : b ∈ ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support)
    (huniq : UniqueMul (u : MonoidAlgebra R G).coeff.support
      ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support a b) :
    a * b = 1 := by
  let α : MonoidAlgebra R G := u
  let β : MonoidAlgebra R G := (u⁻¹ : (MonoidAlgebra R G)ˣ)
  have hcoeff : (α * β).coeff (a * b) = α.coeff a * β.coeff b :=
    coeff_mul_mul_of_uniqueMul huniq
  have hnz : (α * β).coeff (a * b) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
  have h1 : α * β = 1 := u.mul_inv
  rw [h1, one_def, coeff_single] at hnz
  by_contra hne
  simp [Ne.symm hne] at hnz

private lemma uniqueMul_coset_lift
    {G Q : Type*} [Group G] [Group Q] [DecidableEq Q]
    (π : G →* Q) [UniqueProds π.ker]
    (A B : Finset G) {q₁ q₂ : Q}
    (hq₁ : q₁ ∈ A.image π) (hq₂ : q₂ ∈ B.image π)
    (huniqQ : UniqueMul (A.image π) (B.image π) q₁ q₂)
    (hforced : ∀ a ∈ A, ∀ b ∈ B, UniqueMul A B a b → a * b = 1) :
    q₁ * q₂ = 1 ∧
      (A.filter fun a => π a = q₁).card = 1 ∧
      (B.filter fun b => π b = q₂).card = 1 := by
  classical
  let Aq := A.filter fun a => π a = q₁
  let Bq := B.filter fun b => π b = q₂
  have hAq_ne : Aq.Nonempty := by
    obtain ⟨a₀, ha₀, hπa₀⟩ := mem_image.mp hq₁
    exact ⟨a₀, mem_filter.mpr ⟨ha₀, hπa₀⟩⟩
  have hBq_ne : Bq.Nonempty := by
    obtain ⟨b₀, hb₀, hπb₀⟩ := mem_image.mp hq₂
    exact ⟨b₀, mem_filter.mpr ⟨hb₀, hπb₀⟩⟩
  obtain ⟨a₀, ha₀⟩ := hAq_ne
  obtain ⟨b₀, hb₀⟩ := hBq_ne
  have hπa₀ : π a₀ = q₁ := (mem_filter.mp ha₀).2
  have hπb₀ : π b₀ = q₂ := (mem_filter.mp hb₀).2
  -- Shift the two coset fibres into `π.ker`.
  let toK₁ : ∀ a ∈ Aq, π.ker := fun a ha =>
    ⟨a₀⁻¹ * a, by simp [MonoidHom.mem_ker, (mem_filter.mp ha).2, hπa₀]⟩
  let toK₂ : ∀ b ∈ Bq, π.ker := fun b hb =>
    ⟨b * b₀⁻¹, by simp [MonoidHom.mem_ker, (mem_filter.mp hb).2, hπb₀]⟩
  let K₁ : Finset π.ker := Aq.attach.image fun x => toK₁ x.1 x.2
  let K₂ : Finset π.ker := Bq.attach.image fun y => toK₂ y.1 y.2
  have hK₁_card : K₁.card = Aq.card := by
    rw [card_image_of_injective]
    · exact card_attach
    · intro x y hxy
      apply Subtype.ext
      have hval : a₀⁻¹ * x.1 = a₀⁻¹ * y.1 := congrArg Subtype.val hxy
      exact mul_left_cancel hval
  have hK₂_card : K₂.card = Bq.card := by
    rw [card_image_of_injective]
    · exact card_attach
    · intro x y hxy
      apply Subtype.ext
      have hval : x.1 * b₀⁻¹ = y.1 * b₀⁻¹ := congrArg Subtype.val hxy
      exact mul_right_cancel hval
  have hK₁_mem : ∀ k : π.ker, k ∈ K₁ ↔ a₀ * (k : G) ∈ Aq := by
    intro k
    constructor
    · intro hk
      obtain ⟨⟨a, ha⟩, _, rfl⟩ := mem_image.mp hk
      simpa [toK₁] using ha
    · intro ha
      exact mem_image.mpr ⟨⟨a₀ * k, ha⟩, mem_attach _ _, by ext; simp [toK₁]⟩
  have hK₂_mem : ∀ k : π.ker, k ∈ K₂ ↔ (k : G) * b₀ ∈ Bq := by
    intro k
    constructor
    · intro hk
      obtain ⟨⟨b, hb⟩, _, rfl⟩ := mem_image.mp hk
      simpa [toK₂] using hb
    · intro hb
      exact mem_image.mpr ⟨⟨k * b₀, hb⟩, mem_attach _ _, by ext; simp [toK₂]⟩
  -- Any unique product in `K₁ * K₂` lifts to a unique product in `A * B`.
  have hlift : ∀ k₁ ∈ K₁, ∀ k₂ ∈ K₂, UniqueMul K₁ K₂ k₁ k₂ →
      UniqueMul A B (a₀ * (k₁ : G)) ((k₂ : G) * b₀) := by
    intro k₁ hk₁ k₂ hk₂ huK a' b' ha' hb' heq
    have hπeq : π a' * π b' = q₁ * q₂ := by
      have hk₁' : π (k₁ : G) = 1 := MonoidHom.mem_ker.mp k₁.2
      have hk₂' : π (k₂ : G) = 1 := MonoidHom.mem_ker.mp k₂.2
      calc π a' * π b' = π (a' * b') := (map_mul π a' b').symm
        _ = π (a₀ * (k₁ : G) * ((k₂ : G) * b₀)) := congrArg π heq
        _ = q₁ * q₂ := by simp [hπa₀, hπb₀, hk₁', hk₂']
    have hπpair := huniqQ (mem_image_of_mem π ha') (mem_image_of_mem π hb') hπeq
    have ha'q : a' ∈ Aq := mem_filter.mpr ⟨ha', hπpair.1⟩
    have hb'q : b' ∈ Bq := mem_filter.mpr ⟨hb', hπpair.2⟩
    let k₁' : π.ker := toK₁ a' ha'q
    let k₂' : π.ker := toK₂ b' hb'q
    have hk₁' : k₁' ∈ K₁ := mem_image.mpr ⟨⟨a', ha'q⟩, mem_attach _ _, rfl⟩
    have hk₂' : k₂' ∈ K₂ := mem_image.mpr ⟨⟨b', hb'q⟩, mem_attach _ _, rfl⟩
    have hprod_ker : k₁' * k₂' = k₁ * k₂ := by
      apply Subtype.ext
      change (a₀⁻¹ * a') * (b' * b₀⁻¹) = (k₁ : G) * (k₂ : G)
      calc (a₀⁻¹ * a') * (b' * b₀⁻¹)
          = a₀⁻¹ * (a' * b') * b₀⁻¹ := by group
        _ = a₀⁻¹ * (a₀ * (k₁ : G) * ((k₂ : G) * b₀)) * b₀⁻¹ := by rw [heq]
        _ = (k₁ : G) * (k₂ : G) := by group
    have hkeq := huK hk₁' hk₂' hprod_ker
    have h1 : a' = a₀ * (k₁ : G) := by
      have hv : a₀⁻¹ * a' = (k₁ : G) := congrArg Subtype.val hkeq.1
      calc a' = a₀ * (a₀⁻¹ * a') := by group
        _ = a₀ * (k₁ : G) := by rw [hv]
    have h2 : b' = (k₂ : G) * b₀ := by
      have hv : b' * b₀⁻¹ = (k₂ : G) := congrArg Subtype.val hkeq.2
      calc b' = (b' * b₀⁻¹) * b₀ := by group
        _ = (k₂ : G) * b₀ := by rw [hv]
    exact ⟨h1, h2⟩
  have hK₁_ne : K₁.Nonempty := by rw [← card_pos, hK₁_card]; exact card_pos.mpr ⟨a₀, ha₀⟩
  have hK₂_ne : K₂.Nonempty := by rw [← card_pos, hK₂_card]; exact card_pos.mpr ⟨b₀, hb₀⟩
  -- Existence of one unique product in `K₁ * K₂` forces `q₁ * q₂ = 1`.
  obtain ⟨k₁, hk₁, k₂, hk₂, huK⟩ := UniqueProds.uniqueMul_of_nonempty hK₁_ne hK₂_ne
  have ha1 : a₀ * (k₁ : G) ∈ A := (mem_filter.mp ((hK₁_mem k₁).mp hk₁)).1
  have hb1 : (k₂ : G) * b₀ ∈ B := (mem_filter.mp ((hK₂_mem k₂).mp hk₂)).1
  have hprod1 : a₀ * (k₁ : G) * ((k₂ : G) * b₀) = 1 :=
    hforced _ ha1 _ hb1 (hlift k₁ hk₁ k₂ hk₂ huK)
  have hq12 : q₁ * q₂ = 1 := by
    have hk₁' : π (k₁ : G) = 1 := MonoidHom.mem_ker.mp k₁.2
    have hk₂' : π (k₂ : G) = 1 := MonoidHom.mem_ker.mp k₂.2
    have hπ1 := congrArg π hprod1
    simpa [hπa₀, hπb₀, hk₁', hk₂'] using hπ1
  -- `TwoUniqueProds π.ker` rules out `K₁.card * K₂.card > 1`, forcing singleton fibres.
  have hcard_le : K₁.card * K₂.card ≤ 1 := by
    by_contra hgt
    have hbig : 1 < K₁.card * K₂.card := Nat.lt_of_not_ge hgt
    have h2 : TwoUniqueProds π.ker := UniqueProds.toTwoUniqueProds_of_group
    obtain ⟨p₁, hp₁, p₂, hp₂, hpne, hu₁, hu₂⟩ := h2.uniqueMul_of_one_lt_card hbig
    obtain ⟨hp₁1, hp₁2⟩ := mem_product.mp hp₁
    obtain ⟨hp₂1, hp₂2⟩ := mem_product.mp hp₂
    have ha₁ : a₀ * (p₁.1 : G) ∈ A := (mem_filter.mp ((hK₁_mem p₁.1).mp hp₁1)).1
    have hb₁ : (p₁.2 : G) * b₀ ∈ B := (mem_filter.mp ((hK₂_mem p₁.2).mp hp₁2)).1
    have ha₂ : a₀ * (p₂.1 : G) ∈ A := (mem_filter.mp ((hK₁_mem p₂.1).mp hp₂1)).1
    have hb₂ : (p₂.2 : G) * b₀ ∈ B := (mem_filter.mp ((hK₂_mem p₂.2).mp hp₂2)).1
    have huAB₁ := hlift p₁.1 hp₁1 p₁.2 hp₁2 hu₁
    have huAB₂ := hlift p₂.1 hp₂1 p₂.2 hp₂2 hu₂
    have heq₁ : a₀ * (p₁.1 : G) * ((p₁.2 : G) * b₀) = 1 := hforced _ ha₁ _ hb₁ huAB₁
    have heq₂ : a₀ * (p₂.1 : G) * ((p₂.2 : G) * b₀) = 1 := hforced _ ha₂ _ hb₂ huAB₂
    have hpair := huAB₁ ha₂ hb₂ (heq₂.trans heq₁.symm)
    have h1 : p₂.1 = p₁.1 := Subtype.ext (mul_left_cancel hpair.1)
    have h2 : p₂.2 = p₁.2 := Subtype.ext (mul_right_cancel hpair.2)
    exact hpne (Prod.ext h1.symm h2.symm)
  have hK₁_pos : 0 < K₁.card := card_pos.mpr hK₁_ne
  have hK₂_pos : 0 < K₂.card := card_pos.mpr hK₂_ne
  have hK₁_eq1 : K₁.card = 1 :=
    Nat.eq_one_of_mul_eq_one_right
      (le_antisymm hcard_le (Nat.mul_pos hK₁_pos hK₂_pos))
  have hK₂_eq1 : K₂.card = 1 :=
    Nat.eq_one_of_mul_eq_one_left
      (le_antisymm hcard_le (Nat.mul_pos hK₁_pos hK₂_pos))
  exact ⟨hq12, hK₁_card ▸ hK₁_eq1, hK₂_card ▸ hK₂_eq1⟩

private lemma cauchyDavenport_multiplicative_zmod (p : ℕ) [Fact p.Prime]
    {S T : Finset (Multiplicative (ZMod p))} (hS : S.Nonempty) (hT : T.Nonempty) :
    min p (S.card + T.card - 1) ≤ (S * T).card := by
  let S' : Finset (ZMod p) := S.image Multiplicative.toAdd
  let T' : Finset (ZMod p) := T.image Multiplicative.toAdd
  have hS_card : S'.card = S.card := card_image_of_injective S Multiplicative.toAdd.injective
  have hT_card : T'.card = T.card := card_image_of_injective T Multiplicative.toAdd.injective
  have hST_eq : (S * T).image Multiplicative.toAdd = S' + T' := by
    ext x
    simp only [S', T', mem_image, mem_mul, mem_add]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨Multiplicative.toAdd a, ⟨a, ha, rfl⟩, Multiplicative.toAdd b, ⟨b, hb, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, rfl⟩
  have hST_card : (S' + T').card = (S * T).card := by
    rw [← hST_eq]
    exact card_image_of_injective (S * T) Multiplicative.toAdd.injective
  have hcd := ZMod.cauchy_davenport (Fact.out : p.Prime)
    (hS.image Multiplicative.toAdd) (hT.image Multiplicative.toAdd)
  change min p (S'.card + T'.card - 1) ≤ (S' + T').card at hcd
  rwa [hS_card, hT_card, hST_card] at hcd

/-- **Theorem 8 (Proved): Unit-support Cauchy–Davenport law on prime-index `UniqueProds` covers.**
-/
theorem primeCover_unitSupport_cauchyDavenport
    {R G : Type*} [Semiring R] [Nontrivial R] [NoZeroDivisors R]
    [Group G]
    (p : ℕ) [Fact p.Prime]
    (π : G →* Multiplicative (ZMod p)) [UniqueProds π.ker]
    (u : (MonoidAlgebra R G)ˣ)
    (hnontriv : 2 ≤ (u : MonoidAlgebra R G).coeff.support.card) :
    let A := (u : MonoidAlgebra R G).coeff.support
    let B := ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support
    let s := (A.image π).card
    let t := (B.image π).card
    2 ≤ s ∧ 2 ≤ t ∧
      2 * min p (s + t - 1) - 1 ≤ s * t ∧
      (s = 2 → t = p) ∧ (t = 2 → s = p) ∧
      (2 * min p (s + t - 1) - 1 = s * t →
        ∃ q₁ ∈ A.image π, ∃ q₂ ∈ B.image π, q₁ * q₂ = 1 ∧
          (A.filter fun a => π a = q₁).card = 1 ∧
          (B.filter fun b => π b = q₂).card = 1) := by
  classical
  dsimp only
  set A := (u : MonoidAlgebra R G).coeff.support
  set B := ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support
  set S := A.image π
  set T := B.image π
  set s := S.card
  set t := T.card
  have hA_ne : A.Nonempty := card_pos.mp (by omega)
  have hB_ne : B.Nonempty := by
    have hne0 : ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G) ≠ 0 :=
      (u⁻¹ : (MonoidAlgebra R G)ˣ).ne_zero
    exact Finsupp.support_nonempty_iff.mpr fun h0 =>
      hne0 (coeff_injective (h0.trans coeff_zero.symm))
  have hS_ne : S.Nonempty := hA_ne.image π
  have hT_ne : T.Nonempty := hB_ne.image π
  have hforced : ∀ a ∈ A, ∀ b ∈ B, UniqueMul A B a b → a * b = 1 :=
    fun _ ha _ hb huniq => uniqueMul_eq_one_of_unit u ha hb huniq
  have hlift : ∀ q₁ ∈ S, ∀ q₂ ∈ T, UniqueMul S T q₁ q₂ →
      q₁ * q₂ = 1 ∧
        (A.filter fun a => π a = q₁).card = 1 ∧
        (B.filter fun b => π b = q₂).card = 1 :=
    fun _ hq₁ _ hq₂ huQ => uniqueMul_coset_lift π A B hq₁ hq₂ huQ hforced
  -- 1. `2 ≤ s`.
  have hs2 : 2 ≤ s := by
    by_contra hlt
    have hs1 : s = 1 := by
      have hpos : 0 < s := card_pos.mpr hS_ne
      omega
    obtain ⟨q₁, hSq₁⟩ := card_eq_one.mp hs1
    obtain ⟨q₂, hq₂⟩ := hT_ne
    have hq₁ : q₁ ∈ S := by rw [hSq₁]; exact mem_singleton_self q₁
    have huQ : UniqueMul S T q₁ q₂ := by
      intro x y hx _ hxy
      have hx1 : x = q₁ := mem_singleton.mp (hSq₁ ▸ hx)
      subst hx1
      exact ⟨rfl, mul_left_cancel hxy⟩
    have hcard1 := (hlift q₁ hq₁ q₂ hq₂ huQ).2.1
    have hfilt_eq : (A.filter fun a => π a = q₁) = A := by
      ext a
      simp only [mem_filter, and_iff_left_iff_imp]
      intro ha
      exact mem_singleton.mp (hSq₁ ▸ mem_image_of_mem π ha)
    rw [hfilt_eq] at hcard1
    omega
  -- 2. `2 ≤ t`.
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have ht1 : t = 1 := by
      have hpos : 0 < t := card_pos.mpr hT_ne
      omega
    obtain ⟨q₂, hTq₂⟩ := card_eq_one.mp ht1
    have hq₂ : q₂ ∈ T := by rw [hTq₂]; exact mem_singleton_self q₂
    obtain ⟨q₁, hq₁, q₁', hq₁', hne⟩ := one_lt_card.mp (by omega : 1 < S.card)
    have hu1 : UniqueMul S T q₁ q₂ := by
      intro x y _ hy hxy
      have hy2 : y = q₂ := mem_singleton.mp (hTq₂ ▸ hy)
      subst hy2
      exact ⟨mul_right_cancel hxy, rfl⟩
    have hu2 : UniqueMul S T q₁' q₂ := by
      intro x y _ hy hxy
      have hy2 : y = q₂ := mem_singleton.mp (hTq₂ ▸ hy)
      subst hy2
      exact ⟨mul_right_cancel hxy, rfl⟩
    have h1 := (hlift q₁ hq₁ q₂ hq₂ hu1).1
    have h2 := (hlift q₁' hq₁' q₂ hq₂ hu2).1
    exact hne (mul_right_cancel (h1.trans h2.symm))
  -- 3. Fibre counting over `S * T` + Cauchy–Davenport.
  let fib : Multiplicative (ZMod p) → Finset (Multiplicative (ZMod p) × Multiplicative (ZMod p)) :=
    fun q => (S ×ˢ T).filter fun xy => xy.1 * xy.2 = q
  have hsum_st : ∑ q ∈ S * T, (fib q).card = s * t := by
    have hpart := Finset.card_eq_sum_card_fiberwise (s := S ×ˢ T) (t := S * T)
      (f := fun xy => xy.1 * xy.2) (fun xy hxy => by
        obtain ⟨hx, hy⟩ := mem_product.mp hxy
        exact mul_mem_mul hx hy)
    rw [card_product] at hpart
    exact hpart.symm
  have hfib_pos : ∀ q ∈ S * T, 1 ≤ (fib q).card := by
    intro q hq
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hq
    exact card_pos.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, rfl⟩⟩
  have hfib_eq_one_imp : ∀ q ∈ S * T, (fib q).card = 1 →
      q = 1 ∧ ∃ q₁ ∈ S, ∃ q₂ ∈ T, q₁ * q₂ = 1 ∧
        (A.filter fun a => π a = q₁).card = 1 ∧
        (B.filter fun b => π b = q₂).card = 1 := by
    intro q _ hcard
    obtain ⟨⟨q₁, q₂⟩, hpair⟩ := card_eq_one.mp hcard
    have hmem : (q₁, q₂) ∈ fib q := by rw [hpair]; exact mem_singleton_self _
    obtain ⟨hprod, hmul⟩ := mem_filter.mp hmem
    obtain ⟨hq₁, hq₂⟩ := mem_product.mp hprod
    have huQ : UniqueMul S T q₁ q₂ := by
      intro x y hx hy hxy
      have hmem' : (x, y) ∈ fib q :=
        mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hxy.trans hmul⟩
      rw [hpair, mem_singleton] at hmem'
      exact Prod.mk.inj hmem'
    have hres := hlift q₁ hq₁ q₂ hq₂ huQ
    exact ⟨hmul.symm.trans hres.1, q₁, hq₁, q₂, hq₂, hres⟩
  have hfib_ge2 : ∀ q ∈ S * T, q ≠ 1 → 2 ≤ (fib q).card := by
    intro q hq hne1
    have h1 := hfib_pos q hq
    by_contra hlt
    have hcard1 : (fib q).card = 1 := by omega
    exact hne1 (hfib_eq_one_imp q hq hcard1).1
  have hcd : min p (s + t - 1) ≤ (S * T).card :=
    cauchyDavenport_multiplicative_zmod p hS_ne hT_ne
  have hp_pos : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hmin_pos : 1 ≤ min p (s + t - 1) := by omega
  have hST_pos : 1 ≤ (S * T).card := le_trans hmin_pos hcd
  have hbound_ST : 2 * (S * T).card - 1 ≤ s * t := by
    by_cases h1mem : (1 : Multiplicative (ZMod p)) ∈ S * T
    · have herase : ∑ q ∈ (S * T).erase 1, (fib q).card ≥ 2 * ((S * T).erase 1).card := by
        calc ∑ q ∈ (S * T).erase 1, (fib q).card
            ≥ ∑ _q ∈ (S * T).erase 1, 2 :=
              Finset.sum_le_sum fun q hq =>
                hfib_ge2 q (mem_of_mem_erase hq) (ne_of_mem_erase hq)
          _ = 2 * ((S * T).erase 1).card := by simp [mul_comm]
      have hsplit : (fib 1).card + ∑ q ∈ (S * T).erase 1, (fib q).card = s * t := by
        rw [Finset.add_sum_erase (S * T) (fun q => (fib q).card) h1mem, hsum_st]
      have hcard_erase : ((S * T).erase 1).card = (S * T).card - 1 := card_erase_of_mem h1mem
      have hf1 := hfib_pos 1 h1mem
      omega
    · have hall2 : ∑ q ∈ S * T, (fib q).card ≥ 2 * (S * T).card := by
        calc ∑ q ∈ S * T, (fib q).card
            ≥ ∑ _q ∈ S * T, 2 :=
              Finset.sum_le_sum fun q hq =>
                hfib_ge2 q hq (fun h => h1mem (h ▸ hq))
          _ = 2 * (S * T).card := by simp [mul_comm]
      omega
  have hmain : 2 * min p (s + t - 1) - 1 ≤ s * t := by omega
  -- 4. 2-coset saturation (`s = 2 → t = p` and `t = 2 → s = p`).
  have hs_le_p : s ≤ p := by
    calc s = (S.image Multiplicative.toAdd).card :=
          (card_image_of_injective S Multiplicative.toAdd.injective).symm
      _ ≤ Fintype.card (ZMod p) := card_le_univ _
      _ = p := ZMod.card p
  have ht_le_p : t ≤ p := by
    calc t = (T.image Multiplicative.toAdd).card :=
          (card_image_of_injective T Multiplicative.toAdd.injective).symm
      _ ≤ Fintype.card (ZMod p) := card_le_univ _
      _ = p := ZMod.card p
  have hs_sat : s = 2 → t = p := by
    intro hs
    rw [hs] at hmain
    omega
  have ht_sat : t = 2 → s = p := by
    intro ht
    rw [ht] at hmain
    omega
  -- 5. Sharp equality forces a unique identity coset pair with singleton fibres.
  have hsharp : 2 * min p (s + t - 1) - 1 = s * t →
      ∃ q₁ ∈ S, ∃ q₂ ∈ T, q₁ * q₂ = 1 ∧
        (A.filter fun a => π a = q₁).card = 1 ∧
        (B.filter fun b => π b = q₂).card = 1 := by
    intro heq
    have h1mem : (1 : Multiplicative (ZMod p)) ∈ S * T := by
      by_contra h1not
      have hall2 : ∑ q ∈ S * T, (fib q).card ≥ 2 * (S * T).card := by
        calc ∑ q ∈ S * T, (fib q).card
            ≥ ∑ _q ∈ S * T, 2 :=
              Finset.sum_le_sum fun q hq =>
                hfib_ge2 q hq (fun h => h1not (h ▸ hq))
          _ = 2 * (S * T).card := by simp [mul_comm]
      omega
    have herase : ∑ q ∈ (S * T).erase 1, (fib q).card ≥ 2 * ((S * T).erase 1).card := by
      calc ∑ q ∈ (S * T).erase 1, (fib q).card
          ≥ ∑ _q ∈ (S * T).erase 1, 2 :=
            Finset.sum_le_sum fun q hq =>
              hfib_ge2 q (mem_of_mem_erase hq) (ne_of_mem_erase hq)
        _ = 2 * ((S * T).erase 1).card := by simp [mul_comm]
    have hsplit : (fib 1).card + ∑ q ∈ (S * T).erase 1, (fib q).card = s * t := by
      rw [Finset.add_sum_erase (S * T) (fun q => (fib q).card) h1mem, hsum_st]
    have hcard_erase : ((S * T).erase 1).card = (S * T).card - 1 := card_erase_of_mem h1mem
    have hf1 := hfib_pos 1 h1mem
    have hf1_eq1 : (fib 1).card = 1 := by omega
    exact (hfib_eq_one_imp 1 h1mem hf1_eq1).2
  exact ⟨hs2, ht2, hmain, hs_sat, ht_sat, hsharp⟩

end HypUnit.Proved
