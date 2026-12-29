/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.HypUnit.Statement

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Double-Fibre Multiplicative Syzygies and Homomorphic Translate Exclusion (Theorems 5–7, 11)

This module proves:
* `HypUnit.Proved.doubleFibre_divisible_oddCycle_forces_root_neg_one` (Theorem 5),
* `HypUnit.Proved.doubleFibre_oddCycle_no_unit_charNeTwo` (Theorem 6),
* `HypUnit.Proved.doubleFibre_leftOnly_forces_root_neg_one` (Theorem 7),
* `HypUnit.Proved.no_twoSided_unit_translate_of_hom_rightLeft_unique` (Theorem 11).
-/

@[expose] public section

namespace HypUnit.Proved

open Finset MonoidAlgebra

/-! ### Double-fibre multiplicative syzygy engine -/

private lemma coeff_mul_of_doubleFibre
    {K G : Type*} [Semiring K] [Group G]
    (u v : MonoidAlgebra K G) {a₁ a₂ b₁ b₂ : G}
    (ha₁ : a₁ ∈ u.coeff.support) (ha₂ : a₂ ∈ u.coeff.support)
    (hb₁ : b₁ ∈ v.coeff.support) (hb₂ : b₂ ∈ v.coeff.support)
    (hne : (a₁, b₁) ≠ (a₂, b₂))
    (heq : a₁ * b₁ = a₂ * b₂)
    (honly : ∀ a ∈ u.coeff.support, ∀ b ∈ v.coeff.support,
      a * b = a₁ * b₁ → (a, b) = (a₁, b₁) ∨ (a, b) = (a₂, b₂)) :
    (u * v).coeff (a₁ * b₁) = u.coeff a₁ * v.coeff b₁ + u.coeff a₂ * v.coeff b₂ := by
  classical
  rw [MonoidAlgebra.coeff_mul]
  let S : Finset (G × G) :=
    (u.coeff.support ×ˢ v.coeff.support).filter fun p => p.1 * p.2 = a₁ * b₁
  have hsum : (∑ x ∈ u.coeff.support, ∑ y ∈ v.coeff.support,
      if x * y = a₁ * b₁ then u.coeff x * v.coeff y else 0) =
      ∑ p ∈ S, u.coeff p.1 * v.coeff p.2 := by
    rw [← Finset.sum_product']
    simp [S, Finset.sum_filter]
  have hSeq : S = {(a₁, b₁), (a₂, b₂)} := by
    ext ⟨a, b⟩
    simp only [S, mem_filter, mem_product, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab⟩
      exact honly a ha b hb hab
    · rintro (h | h)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨⟨ha₁, hb₁⟩, rfl⟩
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨⟨ha₂, hb₂⟩, heq.symm⟩
  change (∑ x ∈ u.coeff.support, ∑ y ∈ v.coeff.support,
      if x * y = a₁ * b₁ then u.coeff x * v.coeff y else 0) = _
  rw [hsum, hSeq, Finset.sum_pair hne]

private lemma edge_ratio_eq_neg_one
    {K G : Type*} [Field K] [Group G]
    (u v : MonoidAlgebra K G) (e : DoubleFibreEdge G)
    (hvalid : e.ValidAt u.coeff.support v.coeff.support)
    (hzero : if !e.side then (u * v).coeff e.prod = 0 else (v * u).coeff e.prod = 0) :
    u.coeff e.a₁ * (u.coeff e.a₂)⁻¹ * (v.coeff e.b₁ * (v.coeff e.b₂)⁻¹) = -1 := by
  rcases hvalid with ⟨ha₁, ha₂, hb₁, hb₂, hne, hside⟩
  have hua₂ : u.coeff e.a₂ ≠ 0 := Finsupp.mem_support_iff.mp ha₂
  have hvb₂ : v.coeff e.b₂ ≠ 0 := Finsupp.mem_support_iff.mp hb₂
  have hsum0 : u.coeff e.a₁ * v.coeff e.b₁ + u.coeff e.a₂ * v.coeff e.b₂ = 0 := by
    cases hs : e.side
    · simp only [hs, Bool.not_false, ↓reduceIte, DoubleFibreEdge.prod] at hside hzero
      rw [coeff_mul_of_doubleFibre u v ha₁ ha₂ hb₁ hb₂ hne hside.1 hside.2] at hzero
      exact hzero
    · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        DoubleFibreEdge.prod] at hside hzero
      have hne' : (e.b₁, e.a₁) ≠ (e.b₂, e.a₂) := fun h => by
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact hne (Prod.ext h2 h1)
      have honly' : ∀ b ∈ v.coeff.support, ∀ a ∈ u.coeff.support,
          b * a = e.b₁ * e.a₁ → (b, a) = (e.b₁, e.a₁) ∨ (b, a) = (e.b₂, e.a₂) := by
        intro b hb a ha hba
        rcases hside.2 a ha b hb hba with h | h
        · left; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
        · right; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
      rw [coeff_mul_of_doubleFibre v u hb₁ hb₂ ha₁ ha₂ hne' hside.1 honly'] at hzero
      linear_combination hzero
  have hprod_ne : u.coeff e.a₂ * v.coeff e.b₂ ≠ 0 := mul_ne_zero hua₂ hvb₂
  have hmul : u.coeff e.a₁ * v.coeff e.b₁ = -(u.coeff e.a₂ * v.coeff e.b₂) :=
    eq_neg_of_add_eq_zero_left hsum0
  calc u.coeff e.a₁ * (u.coeff e.a₂)⁻¹ * (v.coeff e.b₁ * (v.coeff e.b₂)⁻¹)
      = (u.coeff e.a₁ * v.coeff e.b₁) * (u.coeff e.a₂ * v.coeff e.b₂)⁻¹ := by
        rw [mul_inv_rev]; ring
    _ = -(u.coeff e.a₂ * v.coeff e.b₂) * (u.coeff e.a₂ * v.coeff e.b₂)⁻¹ := by rw [hmul]
    _ = -1 := by rw [neg_mul, mul_inv_cancel₀ hprod_ne]

private lemma prod_zpow_doubleFibre
    {K G : Type*} [Field K] [DecidableEq G]
    (u v : MonoidAlgebra K G) (edges : List (DoubleFibreEdge G × ℤ))
    (hmem : ∀ p ∈ edges, p.1.a₁ ∈ u.coeff.support ∧ p.1.a₂ ∈ u.coeff.support ∧
      p.1.b₁ ∈ v.coeff.support ∧ p.1.b₂ ∈ v.coeff.support)
    (hratio : ∀ p ∈ edges,
      u.coeff p.1.a₁ * (u.coeff p.1.a₂)⁻¹ * (v.coeff p.1.b₁ * (v.coeff p.1.b₂)⁻¹) = -1) :
    (∏ a ∈ u.coeff.support, (u.coeff a) ^ (doubleFibreDegA edges a)) *
      (∏ b ∈ v.coeff.support, (v.coeff b) ^ (doubleFibreDegB edges b)) =
      (-1 : K) ^ (doubleFibreWeightSum edges) := by
  induction edges with
  | nil =>
    simp [doubleFibreDegA, doubleFibreDegB, doubleFibreWeightSum]
  | cons p rest ih =>
    have hmem_p := hmem p (List.mem_cons_self ..)
    have hratio_p := hratio p (List.mem_cons_self ..)
    have hih := ih (fun q hq => hmem q (List.mem_cons_of_mem p hq))
      (fun q hq => hratio q (List.mem_cons_of_mem p hq))
    have hdegA_cons : ∀ a ∈ u.coeff.support,
        (u.coeff a) ^ (doubleFibreDegA (p :: rest) a) =
        (u.coeff a) ^ ((if p.1.a₁ = a then p.2 else 0) - (if p.1.a₂ = a then p.2 else 0)) *
          (u.coeff a) ^ (doubleFibreDegA rest a) := by
      intro a ha
      have hne0 : u.coeff a ≠ 0 := Finsupp.mem_support_iff.mp ha
      simp only [doubleFibreDegA, List.map_cons, List.sum_cons]
      exact zpow_add₀ hne0 _ _
    have hdegB_cons : ∀ b ∈ v.coeff.support,
        (v.coeff b) ^ (doubleFibreDegB (p :: rest) b) =
        (v.coeff b) ^ ((if p.1.b₁ = b then p.2 else 0) - (if p.1.b₂ = b then p.2 else 0)) *
          (v.coeff b) ^ (doubleFibreDegB rest b) := by
      intro b hb
      have hne0 : v.coeff b ≠ 0 := Finsupp.mem_support_iff.mp hb
      simp only [doubleFibreDegB, List.map_cons, List.sum_cons]
      exact zpow_add₀ hne0 _ _
    have hprodA_step :
        (∏ a ∈ u.coeff.support,
          (u.coeff a) ^ ((if p.1.a₁ = a then p.2 else 0) - (if p.1.a₂ = a then p.2 else 0))) =
        (u.coeff p.1.a₁ * (u.coeff p.1.a₂)⁻¹) ^ p.2 := by
      have hsplit : ∀ a ∈ u.coeff.support,
          (u.coeff a) ^ ((if p.1.a₁ = a then p.2 else 0) - (if p.1.a₂ = a then p.2 else 0)) =
          (u.coeff a) ^ (if p.1.a₁ = a then p.2 else 0) *
            ((u.coeff a) ^ (if p.1.a₂ = a then p.2 else 0))⁻¹ := by
        intro a ha
        rw [zpow_sub₀ (Finsupp.mem_support_iff.mp ha), div_eq_mul_inv]
      rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      have h1 : (∏ a ∈ u.coeff.support, (u.coeff a) ^ (if p.1.a₁ = a then p.2 else 0)) =
          (u.coeff p.1.a₁) ^ p.2 := by
        rw [Finset.prod_eq_single p.1.a₁]
        · simp
        · intro a _ hne; simp [Ne.symm hne]
        · intro hnot; exact (hnot hmem_p.1).elim
      have h2 : (∏ a ∈ u.coeff.support, (u.coeff a) ^ (if p.1.a₂ = a then p.2 else 0)) =
          (u.coeff p.1.a₂) ^ p.2 := by
        rw [Finset.prod_eq_single p.1.a₂]
        · simp
        · intro a _ hne; simp [Ne.symm hne]
        · intro hnot; exact (hnot hmem_p.2.1).elim
      rw [h1, h2, mul_zpow, inv_zpow]
    have hprodB_step :
        (∏ b ∈ v.coeff.support,
          (v.coeff b) ^ ((if p.1.b₁ = b then p.2 else 0) - (if p.1.b₂ = b then p.2 else 0))) =
        (v.coeff p.1.b₁ * (v.coeff p.1.b₂)⁻¹) ^ p.2 := by
      have hsplit : ∀ b ∈ v.coeff.support,
          (v.coeff b) ^ ((if p.1.b₁ = b then p.2 else 0) - (if p.1.b₂ = b then p.2 else 0)) =
          (v.coeff b) ^ (if p.1.b₁ = b then p.2 else 0) *
            ((v.coeff b) ^ (if p.1.b₂ = b then p.2 else 0))⁻¹ := by
        intro b hb
        rw [zpow_sub₀ (Finsupp.mem_support_iff.mp hb), div_eq_mul_inv]
      rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      have h1 : (∏ b ∈ v.coeff.support, (v.coeff b) ^ (if p.1.b₁ = b then p.2 else 0)) =
          (v.coeff p.1.b₁) ^ p.2 := by
        rw [Finset.prod_eq_single p.1.b₁]
        · simp
        · intro b _ hne; simp [Ne.symm hne]
        · intro hnot; exact (hnot hmem_p.2.2.1).elim
      have h2 : (∏ b ∈ v.coeff.support, (v.coeff b) ^ (if p.1.b₂ = b then p.2 else 0)) =
          (v.coeff p.1.b₂) ^ p.2 := by
        rw [Finset.prod_eq_single p.1.b₂]
        · simp
        · intro b _ hne; simp [Ne.symm hne]
        · intro hnot; exact (hnot hmem_p.2.2.2).elim
      rw [h1, h2, mul_zpow, inv_zpow]
    rw [Finset.prod_congr rfl hdegA_cons, Finset.prod_mul_distrib, hprodA_step,
      Finset.prod_congr rfl hdegB_cons, Finset.prod_mul_distrib, hprodB_step]
    have hrearr :
        ((u.coeff p.1.a₁ * (u.coeff p.1.a₂)⁻¹) ^ p.2 *
          ∏ a ∈ u.coeff.support, (u.coeff a) ^ doubleFibreDegA rest a) *
        ((v.coeff p.1.b₁ * (v.coeff p.1.b₂)⁻¹) ^ p.2 *
          ∏ b ∈ v.coeff.support, (v.coeff b) ^ doubleFibreDegB rest b) =
        ((u.coeff p.1.a₁ * (u.coeff p.1.a₂)⁻¹) * (v.coeff p.1.b₁ * (v.coeff p.1.b₂)⁻¹)) ^ p.2 *
          ((∏ a ∈ u.coeff.support, (u.coeff a) ^ doubleFibreDegA rest a) *
            (∏ b ∈ v.coeff.support, (v.coeff b) ^ doubleFibreDegB rest b)) := by
      rw [mul_zpow (u.coeff p.1.a₁ * (u.coeff p.1.a₂)⁻¹) (v.coeff p.1.b₁ * (v.coeff p.1.b₂)⁻¹) p.2]
      ring
    rw [hrearr, hratio_p, hih]
    have hneg1 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    simp only [doubleFibreWeightSum, List.map_cons, List.sum_cons]
    exact (zpow_add₀ hneg1 _ _).symm

private lemma root_neg_one_of_doubleFibre_syzygy
    {K G : Type*} [Field K] [Group G] [DecidableEq G]
    (m : ℕ) (u v : MonoidAlgebra K G) (edges : List (DoubleFibreEdge G × ℤ))
    (hvalid : ∀ p ∈ edges, p.1.ValidAt u.coeff.support v.coeff.support)
    (hzero : ∀ p ∈ edges,
      if !p.1.side then (u * v).coeff p.1.prod = 0 else (v * u).coeff p.1.prod = 0)
    (hdegA : ∀ a ∈ u.coeff.support, (m : ℤ) ∣ doubleFibreDegA edges a)
    (hdegB : ∀ b ∈ v.coeff.support, (m : ℤ) ∣ doubleFibreDegB edges b)
    (hodd : Odd (doubleFibreWeightSum edges)) :
    ∃ ζ : K, ζ ^ m = -1 := by
  have hprod := prod_zpow_doubleFibre u v edges
    (fun p hp => by
      rcases hvalid p hp with ⟨ha₁, ha₂, hb₁, hb₂, _⟩
      exact ⟨ha₁, ha₂, hb₁, hb₂⟩)
    (fun p hp => edge_ratio_eq_neg_one u v p.1 (hvalid p hp) (hzero p hp))
  have hneg1 : (-1 : K) ^ (doubleFibreWeightSum edges) = -1 := by
    obtain ⟨k, hk⟩ := hodd
    rw [hk, zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_one, zpow_mul]
    have hsq : (-1 : K) ^ (2 : ℤ) = 1 := by norm_num
    rw [hsq, one_zpow, one_mul]
  rw [hneg1] at hprod
  have hexA : ∀ a : G, ∃ q : ℤ, a ∈ u.coeff.support → doubleFibreDegA edges a = (m : ℤ) * q := by
    intro a
    by_cases ha : a ∈ u.coeff.support
    · obtain ⟨q, hq⟩ := hdegA a ha
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  have hexB : ∀ b : G, ∃ q : ℤ, b ∈ v.coeff.support → doubleFibreDegB edges b = (m : ℤ) * q := by
    intro b
    by_cases hb : b ∈ v.coeff.support
    · obtain ⟨q, hq⟩ := hdegB b hb
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => (hb h).elim⟩
  choose qA hqA using hexA
  choose qB hqB using hexB
  refine ⟨(∏ a ∈ u.coeff.support, (u.coeff a) ^ (qA a)) *
    (∏ b ∈ v.coeff.support, (v.coeff b) ^ (qB b)), ?_⟩
  rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
  have hA : (∏ a ∈ u.coeff.support, ((u.coeff a) ^ (qA a)) ^ m) =
      ∏ a ∈ u.coeff.support, (u.coeff a) ^ (doubleFibreDegA edges a) := by
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm, ← hqA a ha]
  have hB : (∏ b ∈ v.coeff.support, ((v.coeff b) ^ (qB b)) ^ m) =
      ∏ b ∈ v.coeff.support, (v.coeff b) ^ (doubleFibreDegB edges b) := by
    refine Finset.prod_congr rfl fun b hb => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm, ← hqB b hb]
  rw [hA, hB, hprod]

/-- **Theorem 5 (Proved): Master double-fibre multiplicative syzygy theorem for two-sided units.**
-/
theorem doubleFibre_divisible_oddCycle_forces_root_neg_one
    {K G : Type*} [Field K] [Group G] [DecidableEq G]
    (m : ℕ) (u v : MonoidAlgebra K G) (huv : u * v = 1) (hvu : v * u = 1)
    (edges : List (DoubleFibreEdge G × ℤ))
    (hvalid : ∀ p ∈ edges, p.1.ValidAt u.coeff.support v.coeff.support ∧ p.1.prod ≠ 1)
    (hdegA : ∀ a ∈ u.coeff.support, (m : ℤ) ∣ doubleFibreDegA edges a)
    (hdegB : ∀ b ∈ v.coeff.support, (m : ℤ) ∣ doubleFibreDegB edges b)
    (hodd : Odd (doubleFibreWeightSum edges)) :
    ∃ ζ : K, ζ ^ m = -1 := by
  refine root_neg_one_of_doubleFibre_syzygy m u v edges
    (fun p hp => (hvalid p hp).1) (fun p hp => ?_) hdegA hdegB hodd
  have hne : p.1.prod ≠ 1 := (hvalid p hp).2
  split_ifs
  · rw [huv, one_def, coeff_single, Finsupp.single_eq_of_ne hne]
  · rw [hvu, one_def, coeff_single, Finsupp.single_eq_of_ne hne]

/-- **Theorem 7 (Proved): Left-right double-fibre syzygy theorem for zero divisors and one-sided
units.** -/
theorem doubleFibre_leftOnly_forces_root_neg_one
    {K G : Type*} [Field K] [Group G] [DecidableEq G]
    (m : ℕ) (u v : MonoidAlgebra K G) (edges : List (DoubleFibreEdge G × ℤ))
    (hside : ∀ p ∈ edges, p.1.ValidAt u.coeff.support v.coeff.support ∧ p.1.side = false)
    (hdegA : ∀ a ∈ u.coeff.support, (m : ℤ) ∣ doubleFibreDegA edges a)
    (hdegB : ∀ b ∈ v.coeff.support, (m : ℤ) ∣ doubleFibreDegB edges b)
    (hodd : Odd (doubleFibreWeightSum edges))
    (heq : u * v = 0 ∨ ∃ g₀ : G, u * v = MonoidAlgebra.single g₀ 1 ∧
      ∀ p ∈ edges, p.1.prod ≠ g₀) :
    ∃ ζ : K, ζ ^ m = -1 := by
  refine root_neg_one_of_doubleFibre_syzygy m u v edges
    (fun p hp => (hside p hp).1) (fun p hp => ?_) hdegA hdegB hodd
  have hs : p.1.side = false := (hside p hp).2
  simp only [hs, Bool.not_false, ↓reduceIte]
  rcases heq with h0 | ⟨g₀, h1, havoid⟩
  · simp [h0]
  · rw [h1, coeff_single, Finsupp.single_eq_of_ne (havoid p hp)]

/-- **Theorem 6 (Proved): Characteristic `≠ 2` double-fibre odd-cycle obstruction (`m = 0`).** -/
theorem doubleFibre_oddCycle_no_unit_charNeTwo
    {K G : Type*} [Field K] [Group G] [DecidableEq G] (h2 : (2 : K) ≠ 0)
    (u v : MonoidAlgebra K G) (edges : List (DoubleFibreEdge G × ℤ))
    (hdegA : ∀ a ∈ u.coeff.support, doubleFibreDegA edges a = 0)
    (hdegB : ∀ b ∈ v.coeff.support, doubleFibreDegB edges b = 0)
    (hodd : Odd (doubleFibreWeightSum edges)) :
    (u * v = 1 → v * u = 1 →
      (∀ p ∈ edges, p.1.ValidAt u.coeff.support v.coeff.support ∧ p.1.prod ≠ 1) → False) ∧
    (u * v = 0 →
      (∀ p ∈ edges, p.1.ValidAt u.coeff.support v.coeff.support ∧ p.1.side = false) → False) := by
  have hcontra : (∃ ζ : K, ζ ^ 0 = -1) → False := by
    rintro ⟨ζ, hζ⟩
    rw [pow_zero] at hζ
    have h20 : (2 : K) = 0 := by
      calc (2 : K) = 1 + 1 := by ring
        _ = 1 + (-1) := by rw [← hζ]
        _ = 0 := by ring
    exact h2 h20
  have hdA : ∀ a ∈ u.coeff.support, ((0 : ℕ) : ℤ) ∣ doubleFibreDegA edges a := by
    intro a ha; simp [hdegA a ha]
  have hdB : ∀ b ∈ v.coeff.support, ((0 : ℕ) : ℤ) ∣ doubleFibreDegB edges b := by
    intro b hb; simp [hdegB b hb]
  refine ⟨fun huv hvu hvalid => hcontra ?_, fun h0 hside => hcontra ?_⟩
  · exact doubleFibre_divisible_oddCycle_forces_root_neg_one 0 u v huv hvu edges
      hvalid hdA hdB hodd
  · exact doubleFibre_leftOnly_forces_root_neg_one 0 u v edges hside hdA hdB hodd (Or.inl h0)

/-! ### Homomorphic all-translate exclusion (Theorem 11) -/

/-- **Theorem 11 (Proved): Homomorphic all-translate exclusion of exact two-sided units.** -/
theorem no_twoSided_unit_translate_of_hom_rightLeft_unique
    {R G Q : Type*} [Semiring R] [Nontrivial R] [NoZeroDivisors R]
    [Group G] [Group Q]
    (φ : G →* Q) (A B : Finset G)
    (huniq : ∀ a₀ ∈ A, ∀ b₀ ∈ B,
      ∃ a ∈ A, ∃ b ∈ B,
        φ b * (φ a₀ * φ b₀)⁻¹ * φ a ≠ 1 ∧
        ∀ a' ∈ A, ∀ b' ∈ B,
          φ b' * (φ a₀ * φ b₀)⁻¹ * φ a' = φ b * (φ a₀ * φ b₀)⁻¹ * φ a → a' = a ∧ b' = b) :
    ∀ (g₀ : G) (u : (MonoidAlgebra R G)ˣ),
      (u : MonoidAlgebra R G).coeff.support =
        A.map ⟨(g₀⁻¹ * ·), mul_right_injective g₀⁻¹⟩ →
      ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support = B → False := by
  classical
  intro g₀ u hA hB
  let α : MonoidAlgebra R G := u
  let β : MonoidAlgebra R G := (u⁻¹ : (MonoidAlgebra R G)ˣ)
  -- Since `(α * β).coeff 1 = 1 ≠ 0`, there exist `x ∈ supp α` and `b₀ ∈ B` with `x * b₀ = 1`.
  have hcoeff1 : (α * β).coeff 1 ≠ 0 := by
    have h1 : α * β = 1 := u.mul_inv
    rw [h1, one_def, coeff_single, Finsupp.single_eq_same]
    exact one_ne_zero
  have hex_prod : ∃ x ∈ α.coeff.support, ∃ b₀ ∈ β.coeff.support, x * b₀ = 1 := by
    by_contra hnone
    push Not at hnone
    apply hcoeff1
    rw [MonoidAlgebra.coeff_mul]
    change (∑ x ∈ α.coeff.support, ∑ y ∈ β.coeff.support,
      if x * y = 1 then α.coeff x * β.coeff y else 0) = 0
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    simp [hnone x hx y hy]
  obtain ⟨x, hx, b₀, hb₀, hxb⟩ := hex_prod
  rw [hA, Finset.mem_map] at hx
  obtain ⟨a₀, ha₀, rfl⟩ := hx
  rw [hB] at hb₀
  have hg₀ : g₀ = a₀ * b₀ := by
    change g₀⁻¹ * a₀ * b₀ = 1 at hxb
    calc g₀ = g₀ * (g₀⁻¹ * a₀ * b₀) := by rw [hxb, mul_one]
      _ = a₀ * b₀ := by group
  have hφg₀ : φ g₀ = φ a₀ * φ b₀ := by rw [hg₀, map_mul]
  -- Extract a non-identity element in `B * g₀⁻¹ * A` uniquely realized under `φ`.
  obtain ⟨a, ha, b, hb, hne1, honly⟩ := huniq a₀ ha₀ b₀ hb₀
  have hga_mem : g₀⁻¹ * a ∈ α.coeff.support := by
    rw [hA]; exact Finset.mem_map.mpr ⟨a, ha, rfl⟩
  have hb_mem : b ∈ β.coeff.support := by rwa [hB]
  have huBA : UniqueMul β.coeff.support α.coeff.support b (g₀⁻¹ * a) := by
    intro b' x' hb' hx' hmul
    rw [hB] at hb'
    rw [hA, Finset.mem_map] at hx'
    obtain ⟨a', ha', rfl⟩ := hx'
    change b' * (g₀⁻¹ * a') = b * (g₀⁻¹ * a) at hmul
    have hφeq : φ b' * (φ a₀ * φ b₀)⁻¹ * φ a' = φ b * (φ a₀ * φ b₀)⁻¹ * φ a := by
      have h := congrArg φ hmul
      simp only [map_mul, map_inv, hφg₀, ← mul_assoc] at h
      exact h
    obtain ⟨rfl, rfl⟩ := honly a' ha' b' hb' hφeq
    exact ⟨rfl, rfl⟩
  have hprod_ne1 : b * (g₀⁻¹ * a) ≠ 1 := by
    intro h1
    have h := congrArg φ h1
    simp only [map_mul, map_inv, map_one, hφg₀, ← mul_assoc] at h
    exact hne1 h
  have hnz : (β * α).coeff (b * (g₀⁻¹ * a)) ≠ 0 := by
    rw [coeff_mul_mul_of_uniqueMul huBA]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hb_mem) (Finsupp.mem_support_iff.mp hga_mem)
  have hβα : β * α = 1 := u.inv_mul
  rw [hβα, one_def, coeff_single, Finsupp.single_eq_of_ne hprod_ne1] at hnz
  exact hnz rfl

end HypUnit.Proved
