/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.HypUnit.Statement

import Collision.Units
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higman's `ℤ[C₄]` Trivial-Units Theorem and Integral Coset Balance (Theorems 9, 10, 15)

This module proves:
* `HypUnit.Proved.higman_zmod4_hasTrivialUnits` (Theorem 9, classical — Higman 1940),
* `HypUnit.Proved.integral_unit_higman_coset_balance` (Theorem 10),
* `HypUnit.Proved.s297_integral_unit_coset_balance` (Theorem 15).
-/

@[expose] public section

namespace HypUnit.Proved

open Finset MonoidAlgebra

/-! ### Theorem 9: Higman's trivial-units theorem for `ℤ[ℤ/4ℤ]` (classical) -/

private lemma coeff_mul_zmod4 (f g : MonoidAlgebra ℤ (Multiplicative (ZMod 4))) (k : ZMod 4) :
    (f * g).coeff (Multiplicative.ofAdd k) =
      f.coeff (Multiplicative.ofAdd 0) * g.coeff (Multiplicative.ofAdd k) +
      f.coeff (Multiplicative.ofAdd 1) * g.coeff (Multiplicative.ofAdd (k - 1)) +
      f.coeff (Multiplicative.ofAdd 2) * g.coeff (Multiplicative.ofAdd (k - 2)) +
      f.coeff (Multiplicative.ofAdd 3) * g.coeff (Multiplicative.ofAdd (k - 3)) := by
  classical
  let : Fintype (Multiplicative (ZMod 4)) := Fintype.ofEquiv (ZMod 4) Multiplicative.ofAdd
  rw [MonoidAlgebra.coeff_mul]
  have hsub : f.coeff.support ⊆ Finset.univ := Finset.subset_univ _
  have hsub' : g.coeff.support ⊆ Finset.univ := Finset.subset_univ _
  have h1 : (∑ x ∈ f.coeff.support, ∑ y ∈ g.coeff.support,
      if x * y = Multiplicative.ofAdd k then f.coeff x * g.coeff y else 0) =
      ∑ x : Multiplicative (ZMod 4), ∑ y : Multiplicative (ZMod 4),
        if x * y = Multiplicative.ofAdd k then f.coeff x * g.coeff y else 0 := by
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_subset hsub' ?_
      intro y _ hy
      simp [Finsupp.notMem_support_iff.mp hy]
    · intro x _ hx
      simp [Finsupp.notMem_support_iff.mp hx]
  change (∑ x ∈ f.coeff.support, ∑ y ∈ g.coeff.support,
      if x * y = Multiplicative.ofAdd k then f.coeff x * g.coeff y else 0) = _
  rw [h1]
  have h2 : ∀ x : Multiplicative (ZMod 4),
      (∑ y : Multiplicative (ZMod 4),
        if x * y = Multiplicative.ofAdd k then f.coeff x * g.coeff y else 0) =
      f.coeff x * g.coeff (x⁻¹ * Multiplicative.ofAdd k) := by
    intro x
    rw [Finset.sum_eq_single (x⁻¹ * Multiplicative.ofAdd k)]
    · simp
    · intro y _ hne
      have : x * y ≠ Multiplicative.ofAdd k := fun h => hne (eq_inv_mul_of_mul_eq h)
      simp [this]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  simp_rw [h2]
  have hsum4 : ∀ h : Multiplicative (ZMod 4) → ℤ,
      (∑ x : Multiplicative (ZMod 4), h x) =
        h (Multiplicative.ofAdd 0) + h (Multiplicative.ofAdd 1) +
        h (Multiplicative.ofAdd 2) + h (Multiplicative.ofAdd 3) := by
    intro h
    rw [← Equiv.sum_comp Multiplicative.ofAdd]
    change (∑ i : Fin 4, h (Multiplicative.ofAdd i)) = _
    rw [Fin.sum_univ_four]
    rfl
  rw [hsum4]
  have hinv : ∀ j : ZMod 4,
      (Multiplicative.ofAdd j)⁻¹ * Multiplicative.ofAdd k = Multiplicative.ofAdd (k - j) := by
    intro j
    rw [← ofAdd_neg, ← ofAdd_add]
    congr 1
    ring
  simp [hinv]

/-- **Theorem 9 (Proved, classical — Higman 1940): `ℤ[ℤ/4ℤ]` has only trivial units.** -/
theorem higman_zmod4_hasTrivialUnits :
    Collision.HasTrivialUnits ℤ (Multiplicative (ZMod 4)) := by
  rw [Collision.hasTrivialUnits_iff_support_card_eq_one]
  intro u
  let f : MonoidAlgebra ℤ (Multiplicative (ZMod 4)) := u
  let g : MonoidAlgebra ℤ (Multiplicative (ZMod 4)) := (u⁻¹ : _)
  let a0 := f.coeff (Multiplicative.ofAdd 0)
  let a1 := f.coeff (Multiplicative.ofAdd 1)
  let a2 := f.coeff (Multiplicative.ofAdd 2)
  let a3 := f.coeff (Multiplicative.ofAdd 3)
  let b0 := g.coeff (Multiplicative.ofAdd 0)
  let b1 := g.coeff (Multiplicative.ofAdd 1)
  let b2 := g.coeff (Multiplicative.ofAdd 2)
  let b3 := g.coeff (Multiplicative.ofAdd 3)
  have hfg : f * g = 1 := u.mul_inv
  have h0 : a0 * b0 + a1 * b3 + a2 * b2 + a3 * b1 = 1 := by
    have h := congrArg (fun z : MonoidAlgebra ℤ (Multiplicative (ZMod 4)) =>
      z.coeff (Multiplicative.ofAdd 0)) hfg
    rw [coeff_mul_zmod4] at h
    have h1 : (1 : MonoidAlgebra ℤ (Multiplicative (ZMod 4))).coeff
        (Multiplicative.ofAdd 0) = 1 := by
      rw [one_def, coeff_single]
      change (Finsupp.single (Multiplicative.ofAdd (0 : ZMod 4)) (1 : ℤ))
        (Multiplicative.ofAdd 0) = 1
      simp
    have hsub1 : (0 : ZMod 4) - 1 = 3 := by decide
    have hsub2 : (0 : ZMod 4) - 2 = 2 := by decide
    have hsub3 : (0 : ZMod 4) - 3 = 1 := by decide
    rw [hsub1, hsub2, hsub3, h1] at h
    exact h
  have h1 : a0 * b1 + a1 * b0 + a2 * b3 + a3 * b2 = 0 := by
    have h := congrArg (fun z : MonoidAlgebra ℤ (Multiplicative (ZMod 4)) =>
      z.coeff (Multiplicative.ofAdd 1)) hfg
    rw [coeff_mul_zmod4] at h
    have hz : (1 : MonoidAlgebra ℤ (Multiplicative (ZMod 4))).coeff
        (Multiplicative.ofAdd 1) = 0 := by
      rw [one_def, coeff_single, Finsupp.single_eq_of_ne]
      decide
    have hsub1 : (1 : ZMod 4) - 1 = 0 := by decide
    have hsub2 : (1 : ZMod 4) - 2 = 3 := by decide
    have hsub3 : (1 : ZMod 4) - 3 = 2 := by decide
    rw [hsub1, hsub2, hsub3, hz] at h
    exact h
  have h2 : a0 * b2 + a1 * b1 + a2 * b0 + a3 * b3 = 0 := by
    have h := congrArg (fun z : MonoidAlgebra ℤ (Multiplicative (ZMod 4)) =>
      z.coeff (Multiplicative.ofAdd 2)) hfg
    rw [coeff_mul_zmod4] at h
    have hz : (1 : MonoidAlgebra ℤ (Multiplicative (ZMod 4))).coeff
        (Multiplicative.ofAdd 2) = 0 := by
      rw [one_def, coeff_single, Finsupp.single_eq_of_ne]
      decide
    have hsub1 : (2 : ZMod 4) - 1 = 1 := by decide
    have hsub2 : (2 : ZMod 4) - 2 = 0 := by decide
    have hsub3 : (2 : ZMod 4) - 3 = 3 := by decide
    rw [hsub1, hsub2, hsub3, hz] at h
    exact h
  have h3 : a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 = 0 := by
    have h := congrArg (fun z : MonoidAlgebra ℤ (Multiplicative (ZMod 4)) =>
      z.coeff (Multiplicative.ofAdd 3)) hfg
    rw [coeff_mul_zmod4] at h
    have hz : (1 : MonoidAlgebra ℤ (Multiplicative (ZMod 4))).coeff
        (Multiplicative.ofAdd 3) = 0 := by
      rw [one_def, coeff_single, Finsupp.single_eq_of_ne]
      decide
    have hsub1 : (3 : ZMod 4) - 1 = 2 := by decide
    have hsub2 : (3 : ZMod 4) - 2 = 1 := by decide
    have hsub3 : (3 : ZMod 4) - 3 = 0 := by decide
    rw [hsub1, hsub2, hsub3, hz] at h
    exact h
  -- Evaluate the three Fourier character norms on `ℤ/4ℤ` (`1`, `-1`, and `i`).
  have hp1 : (a0 + a1 + a2 + a3) * (b0 + b1 + b2 + b3) = 1 := by
    linear_combination h0 + h1 + h2 + h3
  have hp2 : (a0 - a1 + a2 - a3) * (b0 - b1 + b2 - b3) = 1 := by
    linear_combination h0 - h1 + h2 - h3
  have hre : (a0 - a2) * (b0 - b2) - (a1 - a3) * (b1 - b3) = 1 := by linear_combination h0 - h2
  have him : (a0 - a2) * (b1 - b3) + (a1 - a3) * (b0 - b2) = 0 := by linear_combination h1 - h3
  have hnorm : ((a0 - a2) ^ 2 + (a1 - a3) ^ 2) * ((b0 - b2) ^ 2 + (b1 - b3) ^ 2) = 1 := by
    have hid : ((a0 - a2) ^ 2 + (a1 - a3) ^ 2) * ((b0 - b2) ^ 2 + (b1 - b3) ^ 2) =
        ((a0 - a2) * (b0 - b2) - (a1 - a3) * (b1 - b3)) ^ 2 +
        ((a0 - a2) * (b1 - b3) + (a1 - a3) * (b0 - b2)) ^ 2 := by ring
    rw [hid, hre, him]; norm_num
  have hsq1 : (a0 + a1 + a2 + a3) ^ 2 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hp1 with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      rw [ha] <;> norm_num
  have hsq2 : (a0 - a1 + a2 - a3) ^ 2 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hp2 with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      rw [ha] <;> norm_num
  have hsq3 : (a0 - a2) ^ 2 + (a1 - a3) ^ 2 = 1 := by
    have hnn : 0 ≤ (a0 - a2) ^ 2 + (a1 - a3) ^ 2 := by positivity
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hnorm with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact ha
    · linarith
  -- Parseval identity on `ℤ/4ℤ`: `a0² + a1² + a2² + a3² = 1`.
  have hparseval : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1 := by
    have hid : 4 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) =
        (a0 + a1 + a2 + a3) ^ 2 + (a0 - a1 + a2 - a3) ^ 2 +
        2 * ((a0 - a2) ^ 2 + (a1 - a3) ^ 2) := by ring
    linarith
  have hzero_of_sq0 : ∀ x : ℤ, x ^ 2 = 0 → x = 0 := fun x hx => sq_eq_zero_iff.mp hx
  have hnn0 : 0 ≤ a0 ^ 2 := sq_nonneg a0
  have hnn1 : 0 ≤ a1 ^ 2 := sq_nonneg a1
  have hnn2 : 0 ≤ a2 ^ 2 := sq_nonneg a2
  have hnn3 : 0 ≤ a3 ^ 2 := sq_nonneg a3
  have hsupp_eq : ∀ k : ZMod 4, f.coeff (Multiplicative.ofAdd k) ≠ 0 →
      (∀ j : ZMod 4, j ≠ k → f.coeff (Multiplicative.ofAdd j) = 0) →
      f.coeff.support = {Multiplicative.ofAdd k} := by
    intro k hk hrest
    ext x
    simp only [Finsupp.mem_support_iff, Finset.mem_singleton]
    constructor
    · intro hx
      by_contra hne
      have hne' : Multiplicative.toAdd x ≠ k :=
        fun h => hne (by simpa using congrArg Multiplicative.ofAdd h)
      exact hx (by simpa using hrest (Multiplicative.toAdd x) hne')
    · rintro rfl; exact hk
  -- Exactly one of `a0, a1, a2, a3` is nonzero.
  by_cases ha0 : a0 = 0
  · by_cases ha1 : a1 = 0
    · by_cases ha2 : a2 = 0
      · have ha3 : a3 ≠ 0 := by
          intro h; rw [ha0, ha1, ha2, h] at hparseval; norm_num at hparseval
        rw [hsupp_eq 3 ha3 (fun j hj => by
          fin_cases j
          · exact ha0
          · exact ha1
          · exact ha2
          · exact (hj rfl).elim)]
        simp
      · have hpos2 : 0 < a2 ^ 2 := sq_pos_of_ne_zero ha2
        have ha3 : a3 = 0 := hzero_of_sq0 a3 (by omega)
        rw [hsupp_eq 2 ha2 (fun j hj => by
          fin_cases j
          · exact ha0
          · exact ha1
          · exact (hj rfl).elim
          · exact ha3)]
        simp
    · have hpos1 : 0 < a1 ^ 2 := sq_pos_of_ne_zero ha1
      have ha2 : a2 = 0 := hzero_of_sq0 a2 (by omega)
      have ha3 : a3 = 0 := hzero_of_sq0 a3 (by omega)
      rw [hsupp_eq 1 ha1 (fun j hj => by
        fin_cases j
        · exact ha0
        · exact (hj rfl).elim
        · exact ha2
        · exact ha3)]
      simp
  · have hpos0 : 0 < a0 ^ 2 := sq_pos_of_ne_zero ha0
    have ha1 : a1 = 0 := hzero_of_sq0 a1 (by omega)
    have ha2 : a2 = 0 := hzero_of_sq0 a2 (by omega)
    have ha3 : a3 = 0 := hzero_of_sq0 a3 (by omega)
    rw [hsupp_eq 0 ha0 (fun j hj => by
      fin_cases j
      · exact (hj rfl).elim
      · exact ha1
      · exact ha2
      · exact ha3)]
    simp

/-! ### Theorem 10: Integral-unit coset-balance law over Higman-trivial quotients -/

private lemma mapDomainRingHom_coeff_eq_sum_filter
    {G Q : Type*} [Group G] [Group Q] [DecidableEq Q]
    (π : G →* Q) (α : MonoidAlgebra ℤ G) (q : Q) :
    (MonoidAlgebra.mapDomainRingHom ℤ π α).coeff q =
      ∑ a ∈ α.coeff.support.filter (fun a => π a = q), α.coeff a := by
  classical
  change (Finsupp.mapDomain π α.coeff) q = _
  rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Finsupp.single_apply]

private lemma unit_in_ker_of_support_subset_ker
    {G Q : Type*} [Group G] [Group Q]
    (π : G →* Q) (u : (MonoidAlgebra ℤ G)ˣ)
    (hsupp : ∀ g ∈ (u : MonoidAlgebra ℤ G).coeff.support, g ∈ π.ker) :
    ∃ u' : (MonoidAlgebra ℤ π.ker)ˣ,
      (u' : MonoidAlgebra ℤ π.ker).coeff.support.card =
        (u : MonoidAlgebra ℤ G).coeff.support.card := by
  classical
  let α : MonoidAlgebra ℤ G := u
  let β : MonoidAlgebra ℤ G := (u⁻¹ : _)
  -- Restrict `α` and `β` directly to `π.ker` via `Finsupp.comapDomain`.
  let αK : MonoidAlgebra ℤ π.ker :=
    MonoidAlgebra.coeffEquiv.symm
      (Finsupp.comapDomain (Subtype.val : π.ker → G) α.coeff Subtype.val_injective.injOn)
  let βK : MonoidAlgebra ℤ π.ker :=
    MonoidAlgebra.coeffEquiv.symm
      (Finsupp.comapDomain (Subtype.val : π.ker → G) β.coeff Subtype.val_injective.injOn)
  have hαK_coeff : ∀ k : π.ker, αK.coeff k = α.coeff (k : G) := fun k => by
    change (MonoidAlgebra.coeffEquiv αK) k = _
    simp only [αK, Equiv.apply_symm_apply]
    exact Finsupp.comapDomain_apply _ _ _ k
  have hβK_coeff : ∀ k : π.ker, βK.coeff k = β.coeff (k : G) := fun k => by
    change (MonoidAlgebra.coeffEquiv βK) k = _
    simp only [βK, Equiv.apply_symm_apply]
    exact Finsupp.comapDomain_apply _ _ _ k
  have hαK_map : αK.coeff.support.map ⟨Subtype.val, Subtype.val_injective⟩ = α.coeff.support := by
    ext g
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finsupp.mem_support_iff, hαK_coeff]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hg
      have hker : g ∈ π.ker := hsupp g (Finsupp.mem_support_iff.mpr hg)
      exact ⟨⟨g, hker⟩, hg, rfl⟩
  have hβK_map : βK.coeff.support.map ⟨Subtype.val, Subtype.val_injective⟩ =
      β.coeff.support.filter (fun b => b ∈ π.ker) := by
    ext g
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter,
      Finsupp.mem_support_iff, hβK_coeff]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨hk, k.2⟩
    · rintro ⟨hg, hker⟩; exact ⟨⟨g, hker⟩, hg, rfl⟩
  have hmul_lr : αK * βK = 1 := by
    apply coeff_injective
    ext k
    have h1 := congrArg (fun z : MonoidAlgebra ℤ G => z.coeff (k : G)) u.mul_inv
    rw [MonoidAlgebra.coeff_mul] at h1 ⊢
    change (∑ x ∈ αK.coeff.support, ∑ y ∈ βK.coeff.support,
      if x * y = k then αK.coeff x * βK.coeff y else 0) = _
    change (∑ x ∈ α.coeff.support, ∑ y ∈ β.coeff.support,
      if x * y = (k : G) then α.coeff x * β.coeff y else 0) = (1 : MonoidAlgebra ℤ G).coeff (k : G)
      at h1
    have hsum_eq : (∑ x ∈ αK.coeff.support, ∑ y ∈ βK.coeff.support,
        if x * y = k then αK.coeff x * βK.coeff y else 0) =
        ∑ x ∈ α.coeff.support, ∑ y ∈ β.coeff.support,
          if x * y = (k : G) then α.coeff x * β.coeff y else 0 := by
      rw [← hαK_map, Finset.sum_map]
      refine Finset.sum_congr rfl fun x _ => ?_
      change (∑ y ∈ βK.coeff.support, if x * y = k then αK.coeff x * βK.coeff y else 0) =
        ∑ y ∈ β.coeff.support, if (x : G) * y = (k : G) then α.coeff (x : G) * β.coeff y else 0
      have hfilt_eq : (∑ y ∈ β.coeff.support,
          if (x : G) * y = (k : G) then α.coeff (x : G) * β.coeff y else 0) =
          ∑ y ∈ β.coeff.support.filter (fun b => b ∈ π.ker),
            if (x : G) * y = (k : G) then α.coeff (x : G) * β.coeff y else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y ∈ π.ker
        · simp [hy]
        · simp only [hy, ↓reduceIte]
          have hne : (x : G) * y ≠ (k : G) := by
            intro hmul
            apply hy
            have hπ := congrArg π hmul
            have hx : π (x : G) = 1 := MonoidHom.mem_ker.mp x.2
            have hk : π (k : G) = 1 := MonoidHom.mem_ker.mp k.2
            rw [map_mul, hx, one_mul, hk] at hπ
            exact hπ
          simp [hne]
      rw [hfilt_eq, ← hβK_map, Finset.sum_map]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Function.Embedding.coeFn_mk, hαK_coeff, hβK_coeff]
      have hiff : x * y = k ↔ (x : G) * (y : G) = (k : G) :=
        ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
      simp [hiff]
    rw [hsum_eq, h1]
    by_cases hk1 : k = 1
    · subst hk1; simp [one_def]
    · have hk1' : (k : G) ≠ 1 := fun h => hk1 (Subtype.ext h)
      simp [one_def, Finsupp.single_eq_of_ne hk1, Finsupp.single_eq_of_ne hk1']
  have hmul_rl : βK * αK = 1 := by
    apply coeff_injective
    ext k
    have h1 := congrArg (fun z : MonoidAlgebra ℤ G => z.coeff (k : G)) u.inv_mul
    rw [MonoidAlgebra.coeff_mul] at h1 ⊢
    change (∑ y ∈ βK.coeff.support, ∑ x ∈ αK.coeff.support,
      if y * x = k then βK.coeff y * αK.coeff x else 0) = _
    change (∑ y ∈ β.coeff.support, ∑ x ∈ α.coeff.support,
      if y * x = (k : G) then β.coeff y * α.coeff x else 0) = (1 : MonoidAlgebra ℤ G).coeff (k : G)
      at h1
    have hsum_eq : (∑ y ∈ βK.coeff.support, ∑ x ∈ αK.coeff.support,
        if y * x = k then βK.coeff y * αK.coeff x else 0) =
        ∑ y ∈ β.coeff.support, ∑ x ∈ α.coeff.support,
          if y * x = (k : G) then β.coeff y * α.coeff x else 0 := by
      have hfilt_eq : (∑ y ∈ β.coeff.support, ∑ x ∈ α.coeff.support,
          if y * x = (k : G) then β.coeff y * α.coeff x else 0) =
          ∑ y ∈ β.coeff.support.filter (fun b => b ∈ π.ker), ∑ x ∈ α.coeff.support,
            if y * x = (k : G) then β.coeff y * α.coeff x else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y ∈ π.ker
        · simp [hy]
        · simp only [hy, ↓reduceIte]
          refine Finset.sum_eq_zero fun x hx => ?_
          have hne : y * x ≠ (k : G) := by
            intro hmul
            apply hy
            have hπ := congrArg π hmul
            have hx' : π x = 1 := MonoidHom.mem_ker.mp (hsupp x hx)
            have hk : π (k : G) = 1 := MonoidHom.mem_ker.mp k.2
            rw [map_mul, hx', mul_one, hk] at hπ
            exact hπ
          simp [hne]
      rw [hfilt_eq, ← hβK_map, Finset.sum_map]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← hαK_map, Finset.sum_map]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Function.Embedding.coeFn_mk, hαK_coeff, hβK_coeff]
      have hiff : y * x = k ↔ (y : G) * (x : G) = (k : G) :=
        ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
      simp [hiff]
    rw [hsum_eq, h1]
    by_cases hk1 : k = 1
    · subst hk1; simp [one_def]
    · have hk1' : (k : G) ≠ 1 := fun h => hk1 (Subtype.ext h)
      simp [one_def, Finsupp.single_eq_of_ne hk1, Finsupp.single_eq_of_ne hk1']
  refine ⟨Units.mk αK βK hmul_lr hmul_rl, ?_⟩
  change αK.coeff.support.card = α.coeff.support.card
  rw [← hαK_map, Finset.card_map]

/-- **Theorem 10 (Proved): Integral-unit coset-balance law over Higman-trivial quotients.** -/
theorem integral_unit_higman_coset_balance
    {G Q : Type*} [Group G] [Group Q] [DecidableEq Q]
    (π : G →* Q) (hQ : Collision.HasTrivialUnits ℤ Q)
    (u : (MonoidAlgebra ℤ G)ˣ) :
    let α : MonoidAlgebra ℤ G := u
    let A := α.coeff.support
    ∃! q₀ : Q,
      ((∑ a ∈ A.filter fun a => π a = q₀, α.coeff a) = 1 ∨
        (∑ a ∈ A.filter fun a => π a = q₀, α.coeff a) = -1) ∧
      (∀ q : Q, q ≠ q₀ →
        (∑ a ∈ A.filter fun a => π a = q, α.coeff a) = 0 ∧
        (A.filter fun a => π a = q).card ≠ 1) ∧
      ((∀ g : G, α.coeff g = 0 ∨ α.coeff g = 1 ∨ α.coeff g = -1) →
        Odd (A.filter fun a => π a = q₀).card ∧
        ∀ q : Q, q ≠ q₀ → Even (A.filter fun a => π a = q).card) ∧
      (Collision.HasTrivialUnits ℤ π.ker → 2 ≤ A.card →
        ∃ q : Q, q ≠ q₀ ∧ 2 ≤ (A.filter fun a => π a = q).card) := by
  classical
  dsimp only
  set α : MonoidAlgebra ℤ G := ↑u
  set A := α.coeff.support
  let φ : MonoidAlgebra ℤ G →+* MonoidAlgebra ℤ Q := MonoidAlgebra.mapDomainRingHom ℤ π
  let v : (MonoidAlgebra ℤ Q)ˣ := Units.map φ.toMonoidHom u
  obtain ⟨q₀, ε, hv⟩ := hQ v
  have hε : (ε : ℤ) = 1 ∨ (ε : ℤ) = -1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hsum_q : ∀ q : Q, (∑ a ∈ A.filter fun a => π a = q, α.coeff a) =
      if q₀ = q then (ε : ℤ) else 0 := by
    intro q
    rw [← mapDomainRingHom_coeff_eq_sum_filter]
    change (v : MonoidAlgebra ℤ Q).coeff q = _
    rw [hv, coeff_single, Finsupp.single_apply]
  have hdom : (∑ a ∈ A.filter fun a => π a = q₀, α.coeff a) = 1 ∨
      (∑ a ∈ A.filter fun a => π a = q₀, α.coeff a) = -1 := by
    simpa [hsum_q q₀] using hε
  have hother : ∀ q : Q, q ≠ q₀ →
      (∑ a ∈ A.filter fun a => π a = q, α.coeff a) = 0 ∧
      (A.filter fun a => π a = q).card ≠ 1 := by
    intro q hne
    have h0 : (∑ a ∈ A.filter fun a => π a = q, α.coeff a) = 0 := by
      rw [hsum_q q, ite_eq_right (Ne.symm hne)]
    refine ⟨h0, fun hcard1 => ?_⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
    have hamem : a ∈ A.filter fun a => π a = q := by rw [ha]; exact Finset.mem_singleton_self a
    have haA : a ∈ A := (Finset.mem_filter.mp hamem).1
    rw [ha, Finset.sum_singleton] at h0
    exact Finsupp.mem_support_iff.mp haA h0
  have htern : (∀ g : G, α.coeff g = 0 ∨ α.coeff g = 1 ∨ α.coeff g = -1) →
      Odd (A.filter fun a => π a = q₀).card ∧
      ∀ q : Q, q ≠ q₀ → Even (A.filter fun a => π a = q).card := by
    intro hter
    have hparity : ∀ S : Finset G, S ⊆ A →
        ((S.card : ℤ) % 2 = (∑ a ∈ S, α.coeff a) % 2) := by
      intro S hSA
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        have haA : a ∈ A := hSA (Finset.mem_insert_self a s)
        have hnz : α.coeff a ≠ 0 := Finsupp.mem_support_iff.mp haA
        have hpm : α.coeff a = 1 ∨ α.coeff a = -1 := (hter a).resolve_left hnz
        have hsA : s ⊆ A := (Finset.subset_insert a s).trans hSA
        rw [Finset.card_insert_of_notMem has, Finset.sum_insert has, Nat.cast_add, Nat.cast_one]
        have hmod := ih hsA
        rcases hpm with h1 | hm1
        · rw [h1]; omega
        · rw [hm1]; omega
    have hodd0 : Odd (A.filter fun a => π a = q₀).card := by
      have hp := hparity (A.filter fun a => π a = q₀) (Finset.filter_subset _ _)
      rcases hdom with h1 | hm1
      · rw [h1] at hp; rw [Nat.odd_iff]; omega
      · rw [hm1] at hp; rw [Nat.odd_iff]; omega
    refine ⟨hodd0, fun q hne => ?_⟩
    have hp := hparity (A.filter fun a => π a = q) (Finset.filter_subset _ _)
    rw [(hother q hne).1] at hp
    rw [Nat.even_iff]
    omega
  have hker : Collision.HasTrivialUnits ℤ π.ker → 2 ≤ A.card →
      ∃ q : Q, q ≠ q₀ ∧ 2 ≤ (A.filter fun a => π a = q).card := by
    intro htriv hA2
    by_contra hnone
    push Not at hnone
    have hall_q0 : ∀ a ∈ A, π a = q₀ := by
      intro a ha
      by_contra hne
      have hlt2 := hnone (π a) hne
      have hne1 := (hother (π a) hne).2
      have hpos : 0 < (A.filter fun x => π x = π a).card :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
      omega
    obtain ⟨g₀, hg₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hπg₀ : π g₀ = q₀ := hall_q0 g₀ hg₀
    let shift : (MonoidAlgebra ℤ G)ˣ :=
      Units.mk (MonoidAlgebra.single g₀⁻¹ 1) (MonoidAlgebra.single g₀ 1)
        (by rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one]; rfl)
        (by rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one]; rfl)
    let u₁ : (MonoidAlgebra ℤ G)ˣ := shift * u
    have hu₁_supp : (u₁ : MonoidAlgebra ℤ G).coeff.support =
        A.map ⟨(g₀⁻¹ * ·), mul_right_injective g₀⁻¹⟩ := by
      ext x
      simp only [u₁, Units.val_mul, shift, Finsupp.mem_support_iff,
        MonoidAlgebra.coeff_single_mul_apply, inv_inv, one_mul, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · intro hnz
        exact ⟨g₀ * x, Finsupp.mem_support_iff.mpr hnz, by group⟩
      · rintro ⟨a, ha, rfl⟩
        simpa [A] using ha
    have hu₁_ker : ∀ g ∈ (u₁ : MonoidAlgebra ℤ G).coeff.support, g ∈ π.ker := by
      intro g hg
      rw [hu₁_supp, Finset.mem_map] at hg
      obtain ⟨a, ha, rfl⟩ := hg
      simp [MonoidHom.mem_ker, hall_q0 a ha, hπg₀]
    obtain ⟨u', hu'card⟩ := unit_in_ker_of_support_subset_ker π u₁ hu₁_ker
    have hcard1 : (u' : MonoidAlgebra ℤ π.ker).coeff.support.card = 1 :=
      (Collision.hasTrivialUnits_iff_support_card_eq_one.mp htriv) u'
    rw [hu₁_supp, Finset.card_map] at hu'card
    omega
  refine ⟨q₀, ⟨hdom, hother, htern, hker⟩, ?_⟩
  intro q' ⟨hq'dom, _⟩
  by_contra hne
  have h0 := (hother q' hne).1
  rcases hq'dom with h1 | hm1 <;> omega

/-- **Theorem 15 (Proved): Unconditional `ℤ/4ℤ` integral-unit coset-balance law on `s297(-1, 3)`
(`S297Pres`).** -/
theorem s297_integral_unit_coset_balance (u : (MonoidAlgebra ℤ S297Pres)ˣ) :
    let α : MonoidAlgebra ℤ S297Pres := u
    let A := α.coeff.support
    ∃! q₀ : Multiplicative (ZMod 4),
      ((∑ a ∈ A.filter fun a => s297Mod4Hom a = q₀, α.coeff a) = 1 ∨
        (∑ a ∈ A.filter fun a => s297Mod4Hom a = q₀, α.coeff a) = -1) ∧
      (∀ q : Multiplicative (ZMod 4), q ≠ q₀ →
        (∑ a ∈ A.filter fun a => s297Mod4Hom a = q, α.coeff a) = 0 ∧
        (A.filter fun a => s297Mod4Hom a = q).card ≠ 1) ∧
      ((∀ g : S297Pres, α.coeff g = 0 ∨ α.coeff g = 1 ∨ α.coeff g = -1) →
        Odd (A.filter fun a => s297Mod4Hom a = q₀).card ∧
        ∀ q : Multiplicative (ZMod 4), q ≠ q₀ →
          Even (A.filter fun a => s297Mod4Hom a = q).card) := by
  obtain ⟨q₀, ⟨h1, h2, h3, _⟩, huniq⟩ :=
    integral_unit_higman_coset_balance s297Mod4Hom higman_zmod4_hasTrivialUnits u
  refine ⟨q₀, ⟨h1, h2, h3⟩, ?_⟩
  intro q' ⟨h1', _, _⟩
  by_contra hne
  have h0 := (h2 q' hne).1
  rcases h1' with h | h <;> omega

end HypUnit.Proved
