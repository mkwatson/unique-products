/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.KRDiffuse.Statement

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Norm bounds for imaginary quadratic orders

This module proves the non-real norm lower bound for `D ≤ -15`, the five exceptional witnesses
for `D ∈ {-3, -4, -7, -8, -11}`, the equivalence characterizing fundamental negative
discriminants whose non-real quadratic integers all have norm at least `2`, and ring-closure
lemmas for `KRDiffuse.IsQuadInt`.
-/

@[expose] public section

namespace KRDiffuse.NormBound

open Complex KRDiffuse

/-! ### Basic properties of `quadInt` and `IsQuadInt` -/

lemma quadInt_re (D a b : ℤ) : (quadInt D a b).re = (a : ℝ) / 2 := rfl

lemma quadInt_im (D a b : ℤ) :
    (quadInt D a b).im = (b : ℝ) * Real.sqrt (-(D : ℝ)) / 2 := rfl

lemma quadInt_normSq {D : ℤ} (hD : D ≤ 0) (a b : ℤ) :
    ‖quadInt D a b‖ ^ 2 = ((a : ℝ) ^ 2 - (D : ℝ) * (b : ℝ) ^ 2) / 4 := by
  rw [Complex.sq_norm, Complex.normSq_apply, quadInt_re, quadInt_im]
  have hnonneg : (0 : ℝ) ≤ -(D : ℝ) := by
    have : (D : ℝ) ≤ 0 := by exact_mod_cast hD
    linarith
  have hsq : Real.sqrt (-(D : ℝ)) * Real.sqrt (-(D : ℝ)) = -(D : ℝ) :=
    Real.mul_self_sqrt hnonneg
  calc
    (a : ℝ) / 2 * ((a : ℝ) / 2) +
        (b : ℝ) * Real.sqrt (-(D : ℝ)) / 2 * ((b : ℝ) * Real.sqrt (-(D : ℝ)) / 2)
      = ((a : ℝ) ^ 2 +
          (b : ℝ) ^ 2 * (Real.sqrt (-(D : ℝ)) * Real.sqrt (-(D : ℝ)))) / 4 := by
        ring
    _ = ((a : ℝ) ^ 2 - (D : ℝ) * (b : ℝ) ^ 2) / 4 := by
        rw [hsq]; ring

lemma quadInt_im_ne_zero_iff {D : ℤ} (hD : D < 0) (a b : ℤ) :
    (quadInt D a b).im ≠ 0 ↔ b ≠ 0 := by
  rw [quadInt_im]
  have hpos : (0 : ℝ) < Real.sqrt (-(D : ℝ)) := by
    apply Real.sqrt_pos.mpr
    have : (D : ℝ) < 0 := by exact_mod_cast hD
    linarith
  constructor
  · intro him hb
    apply him
    simp [hb]
  · intro hb him
    have hmul : (b : ℝ) * Real.sqrt (-(D : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hb0 | hs0
    · exact hb (Int.cast_eq_zero.mp hb0)
    · linarith

lemma quadInt_zero_im_eq_int {D a : ℤ} (h2 : 2 ∣ (a - 0 * D)) :
    ∃ k : ℤ, quadInt D a 0 = (k : ℂ) := by
  simp only [zero_mul, sub_zero] at h2
  obtain ⟨k, rfl⟩ := h2
  refine ⟨k, Complex.ext ?_ ?_⟩
  · simp [quadInt_re]
  · simp [quadInt_im]

lemma isQuadInt_of_int (D k : ℤ) : IsQuadInt D (k : ℂ) := by
  refine ⟨2 * k, 0, ⟨k, by ring⟩, Complex.ext ?_ ?_⟩
  · simp [quadInt_re]
  · simp [quadInt_im]

lemma isQuadInt_add {D : ℤ} {z w : ℂ} (hz : IsQuadInt D z) (hw : IsQuadInt D w) :
    IsQuadInt D (z + w) := by
  rcases hz with ⟨a₁, b₁, ⟨k₁, hk₁⟩, rfl⟩
  rcases hw with ⟨a₂, b₂, ⟨k₂, hk₂⟩, rfl⟩
  refine ⟨a₁ + a₂, b₁ + b₂, ⟨k₁ + k₂, by linarith⟩, Complex.ext ?_ ?_⟩
  · simp [quadInt_re]; ring
  · simp [quadInt_im]; ring

lemma isQuadInt_neg {D : ℤ} {z : ℂ} (hz : IsQuadInt D z) : IsQuadInt D (-z) := by
  rcases hz with ⟨a, b, ⟨k, hk⟩, rfl⟩
  refine ⟨-a, -b, ⟨-k, by linarith⟩, Complex.ext ?_ ?_⟩
  · simp [quadInt_re]; ring
  · simp [quadInt_im]; ring

lemma isQuadInt_sub {D : ℤ} {z w : ℂ} (hz : IsQuadInt D z) (hw : IsQuadInt D w) :
    IsQuadInt D (z - w) := by
  rw [sub_eq_add_neg]
  exact isQuadInt_add hz (isQuadInt_neg hw)

lemma isQuadInt_mul {D : ℤ} (hD : IsQuadDisc D) {z w : ℂ}
    (hz : IsQuadInt D z) (hw : IsQuadInt D w) :
    IsQuadInt D (z * w) := by
  rcases hz with ⟨a₁, b₁, ⟨k₁, hk₁⟩, rfl⟩
  rcases hw with ⟨a₂, b₂, ⟨k₂, hk₂⟩, rfl⟩
  have hnonneg : (0 : ℝ) ≤ -(D : ℝ) := by
    have : (D : ℝ) ≤ 0 := by exact_mod_cast le_of_lt hD.1
    linarith
  have hsq : Real.sqrt (-(D : ℝ)) * Real.sqrt (-(D : ℝ)) = -(D : ℝ) :=
    Real.mul_self_sqrt hnonneg
  rcases hD.2 with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- `D = 4 * m`, so `a₁ = 2 * (k₁ + 2 * m * b₁)` and `a₂ = 2 * (k₂ + 2 * m * b₂)`
    set c₁ := k₁ + 2 * m * b₁
    set c₂ := k₂ + 2 * m * b₂
    have ha₁ : a₁ = 2 * c₁ := by dsimp only [c₁]; linear_combination hk₁ + b₁ * hm
    have ha₂ : a₂ = 2 * c₂ := by dsimp only [c₂]; linear_combination hk₂ + b₂ * hm
    refine ⟨2 * (c₁ * c₂ + m * b₁ * b₂), c₁ * b₂ + c₂ * b₁,
      ⟨c₁ * c₂ + m * b₁ * b₂ - 2 * m * (c₁ * b₂ + c₂ * b₁), by
        rw [hm]; ring⟩,
      Complex.ext ?_ ?_⟩
    · simp only [Complex.mul_re, quadInt_re, quadInt_im]
      have hc₁ : (a₁ : ℝ) = 2 * (c₁ : ℝ) := by exact_mod_cast ha₁
      have hc₂ : (a₂ : ℝ) = 2 * (c₂ : ℝ) := by exact_mod_cast ha₂
      have hmR : (D : ℝ) = 4 * (m : ℝ) := by exact_mod_cast hm
      rw [hc₁, hc₂]
      calc
        2 * (c₁ : ℝ) / 2 * (2 * (c₂ : ℝ) / 2) -
            (b₁ : ℝ) * Real.sqrt (-(D : ℝ)) / 2 *
              ((b₂ : ℝ) * Real.sqrt (-(D : ℝ)) / 2)
          = (c₁ : ℝ) * (c₂ : ℝ) -
              (b₁ : ℝ) * (b₂ : ℝ) *
                (Real.sqrt (-(D : ℝ)) * Real.sqrt (-(D : ℝ))) / 4 := by ring
        _ = (c₁ : ℝ) * (c₂ : ℝ) + (m : ℝ) * (b₁ : ℝ) * (b₂ : ℝ) := by
              rw [hsq, hmR]; ring
        _ = ((2 * (c₁ * c₂ + m * b₁ * b₂) : ℤ) : ℝ) / 2 := by push_cast; ring
    · simp only [Complex.mul_im, quadInt_re, quadInt_im]
      have hc₁ : (a₁ : ℝ) = 2 * (c₁ : ℝ) := by exact_mod_cast ha₁
      have hc₂ : (a₂ : ℝ) = 2 * (c₂ : ℝ) := by exact_mod_cast ha₂
      rw [hc₁, hc₂]
      push_cast; ring
  · -- `D = 4 * m + 1`
    have hDm : D = 4 * m + 1 := by linarith
    set c₁ := k₁ + 2 * m * b₁
    set c₂ := k₂ + 2 * m * b₂
    have ha₁ : a₁ = b₁ + 2 * c₁ := by
      dsimp only [c₁]; linear_combination hk₁ + b₁ * hDm
    have ha₂ : a₂ = b₂ + 2 * c₂ := by
      dsimp only [c₂]; linear_combination hk₂ + b₂ * hDm
    refine ⟨2 * c₁ * c₂ + c₁ * b₂ + c₂ * b₁ + (2 * m + 1) * b₁ * b₂,
      b₁ * b₂ + c₁ * b₂ + c₂ * b₁,
      ⟨c₁ * c₂ - m * b₁ * b₂ - 2 * m * (c₁ * b₂ + c₂ * b₁), by
        rw [hDm]; ring⟩,
      Complex.ext ?_ ?_⟩
    · simp only [Complex.mul_re, quadInt_re, quadInt_im]
      have hc₁ : (a₁ : ℝ) = (b₁ : ℝ) + 2 * (c₁ : ℝ) := by exact_mod_cast ha₁
      have hc₂ : (a₂ : ℝ) = (b₂ : ℝ) + 2 * (c₂ : ℝ) := by exact_mod_cast ha₂
      have hmR : (D : ℝ) = 4 * (m : ℝ) + 1 := by exact_mod_cast hDm
      rw [hc₁, hc₂]
      calc
        ((b₁ : ℝ) + 2 * (c₁ : ℝ)) / 2 * (((b₂ : ℝ) + 2 * (c₂ : ℝ)) / 2) -
            (b₁ : ℝ) * Real.sqrt (-(D : ℝ)) / 2 *
              ((b₂ : ℝ) * Real.sqrt (-(D : ℝ)) / 2)
          = (((b₁ : ℝ) + 2 * (c₁ : ℝ)) * ((b₂ : ℝ) + 2 * (c₂ : ℝ)) -
              (b₁ : ℝ) * (b₂ : ℝ) *
                (Real.sqrt (-(D : ℝ)) * Real.sqrt (-(D : ℝ)))) / 4 := by ring
        _ = ((2 * c₁ * c₂ + c₁ * b₂ + c₂ * b₁ +
              (2 * m + 1) * b₁ * b₂ : ℤ) : ℝ) / 2 := by
              rw [hsq, hmR]; push_cast; ring
    · simp only [Complex.mul_im, quadInt_re, quadInt_im]
      have hc₁ : (a₁ : ℝ) = (b₁ : ℝ) + 2 * (c₁ : ℝ) := by exact_mod_cast ha₁
      have hc₂ : (a₂ : ℝ) = (b₂ : ℝ) + 2 * (c₂ : ℝ) := by exact_mod_cast ha₂
      rw [hc₁, hc₂]
      push_cast; ring

/-! ### Non-real norm bound for `D ≤ -15` -/

lemma quadInt_norm_ge_two_part1 (D : ℤ) (hD : IsQuadDisc D) (hle : D ≤ -15)
    (a b : ℤ) (h2 : 2 ∣ (a - b * D)) (hb : b ≠ 0) :
    16 ≤ a ^ 2 - D * b ^ 2 ∧
      (4 : ℝ) ≤ ‖quadInt D a b‖ ^ 2 ∧
      (2 : ℝ) ≤ ‖quadInt D a b‖ := by
  have hge16 : 16 ≤ a ^ 2 - D * b ^ 2 := by
    have hb2 : 1 ≤ b ^ 2 := by
      rcases lt_or_gt_of_ne hb with h | h <;> nlinarith
    rcases hD.2 with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hD16 : D ≤ -16 := by omega
      nlinarith
    · rcases Int.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hk : k ≠ 0 := by intro h; subst h; exact hb rfl
        have hk2 : 1 ≤ k ^ 2 := by rcases lt_or_gt_of_ne hk with h | h <;> nlinarith
        nlinarith
      · have ha1 : 1 ≤ a ^ 2 := by
          rcases Int.even_or_odd a with ⟨s, rfl⟩ | ⟨s, rfl⟩
          · exfalso
            rcases h2 with ⟨t, ht⟩
            have hDm : D = 4 * m + 1 := by omega
            have hpar : 2 * (s - 2 * (2 * k + 1) * m - k - t) = 1 := by
              linear_combination ht + (2 * k + 1) * hDm
            omega
          · have hne : 2 * s + 1 ≠ 0 := by omega
            rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
        nlinarith
  have hnormSq : (4 : ℝ) ≤ ‖quadInt D a b‖ ^ 2 := by
    rw [quadInt_normSq (le_of_lt hD.1)]
    have hge16R : (16 : ℝ) ≤ (a : ℝ) ^ 2 - (D : ℝ) * (b : ℝ) ^ 2 := by
      exact_mod_cast hge16
    linarith
  have hnorm : (2 : ℝ) ≤ ‖quadInt D a b‖ := by
    nlinarith [norm_nonneg (quadInt D a b)]
  exact ⟨hge16, hnormSq, hnorm⟩

lemma fundamentalNegDisc_le_neg15_iff (D : ℤ) (hD : IsFundamentalNegDisc D) :
    IsQuadDisc D ∧ (D ≤ -15 ↔ D ∉ exceptionalDiscs) := by
  have hDlt : D < 0 := hD.1
  have hquad : IsQuadDisc D := by
    refine ⟨hDlt, ?_⟩
    rcases hD.2 with ⟨h1, _⟩ | ⟨h4, _, _⟩
    · exact Or.inr h1
    · exact Or.inl h4
  refine ⟨hquad, ?_⟩
  constructor
  · intro hle hmem
    simp only [exceptionalDiscs, Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  · intro hnot
    by_contra hgt
    push Not at hgt
    simp only [exceptionalDiscs, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rcases hD.2 with ⟨⟨m, hm⟩, _⟩ | ⟨⟨m, hm⟩, _, hmod⟩
    · omega
    · have hdiv : D / 4 = m := by omega
      rw [hdiv] at hmod
      rcases hmod with ⟨k, hk⟩ | ⟨k, hk⟩ <;> omega

/-- For `IsQuadDisc D` and `D ≤ -15`, every `quadInt D a b` with `2 ∣ (a - b * D)` and `b ≠ 0`
satisfies `16 ≤ a ^ 2 - D * b ^ 2`, `4 ≤ ‖quadInt D a b‖ ^ 2`, and
`2 ≤ ‖quadInt D a b‖`; every `IsFundamentalNegDisc D` satisfies `IsQuadDisc D` and
`D ≤ -15 ↔ D ∉ exceptionalDiscs`. -/
theorem quadInt_norm_ge_two_of_le_neg15 :
    (∀ D : ℤ, IsQuadDisc D → D ≤ -15 →
      ∀ a b : ℤ, 2 ∣ (a - b * D) → b ≠ 0 →
        16 ≤ a ^ 2 - D * b ^ 2 ∧
          (4 : ℝ) ≤ ‖quadInt D a b‖ ^ 2 ∧
          (2 : ℝ) ≤ ‖quadInt D a b‖) ∧
    (∀ D : ℤ, IsFundamentalNegDisc D →
      IsQuadDisc D ∧ (D ≤ -15 ↔ D ∉ exceptionalDiscs)) :=
  ⟨quadInt_norm_ge_two_part1, fundamentalNegDisc_le_neg15_iff⟩

/-! ### Five exceptional non-real witnesses -/

private lemma squarefree_neg_int {n : ℤ} (hn : Squarefree n) : Squarefree (-n) :=
  fun x hx ↦ hn x (dvd_neg.mp hx)

private lemma squarefree_neg_prime {p : ℕ} (hp : Nat.Prime p) : Squarefree (-(p : ℤ)) := by
  intro x hx
  have hxd : x * x ∣ (p : ℤ) := dvd_neg.mp hx
  have hnat : x.natAbs * x.natAbs ∣ p := by
    have := Int.natAbs_dvd_natAbs.mpr hxd
    simpa [Int.natAbs_mul] using this
  have h1 : x.natAbs = 1 := by
    rcases hp.eq_one_or_self_of_dvd x.natAbs (dvd_trans (dvd_mul_right _ _) hnat) with h | h
    · exact h
    · rw [h] at hnat
      have hle : p * p ≤ p := Nat.le_of_dvd hp.pos hnat
      nlinarith [hp.two_le]
  exact Int.isUnit_iff_natAbs_eq.mpr h1

private lemma squarefree_neg_one : Squarefree (-1 : ℤ) :=
  squarefree_neg_int squarefree_one

/-- Explicit non-real elements of `IsQuadInt D` for `D ∈ {-3, -4, -7, -8, -11}` with squared
norms `1`, `1`, `2`, `2`, and `3`. -/
theorem exceptional_nonreal_witnesses :
    (IsFundamentalNegDisc (-3) ∧ IsQuadInt (-3) (quadInt (-3) 1 1) ∧
      (quadInt (-3) 1 1).im ≠ 0 ∧ ‖quadInt (-3) 1 1‖ ^ 2 = (1 : ℝ)) ∧
    (IsFundamentalNegDisc (-4) ∧ IsQuadInt (-4) (quadInt (-4) 0 1) ∧
      (quadInt (-4) 0 1).im ≠ 0 ∧ ‖quadInt (-4) 0 1‖ ^ 2 = (1 : ℝ)) ∧
    (IsFundamentalNegDisc (-7) ∧ IsQuadInt (-7) (quadInt (-7) 1 1) ∧
      (quadInt (-7) 1 1).im ≠ 0 ∧ ‖quadInt (-7) 1 1‖ ^ 2 = (2 : ℝ)) ∧
    (IsFundamentalNegDisc (-8) ∧ IsQuadInt (-8) (quadInt (-8) 0 1) ∧
      (quadInt (-8) 0 1).im ≠ 0 ∧ ‖quadInt (-8) 0 1‖ ^ 2 = (2 : ℝ)) ∧
    (IsFundamentalNegDisc (-11) ∧ IsQuadInt (-11) (quadInt (-11) 1 1) ∧
      (quadInt (-11) 1 1).im ≠ 0 ∧ ‖quadInt (-11) 1 1‖ ^ 2 = (3 : ℝ)) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩⟩
  -- D = -3
  · exact ⟨by norm_num,
      Or.inl ⟨⟨-1, by norm_num⟩, squarefree_neg_prime (p := 3) (by decide)⟩⟩
  · exact ⟨1, 1, ⟨2, by norm_num⟩, rfl⟩
  · exact (quadInt_im_ne_zero_iff (by norm_num) 1 1).mpr (by norm_num)
  · rw [quadInt_normSq (by norm_num)]; norm_num
  -- D = -4
  · exact ⟨by norm_num,
      Or.inr ⟨⟨-1, by norm_num⟩, squarefree_neg_one, Or.inr ⟨-1, by norm_num⟩⟩⟩
  · exact ⟨0, 1, ⟨2, by norm_num⟩, rfl⟩
  · exact (quadInt_im_ne_zero_iff (by norm_num) 0 1).mpr (by norm_num)
  · rw [quadInt_normSq (by norm_num)]; norm_num
  -- D = -7
  · exact ⟨by norm_num,
      Or.inl ⟨⟨-2, by norm_num⟩, squarefree_neg_prime (p := 7) (by decide)⟩⟩
  · exact ⟨1, 1, ⟨4, by norm_num⟩, rfl⟩
  · exact (quadInt_im_ne_zero_iff (by norm_num) 1 1).mpr (by norm_num)
  · rw [quadInt_normSq (by norm_num)]; norm_num
  -- D = -8
  · exact ⟨by norm_num, Or.inr ⟨⟨-2, by norm_num⟩,
      show Squarefree (-2 : ℤ) from squarefree_neg_prime (p := 2) (by decide),
      Or.inl ⟨-1, by norm_num⟩⟩⟩
  · exact ⟨0, 1, ⟨4, by norm_num⟩, rfl⟩
  · exact (quadInt_im_ne_zero_iff (by norm_num) 0 1).mpr (by norm_num)
  · rw [quadInt_normSq (by norm_num)]; norm_num
  -- D = -11
  · exact ⟨by norm_num,
      Or.inl ⟨⟨-3, by norm_num⟩, squarefree_neg_prime (p := 11) (by decide)⟩⟩
  · exact ⟨1, 1, ⟨6, by norm_num⟩, rfl⟩
  · exact (quadInt_im_ne_zero_iff (by norm_num) 1 1).mpr (by norm_num)
  · rw [quadInt_normSq (by norm_num)]; norm_num

/-! ### Characterization for fundamental negative discriminants -/

/-- For `IsFundamentalNegDisc D`, every non-real element of `IsQuadInt D` has norm at least `2`
if and only if `D ∉ exceptionalDiscs`. -/
theorem fundamentalNegDisc_nonreal_norm_ge_two_iff (D : ℤ) (hD : IsFundamentalNegDisc D) :
    (∀ z : ℂ, IsQuadInt D z → z.im ≠ 0 → (2 : ℝ) ≤ ‖z‖) ↔
      D ∉ exceptionalDiscs := by
  have ⟨hquad, hle_iff⟩ := fundamentalNegDisc_le_neg15_iff D hD
  constructor
  · intro hall hmem
    have ⟨w3, w4, w7, w8, w11⟩ := exceptional_nonreal_witnesses
    simp only [exceptionalDiscs, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · have h2 := hall _ w3.2.1 w3.2.2.1
      nlinarith [w3.2.2.2]
    · have h2 := hall _ w4.2.1 w4.2.2.1
      nlinarith [w4.2.2.2]
    · have h2 := hall _ w7.2.1 w7.2.2.1
      nlinarith [w7.2.2.2]
    · have h2 := hall _ w8.2.1 w8.2.2.1
      nlinarith [w8.2.2.2]
    · have h2 := hall _ w11.2.1 w11.2.2.1
      nlinarith [w11.2.2.2]
  · intro hnot z hz him
    have hle : D ≤ -15 := hle_iff.mpr hnot
    rcases hz with ⟨a, b, h2, rfl⟩
    have hb : b ≠ 0 := (quadInt_im_ne_zero_iff hD.1 a b).mp him
    exact (quadInt_norm_ge_two_part1 D hquad hle a b h2 hb).2.2

end KRDiffuse.NormBound
