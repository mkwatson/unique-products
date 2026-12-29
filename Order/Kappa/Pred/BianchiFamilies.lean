/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Kappa.Pred.CapacityLaw

import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact capacity spectrum on three infinite families of Bianchi lattices (Part 3)

Proves Theorems 7–10 of `KappaPred/Statement.lean`:
* Elementary Lagrange-identity obstructions ruling out `Q₈` when `d % 8 = 7` and `Dic₃` when
  `d % 3 = 2`.
* **Theorem 7** (`KappaPred.BianchiFamilies.bianchi_capacity_mod24_eq_three`): for `d % 24 = 23`,
  `κ(PSL₂(𝒪_d)) = 3` and `κ(SL₂(𝒪_d)) = 6`.
* **Theorem 8** (`KappaPred.BianchiFamilies.bianchi_mod24_diffuse_index_gap`): for `d % 24 = 23`,
  every finite-index diffuse subgroup `H ≤ PSL₂(𝒪_d)` satisfies `6 ≤ H.index`.
* **Theorem 9** (`KappaPred.BianchiFamilies.bianchi_capacity_s3_family`): for `m ≥ 1` and
  `d = 16 m² + 16 m + 7`, `κ(PSL₂(𝒪_d)) = 6` and `κ(SL₂(𝒪_d)) = 12`.
* **Theorem 10** (`KappaPred.BianchiFamilies.bianchi_capacity_a4_family`): for `r : ℕ` and
  `d = 12 r² + 28 r + 19`, `κ(PSL₂(𝒪_d)) = 12` and `κ(SL₂(𝒪_d)) = 24`.
-/

@[expose] public section

namespace KappaPred.BianchiFamilies

open Collision Matrix SL2FiniteGroups BianchiRing TraceGram

/-! ### Elementary modular descent obstructions -/

/-- No integer of the form `4 ^ k * m` with `m % 8 = 7` is a sum of three integer squares. -/
lemma not_sum_three_sq_four_pow_mul_mod8_seven (k : ℕ) :
    ∀ (m : ℕ) (w₁ w₂ w₃ : ℤ), m % 8 = 7 → w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2 ≠ (4 ^ k * m : ℕ) := by
  induction k with
  | zero =>
    intro m w₁ w₂ w₃ hm heq
    have hmod : (w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2) % 8 = 7 := by omega
    have hcheck : ∀ a b c : Fin 8, (a.val ^ 2 + b.val ^ 2 + c.val ^ 2) % 8 ≠ 7 := by decide
    have ha : (w₁ % 8).toNat < 8 := by omega
    have hb : (w₂ % 8).toNat < 8 := by omega
    have hc : (w₃ % 8).toNat < 8 := by omega
    have h1 : w₁ ^ 2 % 8 = (w₁ % 8) ^ 2 % 8 := by rw [sq, sq, Int.mul_emod]
    have h2 : w₂ ^ 2 % 8 = (w₂ % 8) ^ 2 % 8 := by rw [sq, sq, Int.mul_emod]
    have h3 : w₃ ^ 2 % 8 = (w₃ % 8) ^ 2 % 8 := by rw [sq, sq, Int.mul_emod]
    have heq8 : ((w₁ % 8).toNat ^ 2 + (w₂ % 8).toNat ^ 2 + (w₃ % 8).toNat ^ 2) % 8 = 7 := by
      have ha' : ((w₁ % 8).toNat : ℤ) = w₁ % 8 := Int.toNat_of_nonneg (by omega)
      have hb' : ((w₂ % 8).toNat : ℤ) = w₂ % 8 := Int.toNat_of_nonneg (by omega)
      have hc' : ((w₃ % 8).toNat : ℤ) = w₃ % 8 := Int.toNat_of_nonneg (by omega)
      have hZ : (((w₁ % 8).toNat ^ 2 + (w₂ % 8).toNat ^ 2 +
          (w₃ % 8).toNat ^ 2 : ℕ) : ℤ) % 8 = 7 := by
        push_cast; rw [ha', hb', hc']
        have : ((w₁ % 8) ^ 2 + (w₂ % 8) ^ 2 + (w₃ % 8) ^ 2) % 8 =
            (w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2) % 8 := by
          have hadd : ∀ a b : ℤ, (a + b) % 8 = (a % 8 + b % 8) % 8 :=
            fun a b ↦ Int.add_emod a b 8
          rw [hadd, hadd ((w₁ % 8) ^ 2), ← h1, ← h2, ← h3, ← hadd (w₁ ^ 2), ← hadd]
        rw [this, hmod]
      exact_mod_cast hZ
    exact hcheck ⟨(w₁ % 8).toNat, ha⟩ ⟨(w₂ % 8).toNat, hb⟩ ⟨(w₃ % 8).toNat, hc⟩ heq8
  | succ k ih =>
    intro m w₁ w₂ w₃ hm heq
    have h4eq : (4 ^ (k + 1) * m : ℕ) = 4 * (4 ^ k * m) := by rw [pow_succ']; ring
    have h4 : (w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2) % 4 = 0 := by
      rw [heq, h4eq]; push_cast; omega
    have heven : w₁ % 2 = 0 ∧ w₂ % 2 = 0 ∧ w₃ % 2 = 0 := by
      have hsq4 : ∀ x : ℤ, x ^ 2 % 4 = if x % 2 = 0 then 0 else 1 := fun x ↦ by
        have hrem : x % 2 = 0 ∨ x % 2 = 1 := by omega
        rcases hrem with h0 | h1
        · rw [h0]; simp only [↓reduceIte]
          have hx : x = 2 * (x / 2) := by omega
          rw [hx]; ring_nf; omega
        · rw [h1]; simp only [one_ne_zero, ↓reduceIte]
          have hx : x = 2 * (x / 2) + 1 := by omega
          rw [hx]; ring_nf; omega
      have h1 := hsq4 w₁; have h2 := hsq4 w₂; have h3 := hsq4 w₃
      by_cases e1 : w₁ % 2 = 0 <;> by_cases e2 : w₂ % 2 = 0 <;> by_cases e3 : w₃ % 2 = 0 <;>
        simp [e1, e2, e3] at h1 h2 h3 <;> omega
    refine ih m (w₁ / 2) (w₂ / 2) (w₃ / 2) hm ?_
    have h1 : w₁ = 2 * (w₁ / 2) := by omega
    have h2 : w₂ = 2 * (w₂ / 2) := by omega
    have h3 : w₃ = 2 * (w₃ / 2) := by omega
    rw [h4eq] at heq; push_cast at heq ⊢
    rw [h1, h2, h3] at heq
    linarith

/-- Extract the odd part of any positive natural number: `S = 2 ^ k * s` with `s % 2 = 1`. -/
lemma exists_two_pow_mul_odd (S : ℕ) (hS : 0 < S) :
    ∃ k s : ℕ, s % 2 = 1 ∧ S = 2 ^ k * s := by
  induction S using Nat.strong_induction_on with
  | h S ih =>
    by_cases h2 : S % 2 = 1
    · exact ⟨0, S, h2, by simp⟩
    · have hpos : 0 < S / 2 := by omega
      have hlt : S / 2 < S := by omega
      obtain ⟨k, s, hs, heq⟩ := ih (S / 2) hlt hpos
      refine ⟨k + 1, s, hs, ?_⟩
      rw [pow_succ', mul_assoc, ← heq]; omega

/-- No integer of the form `9 ^ k * m` with `m % 3 = 2` equals
`w₀ ^ 2 + 3 * w₁ ^ 2 + 3 * w₂ ^ 2`. -/
lemma not_weighted_sq_nine_pow_mul_mod3_two (k : ℕ) :
    ∀ (m : ℕ) (w₀ w₁ w₂ : ℤ), m % 3 = 2 →
      w₀ ^ 2 + 3 * w₁ ^ 2 + 3 * w₂ ^ 2 ≠ (9 ^ k * m : ℕ) := by
  have hsq3 : ∀ x : ℤ, x ^ 2 % 3 = if x % 3 = 0 then 0 else 1 := fun x ↦ by
    have hrem : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases hrem with h0 | h1 | h2
    · rw [h0]; simp only [↓reduceIte]
      have hx : x = 3 * (x / 3) := by omega
      rw [hx]; ring_nf; omega
    · rw [h1]; simp only [one_ne_zero, ↓reduceIte]
      have hx : x = 3 * (x / 3) + 1 := by omega
      rw [hx]; ring_nf; omega
    · rw [h2]; simp only [show (2 : ℤ) ≠ 0 by decide, ↓reduceIte]
      have hx : x = 3 * (x / 3) + 2 := by omega
      rw [hx]; ring_nf; omega
  induction k with
  | zero =>
    intro m w₀ w₁ w₂ hm heq
    have hmod : w₀ ^ 2 % 3 = 2 := by omega
    have hs := hsq3 w₀
    split_ifs at hs <;> omega
  | succ k ih =>
    intro m w₀ w₁ w₂ hm heq
    have h9eq : (9 ^ (k + 1) * m : ℕ) = 9 * (9 ^ k * m) := by rw [pow_succ']; ring
    have hw0_3 : w₀ % 3 = 0 := by
      have hmod : w₀ ^ 2 % 3 = 0 := by rw [h9eq] at heq; push_cast at heq; omega
      have hs := hsq3 w₀
      by_contra hne
      simp [hne] at hs; omega
    have hw0_eq : w₀ = 3 * (w₀ / 3) := by omega
    have hdiv3 : 3 * (w₀ / 3) ^ 2 + w₁ ^ 2 + w₂ ^ 2 = 3 * ((9 ^ k * m : ℕ) : ℤ) := by
      rw [h9eq] at heq; push_cast at heq ⊢; rw [hw0_eq] at heq; linarith
    have hw12_3 : w₁ % 3 = 0 ∧ w₂ % 3 = 0 := by
      have h1 := hsq3 w₁; have h2 := hsq3 w₂
      have hmod : (w₁ ^ 2 + w₂ ^ 2) % 3 = 0 := by omega
      by_cases e1 : w₁ % 3 = 0 <;> by_cases e2 : w₂ % 3 = 0 <;>
        simp [e1, e2] at h1 h2 <;> omega
    refine ih m (w₀ / 3) (w₁ / 3) (w₂ / 3) hm ?_
    have hw1_eq : w₁ = 3 * (w₁ / 3) := by omega
    have hw2_eq : w₂ = 3 * (w₂ / 3) := by omega
    rw [hw1_eq, hw2_eq] at hdiv3
    linarith

/-- Extract the coprime-to-3 part of any positive natural number: `S = 3 ^ k * s` with
`s % 3 ≠ 0`. -/
lemma exists_three_pow_mul_coprime (S : ℕ) (hS : 0 < S) :
    ∃ k s : ℕ, s % 3 ≠ 0 ∧ S = 3 ^ k * s := by
  induction S using Nat.strong_induction_on with
  | h S ih =>
    by_cases h3 : S % 3 ≠ 0
    · exact ⟨0, S, h3, by simp⟩
    · have hpos : 0 < S / 3 := by omega
      have hlt : S / 3 < S := by omega
      obtain ⟨k, s, hs, heq⟩ := ih (S / 3) hlt hpos
      refine ⟨k + 1, s, hs, ?_⟩
      rw [pow_succ', mul_assoc, ← heq]; omega

/-- Helper: if `d ≠ 3 * b ^ 2` for all `b : ℕ`, then `d * q ^ 2 ≠ 3` for all `q : ℚ`. -/
private lemma not_three_mul_rat_sq_of_forall_nat {d : ℕ} (h : ∀ b : ℕ, d ≠ 3 * b ^ 2) :
    ∀ q : ℚ, (d : ℚ) * q ^ 2 ≠ 3 := by
  intro q hq
  have hnum : d * q.num.natAbs ^ 2 = 3 * q.den ^ 2 := by
    have hq' : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    rw [hq', div_pow] at hq
    field_simp [hden] at hq
    have hZ : (d : ℤ) * q.num ^ 2 = (q.den : ℤ) ^ 2 * 3 := by exact_mod_cast hq
    have hN := congrArg Int.natAbs hZ
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
      show Int.natAbs (3 : ℤ) = 3 from rfl] at hN
    exact hN.trans (mul_comm _ _)
  have hcop : Nat.Coprime (q.num.natAbs ^ 2) (q.den ^ 2) := q.reduced.pow 2 2
  have ha_dvd : q.num.natAbs ^ 2 ∣ 3 :=
    hcop.dvd_of_dvd_mul_right ⟨d, by rw [← hnum, mul_comm]⟩
  have ha1 : q.num.natAbs = 1 := by
    have hle : q.num.natAbs ^ 2 ≤ 3 := Nat.le_of_dvd (by decide) ha_dvd
    have hpos : 0 < q.num.natAbs := by
      by_contra h0; have : q.num.natAbs = 0 := by omega
      rw [this, zero_pow (by decide), mul_zero] at hnum
      exact q.den_nz (by nlinarith)
    nlinarith
  rw [ha1, one_pow, mul_one] at hnum
  exact h q.den hnum

/-! ### Clearing denominators for ternary quadratic equations in `bianchiField d` -/

/-- Any triple `(X, Y, Z)` in `bianchiField d` (`1 ≤ d`) can be scaled by a positive integer `D`
into `ℤ + ℤ · √(-d)`. -/
private lemma clear_denom_triple {d : ℕ} (hd : 1 ≤ d) (X Y Z : bianchiField d) :
    ∃ (D : ℕ) (u₁ v₁ u₂ v₂ u₃ v₃ : ℤ), 0 < D ∧
      (D : ℂ) * (X : ℂ) = (u₁ : ℂ) + (v₁ : ℂ) * ((Real.sqrt (d : ℝ) : ℂ) * Complex.I) ∧
      (D : ℂ) * (Y : ℂ) = (u₂ : ℂ) + (v₂ : ℂ) * ((Real.sqrt (d : ℝ) : ℂ) * Complex.I) ∧
      (D : ℂ) * (Z : ℂ) = (u₃ : ℂ) + (v₃ : ℂ) * ((Real.sqrt (d : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨p₁, q₁, hX⟩ := mem_bianchiField_subset hd X.2
  obtain ⟨p₂, q₂, hY⟩ := mem_bianchiField_subset hd Y.2
  obtain ⟨p₃, q₃, hZ⟩ := mem_bianchiField_subset hd Z.2
  let D : ℕ := p₁.den * q₁.den * p₂.den * q₂.den * p₃.den * q₃.den
  have hDpos : 0 < D := by
    have := p₁.den_pos; have := q₁.den_pos; have := p₂.den_pos
    have := q₂.den_pos; have := p₃.den_pos; have := q₃.den_pos
    positivity
  have hmul_int : ∀ r : ℚ, r.den ∣ D → ∃ z : ℤ, (D : ℂ) * (r : ℂ) = (z : ℂ) := by
    intro r hr
    obtain ⟨k, hk⟩ := hr
    refine ⟨(k : ℤ) * r.num, ?_⟩
    have hr' : (r : ℂ) = (r.num : ℂ) / (r.den : ℂ) := by
      have := (Rat.num_div_den r).symm
      exact_mod_cast this
    have hden_ne : (r.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    rw [hk, hr']; push_cast; field_simp [hden_ne]
  obtain ⟨u₁, hu₁⟩ := hmul_int p₁ ⟨q₁.den * p₂.den * q₂.den * p₃.den * q₃.den, by dsimp [D]; ring⟩
  obtain ⟨v₁, hv₁⟩ := hmul_int q₁ ⟨p₁.den * p₂.den * q₂.den * p₃.den * q₃.den, by dsimp [D]; ring⟩
  obtain ⟨u₂, hu₂⟩ := hmul_int p₂ ⟨p₁.den * q₁.den * q₂.den * p₃.den * q₃.den, by dsimp [D]; ring⟩
  obtain ⟨v₂, hv₂⟩ := hmul_int q₂ ⟨p₁.den * q₁.den * p₂.den * p₃.den * q₃.den, by dsimp [D]; ring⟩
  obtain ⟨u₃, hu₃⟩ := hmul_int p₃ ⟨p₁.den * q₁.den * p₂.den * q₂.den * q₃.den, by dsimp [D]; ring⟩
  obtain ⟨v₃, hv₃⟩ := hmul_int q₃ ⟨p₁.den * q₁.den * p₂.den * q₂.den * p₃.den, by dsimp [D]; ring⟩
  refine ⟨D, u₁, v₁, u₂, v₂, u₃, v₃, hDpos, ?_, ?_, ?_⟩
  · rw [hX, mul_add, hu₁, ← mul_assoc, hv₁]
  · rw [hY, mul_add, hu₂, ← mul_assoc, hv₂]
  · rw [hZ, mul_add, hu₃, ← mul_assoc, hv₃]

/-- When `d % 8 = 7`, `bianchiField d` contains no square root of `-1`. -/
private lemma no_sqrt_neg_one_in_bianchiField_mod8_seven {d : ℕ} (hd8 : d % 8 = 7)
    (a : bianchiField d) : a ^ 2 ≠ -1 := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd1)
  intro ha2K
  have ha2 : (a : ℂ) ^ 2 = (-1 : ℂ) := by
    have hC := congrArg (Subtype.val : bianchiField d → ℂ) ha2K
    simpa using hC
  obtain ⟨p, q, hpq⟩ := mem_bianchiField_subset hd1 a.2
  rw [hpq] at ha2
  have hsd2 : ((Real.sqrt (d : ℝ) : ℂ) * Complex.I) ^ 2 = -(d : ℂ) := by
    have hsqrt : ((Real.sqrt (d : ℝ) : ℂ)) ^ 2 = (d : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg d), Complex.ofReal_natCast]
    calc ((Real.sqrt (d : ℝ) : ℂ) * Complex.I) ^ 2
        = (Real.sqrt (d : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 := mul_pow _ _ 2
      _ = (d : ℂ) * (-1) := by rw [hsqrt, Complex.I_sq]
      _ = -(d : ℂ) := by ring
  have hexp : ((p : ℂ) + (q : ℂ) * ((Real.sqrt (d : ℝ) : ℂ) * Complex.I)) ^ 2 =
      (((p ^ 2 - (d : ℚ) * q ^ 2 : ℚ) : ℂ)) +
        (((2 * p * q : ℚ) : ℝ) * Real.sqrt (d : ℝ) : ℂ) * Complex.I := by
    push_cast; linear_combination (q : ℂ) ^ 2 * hsd2
  rw [hexp] at ha2
  have him := congrArg Complex.im ha2
  have hre := congrArg Complex.re ha2
  simp only [Complex.add_im, Complex.ratCast_im, zero_add, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero,
    Complex.neg_im, Complex.one_im, neg_zero, Complex.add_re, Complex.ratCast_re, Complex.mul_re,
    mul_zero, sub_zero, Complex.neg_re, Complex.one_re] at him hre
  have hpq0 : p = 0 ∨ q = 0 := by
    have h1 : ((2 * p * q : ℚ) : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right hd_pos.ne'
    have h2 : (2 : ℚ) * p * q = 0 := by exact_mod_cast h1
    rcases mul_eq_zero.mp h2 with h2p | hq
    · exact Or.inl ((mul_eq_zero.mp h2p).resolve_left (by norm_num))
    · exact Or.inr hq
  have hreQ : p ^ 2 - (d : ℚ) * q ^ 2 = -1 := by exact_mod_cast hre
  rcases hpq0 with rfl | rfl
  · have hdq : (d : ℚ) * q ^ 2 = 1 := by linarith
    have hnum : d * q.num.natAbs ^ 2 = q.den ^ 2 := by
      have hq' : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      rw [hq', div_pow] at hdq
      field_simp [hden] at hdq
      have hZ : (d : ℤ) * q.num ^ 2 = (q.den : ℤ) ^ 2 := by exact_mod_cast hdq
      have hN := congrArg Int.natAbs hZ
      simpa [Int.natAbs_mul, Int.natAbs_pow] using hN
    have hcop : Nat.Coprime (q.num.natAbs ^ 2) (q.den ^ 2) := q.reduced.pow 2 2
    have ha1 : q.num.natAbs = 1 := by
      have hdvd : q.num.natAbs ^ 2 ∣ 1 :=
        hcop.dvd_of_dvd_mul_right
          (show q.num.natAbs ^ 2 ∣ 1 * q.den ^ 2 from ⟨d, by rw [one_mul, ← hnum, mul_comm]⟩)
      have hle : q.num.natAbs ^ 2 ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one hdvd
      have hpos : 0 < q.num.natAbs := by
        by_contra h0; have : q.num.natAbs = 0 := by omega
        rw [this, zero_pow (by decide), mul_zero] at hnum
        exact q.den_nz (by nlinarith)
      nlinarith
    rw [ha1, one_pow, mul_one] at hnum
    have hsq8 : ∀ n : ℕ, n ^ 2 % 8 ≠ 7 := fun n ↦ by
      have : (n % 8) < 8 := Nat.mod_lt n (by decide)
      have h1 : n ^ 2 % 8 = (n % 8) ^ 2 % 8 := by rw [sq, sq, Nat.mul_mod]
      rw [h1]; interval_cases (n % 8) <;> decide
    exact hsq8 q.den (by rw [← hnum]; exact hd8)
  · nlinarith [sq_nonneg p]

/-- When `d % 8 = 7`, `X ^ 2 + Y ^ 2 + Z ^ 2 = 0` has only the trivial solution in
`bianchiField d`. -/
private lemma ternary_isotropic_trivial_mod8_seven {d : ℕ} (hd8 : d % 8 = 7)
    (X Y Z : bianchiField d) (hsum0 : X ^ 2 + Y ^ 2 + Z ^ 2 = 0) :
    X = 0 ∧ Y = 0 ∧ Z = 0 := by
  by_contra hne0
  have hd1 : 1 ≤ d := by omega
  have hd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd1)
  obtain ⟨D, u₁, v₁, u₂, v₂, u₃, v₃, hDpos, hDX, hDY, hDZ⟩ := clear_denom_triple hd1 X Y Z
  have hsumC : ((D : ℂ) * X) ^ 2 + ((D : ℂ) * Y) ^ 2 + ((D : ℂ) * Z) ^ 2 = 0 := by
    have hC : (X : ℂ) ^ 2 + (Y : ℂ) ^ 2 + (Z : ℂ) ^ 2 = 0 := by
      have := congrArg (Subtype.val : bianchiField d → ℂ) hsum0
      simpa using this
    linear_combination (D : ℂ) ^ 2 * hC
  rw [hDX, hDY, hDZ] at hsumC
  have hsd2 : ((Real.sqrt (d : ℝ) : ℂ) * Complex.I) ^ 2 = -(d : ℂ) := by
    have hsqrt : ((Real.sqrt (d : ℝ) : ℂ)) ^ 2 = (d : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg d), Complex.ofReal_natCast]
    calc ((Real.sqrt (d : ℝ) : ℂ) * Complex.I) ^ 2
        = (Real.sqrt (d : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 := mul_pow _ _ 2
      _ = (d : ℂ) * (-1) := by rw [hsqrt, Complex.I_sq]
      _ = -(d : ℂ) := by ring
  have hexp : ((u₁ : ℂ) + (v₁ : ℂ) * ((Real.sqrt (d : ℝ) : ℂ) * Complex.I)) ^ 2 +
      ((u₂ : ℂ) + (v₂ : ℂ) * ((Real.sqrt (d : ℝ) : ℂ) * Complex.I)) ^ 2 +
      ((u₃ : ℂ) + (v₃ : ℂ) * ((Real.sqrt (d : ℝ) : ℂ) * Complex.I)) ^ 2 =
      (((u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 - (d : ℤ) * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) : ℤ) : ℂ)) +
      (((2 * (u₁ * v₁ + u₂ * v₂ + u₃ * v₃) : ℤ) : ℝ) * Real.sqrt (d : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination ((v₁ : ℂ) ^ 2 + (v₂ : ℂ) ^ 2 + (v₃ : ℂ) ^ 2) * hsd2
  rw [hexp] at hsumC
  have hre := congrArg Complex.re hsumC
  have him := congrArg Complex.im hsumC
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.zero_re,
    Complex.add_im, Complex.intCast_im, zero_add, Complex.mul_im, mul_one, zero_mul,
    Complex.zero_im] at hre him
  have hreZ : u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = (d : ℤ) * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) := by
    have : (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 - (d : ℤ) * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) : ℤ) = 0 := by
      exact_mod_cast hre
    linarith
  have himZ : u₁ * v₁ + u₂ * v₂ + u₃ * v₃ = 0 := by
    have h1 : ((2 * (u₁ * v₁ + u₂ * v₂ + u₃ * v₃) : ℤ) : ℝ) = 0 :=
      (mul_eq_zero.mp him).resolve_right hd_pos.ne'
    have h2 : 2 * (u₁ * v₁ + u₂ * v₂ + u₃ * v₃) = 0 := by exact_mod_cast h1
    linarith
  have hS_pos : 0 < v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 := by
    by_contra hle
    have hv0 : v₁ = 0 ∧ v₂ = 0 ∧ v₃ = 0 := by
      have : v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 = 0 := by nlinarith [sq_nonneg v₁, sq_nonneg v₂, sq_nonneg v₃]
      exact ⟨by nlinarith [sq_nonneg v₁, sq_nonneg v₂, sq_nonneg v₃],
        by nlinarith [sq_nonneg v₁, sq_nonneg v₂, sq_nonneg v₃],
        by nlinarith [sq_nonneg v₁, sq_nonneg v₂, sq_nonneg v₃]⟩
    rcases hv0 with ⟨rfl, rfl, rfl⟩
    have hu0' : u₁ = 0 ∧ u₂ = 0 ∧ u₃ = 0 := by
      simp only [zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero] at hreZ
      exact ⟨by nlinarith [sq_nonneg u₁, sq_nonneg u₂, sq_nonneg u₃],
        by nlinarith [sq_nonneg u₁, sq_nonneg u₂, sq_nonneg u₃],
        by nlinarith [sq_nonneg u₁, sq_nonneg u₂, sq_nonneg u₃]⟩
    rcases hu0' with ⟨rfl, rfl, rfl⟩
    have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
    apply hne0
    refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
    · simp only [Int.cast_zero, zero_mul, add_zero] at hDX
      exact (mul_eq_zero.mp hDX).resolve_left hDne
    · simp only [Int.cast_zero, zero_mul, add_zero] at hDY
      exact (mul_eq_zero.mp hDY).resolve_left hDne
    · simp only [Int.cast_zero, zero_mul, add_zero] at hDZ
      exact (mul_eq_zero.mp hDZ).resolve_left hDne
  let S : ℕ := (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2).toNat
  have hS_coe : (S : ℤ) = v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 := Int.toNat_of_nonneg (by omega)
  have hS_nat_pos : 0 < S := by omega
  have hlag : (u₂ * v₃ - u₃ * v₂) ^ 2 + (u₃ * v₁ - u₁ * v₃) ^ 2 + (u₁ * v₂ - u₂ * v₁) ^ 2 =
      ((d * S ^ 2 : ℕ) : ℤ) := by
    push_cast; rw [hS_coe]
    linear_combination (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) * hreZ - (u₁ * v₁ + u₂ * v₂ + u₃ * v₃) * himZ
  obtain ⟨k, s, hs_odd, hS_eq⟩ := exists_two_pow_mul_odd S hS_nat_pos
  have hds8 : (d * s ^ 2) % 8 = 7 := by
    have hs2 : s ^ 2 % 8 = 1 := by
      have : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
      have h1 : s ^ 2 % 8 = (s % 8) ^ 2 % 8 := by rw [sq, sq, Nat.mul_mod]
      rw [h1]; rcases this with h | h | h | h <;> simp [h]
    rw [Nat.mul_mod, hd8, hs2]
  have hdS_eq : d * S ^ 2 = 4 ^ k * (d * s ^ 2) := by
    have h4k : ((2 : ℕ) ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hS_eq, mul_pow, h4k]; ring
  rw [hdS_eq] at hlag
  exact not_sum_three_sq_four_pow_mul_mod8_seven k (d * s ^ 2) _ _ _ hds8 hlag

/-- **Obstruction A (`d % 8 = 7`)**: `SL₂(ℚ(√(-d)))` contains no `Q₈` pair
(`tr(u) = tr(v) = tr(u * v⁻¹) = 0`). -/
theorem no_q8_in_bianchiField_mod8_seven {d : ℕ} (hd8 : d % 8 = 7) :
    ¬ ∃ u v : SL2 (bianchiField d),
      Matrix.trace u.1 = 0 ∧ Matrix.trace v.1 = 0 ∧ Matrix.trace (u * v⁻¹).1 = 0 := by
  rintro ⟨u, v, hu0, hv0, huv0⟩
  set a := u.1 0 0; set b := u.1 0 1; set c := u.1 1 0
  set x := v.1 0 0; set y := v.1 0 1; set z := v.1 1 0
  have hu11 : u.1 1 1 = -a := by
    have : u.1 0 0 + u.1 1 1 = 0 := by simpa [Matrix.trace, Matrix.diag] using hu0
    linear_combination this
  have hv11 : v.1 1 1 = -x := by
    have : v.1 0 0 + v.1 1 1 = 0 := by simpa [Matrix.trace, Matrix.diag] using hv0
    linear_combination this
  have hdet_u : a ^ 2 + b * c = -1 := by
    have h := u.2; rw [Matrix.det_fin_two, hu11] at h; linear_combination -h
  have hdet_v : x ^ 2 + y * z = -1 := by
    have h := v.2; rw [Matrix.det_fin_two, hv11] at h; linear_combination -h
  have htr_uv : 2 * a * x + b * z + c * y = 0 := by
    have h := sl2_fricke u v
    rw [hu0, hv0, huv0, mul_zero, add_zero] at h
    simp only [SpecialLinearGroup.coe_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two, hu11, hv11] at h
    linear_combination h
  have hsum0 : (b * x - a * y) ^ 2 + y ^ 2 + b ^ 2 = 0 := by
    linear_combination b ^ 2 * hdet_v - b * y * htr_uv + y ^ 2 * hdet_u
  obtain ⟨_, _, hb0⟩ := ternary_isotropic_trivial_mod8_seven hd8 (b * x - a * y) y b hsum0
  rw [hb0, zero_mul, add_zero] at hdet_u
  exact no_sqrt_neg_one_in_bianchiField_mod8_seven hd8 a hdet_u

/-- **Obstruction B (`d % 3 = 2`)**: `SL₂(ℚ(√(-d)))` contains no `Dic₃` pair
(`tr(u) = 1, tr(v) = 0, tr(u * v⁻¹) = 0`). -/
theorem no_dic3_in_bianchiField_mod3_two {d : ℕ} (hd3 : d % 3 = 2) :
    ¬ ∃ u v : SL2 (bianchiField d),
      Matrix.trace u.1 = 1 ∧ Matrix.trace v.1 = 0 ∧ Matrix.trace (u * v⁻¹).1 = 0 := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd1)
  have hnot3 : ∀ q : ℚ, (d : ℚ) * q ^ 2 ≠ 3 :=
    not_three_mul_rat_sq_of_forall_nat fun b h ↦ by omega
  have hrigid := bianchiField_isRigidTraceField hd1 hnot3
  rintro ⟨u, v, hu1, hv0, huv0⟩
  set a := u.1 0 0; set b := u.1 0 1; set c := u.1 1 0
  set x := v.1 0 0; set y := v.1 0 1; set z := v.1 1 0
  have hu11 : u.1 1 1 = 1 - a := by
    have : u.1 0 0 + u.1 1 1 = 1 := by simpa [Matrix.trace, Matrix.diag] using hu1
    linear_combination this
  have hv11 : v.1 1 1 = -x := by
    have : v.1 0 0 + v.1 1 1 = 0 := by simpa [Matrix.trace, Matrix.diag] using hv0
    linear_combination this
  have hdet_u : a ^ 2 - a + b * c = -1 := by
    have h := u.2; rw [Matrix.det_fin_two, hu11] at h; linear_combination -h
  have hdet_v : x ^ 2 + y * z = -1 := by
    have h := v.2; rw [Matrix.det_fin_two, hv11] at h; linear_combination -h
  have htr_uv : (2 * a - 1) * x + b * z + c * y = 0 := by
    have h := sl2_fricke u v
    rw [hu1, hv0, huv0, mul_zero, add_zero] at h
    simp only [SpecialLinearGroup.coe_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two, hu11, hv11] at h
    linear_combination h
  let X : bianchiField d := 2 * b * x - (2 * a - 1) * y
  let Y : bianchiField d := 2 * b
  let Z : bianchiField d := y
  have hsum0 : X ^ 2 + Y ^ 2 + (Z ^ 2 + Z ^ 2 + Z ^ 2) = 0 := by
    dsimp only [X, Y, Z]
    linear_combination 4 * b ^ 2 * hdet_v - 4 * b * y * htr_uv + 4 * y ^ 2 * hdet_u
  have hne0 : ¬ (X = 0 ∧ Y = 0 ∧ Z = 0) := by
    rintro ⟨_, hY0, _⟩
    have hb0 : b = 0 := by
      have h2ne : (2 : bianchiField d) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hY0).resolve_left h2ne
    rw [hb0, zero_mul, add_zero] at hdet_u
    have haC : (a : ℂ) ^ 2 - (a : ℂ) = -1 := by
      have hC := congrArg (Subtype.val : bianchiField d → ℂ) hdet_u
      simpa using hC
    have hsq3 : ((a + a - 1 : bianchiField d) : ℂ) ^ 2 = (-3 : ℂ) := by
      have hval : ((a + a - 1 : bianchiField d) : ℂ) = (a : ℂ) + (a : ℂ) - 1 := by simp
      rw [hval]; linear_combination 4 * haC
    exact hrigid.1 _ (a + a - 1).2 hsq3
  obtain ⟨D, u₁, v₁, u₂, v₂, u₃, v₃, hDpos, hDX, hDY, hDZ⟩ := clear_denom_triple hd1 X Y Z
  have hsumC : ((D : ℂ) * X) ^ 2 + ((D : ℂ) * Y) ^ 2 + 3 * ((D : ℂ) * Z) ^ 2 = 0 := by
    have hC : (X : ℂ) ^ 2 + (Y : ℂ) ^ 2 + ((Z : ℂ) ^ 2 + (Z : ℂ) ^ 2 + (Z : ℂ) ^ 2) = 0 := by
      have := congrArg (Subtype.val : bianchiField d → ℂ) hsum0
      simpa using this
    linear_combination (D : ℂ) ^ 2 * hC
  rw [hDX, hDY, hDZ] at hsumC
  have hsd2 : ((Real.sqrt (d : ℝ) : ℂ) * Complex.I) ^ 2 = -(d : ℂ) := by
    have hsqrt : ((Real.sqrt (d : ℝ) : ℂ)) ^ 2 = (d : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg d), Complex.ofReal_natCast]
    calc ((Real.sqrt (d : ℝ) : ℂ) * Complex.I) ^ 2
        = (Real.sqrt (d : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 := mul_pow _ _ 2
      _ = (d : ℂ) * (-1) := by rw [hsqrt, Complex.I_sq]
      _ = -(d : ℂ) := by ring
  have hexp : ((u₁ : ℂ) + (v₁ : ℂ) * ((Real.sqrt (d : ℝ) : ℂ) * Complex.I)) ^ 2 +
      ((u₂ : ℂ) + (v₂ : ℂ) * ((Real.sqrt (d : ℝ) : ℂ) * Complex.I)) ^ 2 +
      3 * ((u₃ : ℂ) + (v₃ : ℂ) * ((Real.sqrt (d : ℝ) : ℂ) * Complex.I)) ^ 2 =
      (((u₁ ^ 2 + u₂ ^ 2 + 3 * u₃ ^ 2 - (d : ℤ) * (v₁ ^ 2 + v₂ ^ 2 + 3 * v₃ ^ 2) : ℤ) : ℂ)) +
      (((2 * (u₁ * v₁ + u₂ * v₂ + 3 * u₃ * v₃) : ℤ) : ℝ) * Real.sqrt (d : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination ((v₁ : ℂ) ^ 2 + (v₂ : ℂ) ^ 2 + 3 * (v₃ : ℂ) ^ 2) * hsd2
  rw [hexp] at hsumC
  have hre := congrArg Complex.re hsumC
  have him := congrArg Complex.im hsumC
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.zero_re,
    Complex.add_im, Complex.intCast_im, zero_add, Complex.mul_im, mul_one, zero_mul,
    Complex.zero_im] at hre him
  have hreZ : u₁ ^ 2 + u₂ ^ 2 + 3 * u₃ ^ 2 = (d : ℤ) * (v₁ ^ 2 + v₂ ^ 2 + 3 * v₃ ^ 2) := by
    have : (u₁ ^ 2 + u₂ ^ 2 + 3 * u₃ ^ 2 - (d : ℤ) * (v₁ ^ 2 + v₂ ^ 2 + 3 * v₃ ^ 2) : ℤ) = 0 := by
      exact_mod_cast hre
    linarith
  have himZ : u₁ * v₁ + u₂ * v₂ + 3 * u₃ * v₃ = 0 := by
    have h1 : ((2 * (u₁ * v₁ + u₂ * v₂ + 3 * u₃ * v₃) : ℤ) : ℝ) = 0 :=
      (mul_eq_zero.mp him).resolve_right hd_pos.ne'
    have h2 : 2 * (u₁ * v₁ + u₂ * v₂ + 3 * u₃ * v₃) = 0 := by exact_mod_cast h1
    linarith
  have hS_pos : 0 < v₁ ^ 2 + v₂ ^ 2 + 3 * v₃ ^ 2 := by
    by_contra hle
    have hv0 : v₁ = 0 ∧ v₂ = 0 ∧ v₃ = 0 := by
      have : v₁ ^ 2 + v₂ ^ 2 + 3 * v₃ ^ 2 = 0 := by
        nlinarith [sq_nonneg v₁, sq_nonneg v₂, sq_nonneg v₃]
      exact ⟨by nlinarith [sq_nonneg v₁, sq_nonneg v₂, sq_nonneg v₃],
        by nlinarith [sq_nonneg v₁, sq_nonneg v₂, sq_nonneg v₃],
        by nlinarith [sq_nonneg v₁, sq_nonneg v₂, sq_nonneg v₃]⟩
    rcases hv0 with ⟨rfl, rfl, rfl⟩
    have hu0' : u₁ = 0 ∧ u₂ = 0 ∧ u₃ = 0 := by
      simp only [zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero] at hreZ
      exact ⟨by nlinarith [sq_nonneg u₁, sq_nonneg u₂, sq_nonneg u₃],
        by nlinarith [sq_nonneg u₁, sq_nonneg u₂, sq_nonneg u₃],
        by nlinarith [sq_nonneg u₁, sq_nonneg u₂, sq_nonneg u₃]⟩
    rcases hu0' with ⟨rfl, rfl, rfl⟩
    have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
    apply hne0
    refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
    · simp only [Int.cast_zero, zero_mul, add_zero] at hDX
      exact (mul_eq_zero.mp hDX).resolve_left hDne
    · simp only [Int.cast_zero, zero_mul, add_zero] at hDY
      exact (mul_eq_zero.mp hDY).resolve_left hDne
    · simp only [Int.cast_zero, zero_mul, add_zero] at hDZ
      exact (mul_eq_zero.mp hDZ).resolve_left hDne
  let S : ℕ := (v₁ ^ 2 + v₂ ^ 2 + 3 * v₃ ^ 2).toNat
  have hS_coe : (S : ℤ) = v₁ ^ 2 + v₂ ^ 2 + 3 * v₃ ^ 2 := Int.toNat_of_nonneg (by omega)
  have hS_nat_pos : 0 < S := by omega
  have hlag : (u₁ * v₂ - u₂ * v₁) ^ 2 + 3 * (u₁ * v₃ - u₃ * v₁) ^ 2 +
      3 * (u₂ * v₃ - u₃ * v₂) ^ 2 = ((d * S ^ 2 : ℕ) : ℤ) := by
    push_cast; rw [hS_coe]
    linear_combination (v₁ ^ 2 + v₂ ^ 2 + 3 * v₃ ^ 2) * hreZ -
      (u₁ * v₁ + u₂ * v₂ + 3 * u₃ * v₃) * himZ
  obtain ⟨k, s, hs_cop, hS_eq⟩ := exists_three_pow_mul_coprime S hS_nat_pos
  have hds3 : (d * s ^ 2) % 3 = 2 := by
    have hs2 : s ^ 2 % 3 = 1 := by
      have : s % 3 = 1 ∨ s % 3 = 2 := by omega
      have h1 : s ^ 2 % 3 = (s % 3) ^ 2 % 3 := by rw [sq, sq, Nat.mul_mod]
      rw [h1]; rcases this with h | h <;> simp [h]
    rw [Nat.mul_mod, hd3, hs2]
  have hdS_eq : d * S ^ 2 = 9 ^ k * (d * s ^ 2) := by
    have h9k : ((3 : ℕ) ^ k) ^ 2 = 9 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hS_eq, mul_pow, h9k]; ring
  rw [hdS_eq] at hlag
  exact not_weighted_sq_nine_pow_mul_mod3_two k (d * s ^ 2) _ _ _ hds3 hlag

/-! ### Common polymorphic helpers for `BianchiPSL2 d` and `BianchiSL2 d` -/

private lemma trace_map_sl2_hom' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : SpecialLinearGroup (Fin 2) R) :
    Matrix.trace (SpecialLinearGroup.map f g).1 = f (Matrix.trace g.1) := by
  simp [Matrix.trace, Matrix.diag, map_add]

private lemma coe_subring_inclusion_subfield' {A : Type*} [Field A]
    {R : Subring A} {K : Subfield A} (h : R ≤ K.toSubring) (x : R) :
    ((Subring.inclusion h x : K) : A) = (x : A) := rfl

private lemma mapPSL2_mk_eq' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : SpecialLinearGroup (Fin 2) R) :
    mapPSL2 f (QuotientGroup.mk g) = QuotientGroup.mk (SpecialLinearGroup.map f g) := rfl

private lemma trace_bianchiSL2ToField (d : ℕ) (g : BianchiSL2 d) :
    Matrix.trace (bianchiSL2ToField d g).1 = bianchiRingToField d (Matrix.trace g.1) :=
  trace_map_sl2_hom' (bianchiRingToField d) g

private lemma bianchiPSL2ToField_mk (d : ℕ) (g : BianchiSL2 d) :
    bianchiPSL2ToField d (QuotientGroup.mk g) =
      projPSL (bianchiField d) (bianchiSL2ToField d g) := rfl

private lemma trace_bianchiSL2ToField_val' (d : ℕ) (g : BianchiSL2 d) :
    ((Matrix.trace (bianchiSL2ToField d g).1 : bianchiField d) : ℂ) =
      ((Matrix.trace g.1 : bianchiRing d) : ℂ) := by
  rw [trace_bianchiSL2ToField]
  exact coe_subring_inclusion_subfield' (bianchiRing_le_bianchiField d) (Matrix.trace g.1)

lemma negOneSL2_bianchiRing_ne_one (d : ℕ) : negOneSL2 (bianchiRing d) ≠ 1 := by
  intro h
  have h00 := congrArg (fun M : BianchiSL2 d ↦ (M.1 0 0 : ℂ)) h
  simp only [negOneSL2, Matrix.neg_apply, Matrix.one_apply_eq, SpecialLinearGroup.coe_one,
    NegMemClass.coe_neg, OneMemClass.coe_one] at h00
  norm_num at h00

/-- Helper: connect `HasIntegralSubTwoTracesPSL` on the image of `BianchiPSL2 d` in
`PSL2 (bianchiField d)`. -/
private lemma bianchiPSL2_range_hasIntegralSubTwoTraces {d : ℕ} (h3 : d % 4 = 3) (hd15 : 15 ≤ d) :
    HasIntegralSubTwoTracesPSL (bianchiField d) (bianchiPSL2ToField d).range := by
  have hsub2 : ∀ z ∈ bianchiRing d, ‖z‖ < 2 → z ∈ ({(-1 : ℂ), 0, 1} : Set ℂ) :=
    fun _ hz hlt ↦ bianchiRing_subTwo_of_mod4_three h3 hd15 hz hlt
  have htr_sl2 : ∀ g : BianchiSL2 d,
      ‖Matrix.trace ((bianchiSL2ToField d g).1.map (bianchiField d).subtype)‖ < 2 →
      Matrix.trace (bianchiSL2ToField d g).1 ∈
        ({(-1 : bianchiField d), 0, 1} : Set (bianchiField d)) := by
    intro g hlt
    have htr_val := trace_bianchiSL2ToField_val' d g
    rw [trace_map_subtype, htr_val] at hlt
    have hmem := hsub2 ((Matrix.trace g.1 : bianchiRing d) : ℂ) (Matrix.trace g.1).2 hlt
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    rcases hmem with h | h | h
    · left; exact Subtype.ext (htr_val.trans h)
    · right; left; exact Subtype.ext (htr_val.trans h)
    · right; right; exact Subtype.ext (htr_val.trans h)
  intro g hg hlt
  obtain ⟨q, hqg⟩ := hg
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
  have hproj : projPSL (bianchiField d) (bianchiSL2ToField d g₀) = projPSL (bianchiField d) g :=
    (mapPSL2_mk_eq' (bianchiRingToField d) g₀).symm.trans hqg
  rcases (projPSL_eq_iff (bianchiSL2ToField d g₀) g).mp hproj with h1 | h2
  · rw [← h1] at hlt ⊢; exact htr_sl2 g₀ hlt
  · have hg_eq : g = negOneSL2 (bianchiField d) * bianchiSL2ToField d g₀ := by
      rw [h2, ← mul_assoc, negOneSL2_sq, one_mul]
    rw [hg_eq, trace_map_subtype, negOneSL2_trace, NegMemClass.coe_neg, norm_neg,
      ← trace_map_subtype] at hlt
    have hmem := htr_sl2 g₀ hlt
    rw [hg_eq, negOneSL2_trace]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    rcases hmem with h | h | h <;> simp [h]

/-- Equivalence between `BianchiPSL2 d` and `(bianchiPSL2ToField d).range`. -/
private noncomputable def bianchiPSL2EquivRange (d : ℕ) :
    BianchiPSL2 d ≃* (bianchiPSL2ToField d).range :=
  MulEquiv.ofBijective (bianchiPSL2ToField d).rangeRestrict
    ⟨fun _ _ h ↦ bianchiPSL2ToField_injective d (congrArg Subtype.val h),
     fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩

/-- Helper: when `d % 4 = 3`, `15 ≤ d`, and `bianchiField d` is rigid, we have
`κ(BianchiPSL2 d) = τ(BianchiPSL2 d)` and `κ(BianchiSL2 d) = 2 * κ(BianchiPSL2 d)`. -/
private lemma bianchi_sl2_capacity_eq_two_mul {d : ℕ} (h3 : d % 4 = 3) (hd15 : 15 ≤ d)
    (hK : IsRigidTraceField (bianchiField d)) :
    Collision.collisionCapacity (BianchiPSL2 d) = finiteSubgroupCeiling (BianchiPSL2 d) ∧
    Collision.collisionCapacity (BianchiSL2 d) =
      2 * Collision.collisionCapacity (BianchiPSL2 d) := by
  have hsub2 : ∀ z ∈ bianchiRing d, ‖z‖ < 2 → z ∈ ({(-1 : ℂ), 0, 1} : Set ℂ) :=
    fun _ hz hlt ↦ bianchiRing_subTwo_of_mod4_three h3 hd15 hz hlt
  have hboth := bianchi_capacity_eq_tau_of_subTwo hK hsub2
  have hpsl := (hboth.1 ⊤).1
  have hsl := (hboth.2 ⊤).1
  rw [collisionCapacity_congr Subgroup.topEquiv,
    finiteSubgroupCeiling_congr Subgroup.topEquiv] at hpsl hsl
  refine ⟨hpsl, ?_⟩
  rw [hsl, hpsl, finiteSubgroupCeiling_sl2_eq_two_mul_psl2 (negOneSL2_bianchiRing_ne_one d)]

/-- Universal lower bound `3 ≤ κ(BianchiPSL2 d)` from the order-3 element `!![0, -1; 1, -1]`. -/
lemma three_le_capacity_bianchiPSL2 (d : ℕ) :
    (3 : ℕ∞) ≤ Collision.collisionCapacity (BianchiPSL2 d) := by
  let t : BianchiSL2 d := ⟨!![0, -1; 1, -1], by rw [Matrix.det_fin_two]; simp⟩
  let tK : SL2 (bianchiField d) := bianchiSL2ToField d t
  have htK_tr : Matrix.trace tK.1 = -1 := by
    have h1 : Matrix.trace t.1 = -1 := by simp [t, Matrix.trace, Matrix.diag]
    rw [trace_bianchiSL2ToField, h1, map_neg, map_one]
  have ho := order_of_trace_neg_one htK_tr
  have _ := ho.2.2.2.1
  let F' : Subgroup (bianchiPSL2ToField d).range :=
    ((Subgroup.zpowers tK).map (projPSL (bianchiField d))).comap
      (bianchiPSL2ToField d).range.subtype
  have hF_le : (Subgroup.zpowers tK).map (projPSL (bianchiField d)) ≤
      (bianchiPSL2ToField d).range := by
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨QuotientGroup.mk (t ^ k), ?_⟩
    rw [bianchiPSL2ToField_mk, map_zpow]
  let e : F' ≃* (Subgroup.zpowers tK).map (projPSL (bianchiField d)) :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, hF_le x.2⟩, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have _ : Finite F' := Finite.of_equiv _ e.symm.toEquiv
  have hcard : Nat.card F' = 3 := by rw [Nat.card_congr e.toEquiv, ho.2.2.2.2.1]
  rw [collisionCapacity_congr (bianchiPSL2EquivRange d)]
  calc (3 : ℕ∞) = (Nat.card F' : ℕ∞) := by rw [hcard]; rfl
    _ ≤ Collision.collisionCapacity (bianchiPSL2ToField d).range :=
        card_le_collisionCapacity_of_finite_subgroup F'

/-! ### Theorem 7: `d % 24 = 23` gives `κ(PSL₂) = 3` and `κ(SL₂) = 6` -/

/-- **Theorem 7 (Infinite `κ = 3 / 6` Bianchi family)**: for `d % 24 = 23`,
`κ(PSL₂(𝒪_d)) = 3` and `κ(SL₂(𝒪_d)) = 6`. -/
theorem bianchi_capacity_mod24_eq_three (d : ℕ) (hmod : d % 24 = 23) :
    Collision.collisionCapacity (BianchiPSL2 d) = 3 ∧
      Collision.collisionCapacity (BianchiSL2 d) = 6 := by
  have hd1 : 1 ≤ d := by omega
  have hd15 : 15 ≤ d := by omega
  have hd4 : d % 4 = 3 := by omega
  have hd8 : d % 8 = 7 := by omega
  have hd3 : d % 3 = 2 := by omega
  have hnot3 : ∀ q : ℚ, (d : ℚ) * q ^ 2 ≠ 3 :=
    not_three_mul_rat_sq_of_forall_nat fun b h ↦ by omega
  have hK := bianchiField_isRigidTraceField hd1 hnot3
  have htr := bianchiPSL2_range_hasIntegralSubTwoTraces hd4 hd15
  have hle3 : Collision.collisionCapacity (BianchiPSL2 d) ≤ 3 := by
    rw [collisionCapacity_congr (bianchiPSL2EquivRange d)]
    refine (psl2_capacity_le_of_no_subgroups hK (bianchiPSL2ToField d).range htr).2 ?_ ?_
    · rintro ⟨u, v, _, _, hu0, hv0, huv0⟩
      exact no_q8_in_bianchiField_mod8_seven hd8 ⟨u, v, hu0, hv0, huv0⟩
    · rintro ⟨u, v, _, _, hu1, hv0, huv0⟩
      exact no_dic3_in_bianchiField_mod3_two hd3 ⟨u, v, hu1, hv0, huv0⟩
  have hpsl3 : Collision.collisionCapacity (BianchiPSL2 d) = 3 :=
    le_antisymm hle3 (three_le_capacity_bianchiPSL2 d)
  have hsl := (bianchi_sl2_capacity_eq_two_mul hd4 hd15 hK).2
  rw [hpsl3] at hsl
  exact ⟨hpsl3, by rw [hsl]; decide⟩

/-! ### Theorem 8: Strict separation `κ = 3 < 6 ≤ H.index` for finite-index diffuse `H` -/

/-- If `H ≤ G` has finite index and is torsion-free, and `x ∈ G` has prime order `p`, then
`p ∣ H.index`. -/
lemma prime_dvd_index_of_torsionFree {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex]
    (htf : IsMulTorsionFree H) {x : G} {p : ℕ} (hp : p.Prime) (hx1 : x ≠ 1) (hxp : x ^ p = 1) :
    p ∣ H.index := by
  classical
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let K := Subgroup.zpowers x
  have : Fact p.Prime := ⟨hp⟩
  have hord : orderOf x = p := orderOf_eq_prime hxp hx1
  have _ : Finite K := by
    refine Finite.of_surjective (f := fun i : Fin p ↦ (⟨x ^ i.val, ⟨i.val, by simp⟩⟩ : K)) ?_
    rintro ⟨y, ⟨k, rfl⟩⟩
    have hm : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hp.ne_zero)
    have hlt : (k % (p : ℤ)).toNat < p := by
      have : k % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hp.pos)
      omega
    refine ⟨⟨(k % (p : ℤ)).toNat, hlt⟩, Subtype.ext ?_⟩
    have hdiv : k % (p : ℤ) + (p : ℤ) * (k / (p : ℤ)) = k := Int.emod_add_mul_ediv k (p : ℤ)
    have hto : ((k % (p : ℤ)).toNat : ℤ) = k % (p : ℤ) := Int.toNat_of_nonneg hm
    calc x ^ (k % (p : ℤ)).toNat
        = x ^ ((k % (p : ℤ)).toNat : ℤ) := (zpow_natCast x _).symm
      _ = x ^ (k % (p : ℤ)) := by rw [hto]
      _ = x ^ (k % (p : ℤ)) * (x ^ (p : ℤ)) ^ (k / (p : ℤ)) := by
            rw [zpow_natCast, hxp, one_zpow, mul_one]
      _ = x ^ (k % (p : ℤ) + (p : ℤ) * (k / (p : ℤ))) := by rw [← zpow_mul, ← zpow_add]
      _ = x ^ k := by rw [hdiv]
  let _ : Fintype K := Fintype.ofFinite K
  have hKcard : Fintype.card K = p := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hord]
  have hstab : ∀ q : G ⧸ H, MulAction.stabilizer K q = ⊥ := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [eq_bot_iff]
    rintro ⟨y, hy⟩ hfix
    change y • QuotientGroup.mk (s := H) g = QuotientGroup.mk g at hfix
    have hmem : g⁻¹ * y * g ∈ H := by
      have heq : QuotientGroup.mk (s := H) (y * g) = QuotientGroup.mk g := hfix
      have := QuotientGroup.eq.mp heq.symm
      simpa [mul_assoc] using this
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    have hconj_pow : ∀ n : ℕ, (g⁻¹ * x ^ k * g) ^ n = g⁻¹ * (x ^ k) ^ n * g := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ih, pow_succ]; group
    have hpow : (⟨g⁻¹ * x ^ k * g, hmem⟩ : H) ^ p = 1 := by
      apply Subtype.ext
      change (g⁻¹ * x ^ k * g) ^ p = 1
      rw [hconj_pow p, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hxp, one_zpow]
      simp
    have h1 : (⟨g⁻¹ * x ^ k * g, hmem⟩ : H) = 1 :=
      htf.eq_of_pow_eq_pow_of_commute hp.ne_zero (Commute.one_right _) (by rw [hpow, one_pow])
    have hx1' : g⁻¹ * x ^ k * g = 1 := congrArg Subtype.val h1
    have hxk : x ^ k = 1 := by
      calc x ^ k = g * (g⁻¹ * x ^ k * g) * g⁻¹ := by group
        _ = g * 1 * g⁻¹ := by rw [hx1']
        _ = 1 := by group
    exact Subgroup.mem_bot.mpr (Subtype.ext hxk)
  have hcard_eq : H.index = Fintype.card (G ⧸ H) := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  rw [hcard_eq]
  have horb_card : ∀ q : G ⧸ H, Fintype.card (MulAction.orbit K q) = p := by
    intro q
    have e1 := MulAction.orbitEquivQuotientStabilizer K q
    have e2 : (K ⧸ MulAction.stabilizer K q) ≃ (K ⧸ (⊥ : Subgroup K)) :=
      (QuotientGroup.quotientMulEquivOfEq (hstab q)).toEquiv
    have e3 : (K ⧸ (⊥ : Subgroup K)) ≃ K := QuotientGroup.quotientBot.toEquiv
    rw [Fintype.card_congr (e1.trans (e2.trans e3)), hKcard]
  have heq_prod : Fintype.card (G ⧸ H) =
      ∑ ω : MulAction.orbitRel.Quotient K (G ⧸ H),
        Fintype.card (MulAction.orbit K ω.out) := by
    have e := MulAction.selfEquivSigmaOrbits K (G ⧸ H)
    rw [Fintype.card_congr e, Fintype.card_sigma]
  rw [heq_prod]
  simp_rw [horb_card, Finset.sum_const, smul_eq_mul]
  exact dvd_mul_left p _

/-- **Theorem 8 (Strict separation `κ < δ` across `d % 24 = 23`)**: every finite-index diffuse
subgroup `H ≤ PSL₂(𝒪_d)` has index at least `6`. -/
theorem bianchi_mod24_diffuse_index_gap (d : ℕ) (_hmod : d % 24 = 23)
    (H : Subgroup (BianchiPSL2 d)) [H.FiniteIndex] [Collision.Diffuse H] :
    6 ≤ H.index := by
  have htf : IsMulTorsionFree H := Collision.Diffuse.toIsMulTorsionFree
  let sMat : BianchiSL2 d := ⟨!![0, -1; 1, 0], by rw [Matrix.det_fin_two]; simp⟩
  let s : BianchiPSL2 d := QuotientGroup.mk sMat
  have hs1 : s ≠ 1 := by
    intro h1
    have hmem : sMat ∈ negOneSubgroup (bianchiRing d) := (QuotientGroup.eq_one_iff sMat).mp h1
    rcases (mem_negOneSubgroup_iff sMat).mp hmem with h | h
    · have h00 := congrArg (fun M : BianchiSL2 d ↦ (M.1 0 0 : ℂ)) h
      simp [sMat] at h00
    · have h00 := congrArg (fun M : BianchiSL2 d ↦ (M.1 0 0 : ℂ)) h
      simp [sMat, negOneSL2] at h00
  have hs2 : s ^ 2 = 1 := by
    change QuotientGroup.mk (sMat ^ 2) = 1
    apply (QuotientGroup.eq_one_iff _).mpr
    refine (mem_negOneSubgroup_iff _).mpr (Or.inr ?_)
    apply Subtype.ext
    rw [sq, SpecialLinearGroup.coe_mul]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [sMat, negOneSL2, Matrix.mul_apply, Fin.sum_univ_two]
  let tMat : BianchiSL2 d := ⟨!![0, -1; 1, -1], by rw [Matrix.det_fin_two]; simp⟩
  let t : BianchiPSL2 d := QuotientGroup.mk tMat
  have ht1 : t ≠ 1 := by
    intro h1
    have hmem : tMat ∈ negOneSubgroup (bianchiRing d) := (QuotientGroup.eq_one_iff tMat).mp h1
    rcases (mem_negOneSubgroup_iff tMat).mp hmem with h | h
    · have h00 := congrArg (fun M : BianchiSL2 d ↦ (M.1 0 0 : ℂ)) h
      simp [tMat] at h00
    · have h00 := congrArg (fun M : BianchiSL2 d ↦ (M.1 0 0 : ℂ)) h
      simp [tMat, negOneSL2] at h00
  have ht3 : t ^ 3 = 1 := by
    change QuotientGroup.mk (tMat ^ 3) = 1
    apply (QuotientGroup.eq_one_iff _).mpr
    refine (mem_negOneSubgroup_iff _).mpr (Or.inl ?_)
    apply Subtype.ext
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq, SpecialLinearGroup.coe_mul,
      SpecialLinearGroup.coe_mul]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [tMat, Matrix.mul_apply, Fin.sum_univ_two]
  have hdvd2 : 2 ∣ H.index := prime_dvd_index_of_torsionFree H htf Nat.prime_two hs1 hs2
  have hdvd3 : 3 ∣ H.index := prime_dvd_index_of_torsionFree H htf Nat.prime_three ht1 ht3
  have hdvd6 : 6 ∣ H.index := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hdvd2 hdvd3
  have hpos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  exact Nat.le_of_dvd hpos hdvd6

/-! ### Theorem 9: Infinite `κ = 6 / 12` family (`d = 16 m² + 16 m + 7`, `m ≥ 1`) -/

/-- **Theorem 9 (Infinite `κ = 6 / 12` Bianchi family)**: for `m ≥ 1` and
`d = 16 m² + 16 m + 7`, `κ(PSL₂(𝒪_d)) = 6` and `κ(SL₂(𝒪_d)) = 12`. -/
theorem bianchi_capacity_s3_family (m : ℕ) (hm : 1 ≤ m) :
    Collision.collisionCapacity (BianchiPSL2 (16 * m ^ 2 + 16 * m + 7)) = 6 ∧
      Collision.collisionCapacity (BianchiSL2 (16 * m ^ 2 + 16 * m + 7)) = 12 := by
  set d : ℕ := 16 * m ^ 2 + 16 * m + 7
  have hd1 : 1 ≤ d := by omega
  have hd15 : 15 ≤ d := by dsimp only [d]; nlinarith
  have hd4 : d % 4 = 3 := by omega
  have hd8 : d % 8 = 7 := by omega
  have hnot3 : ∀ q : ℚ, (d : ℚ) * q ^ 2 ≠ 3 :=
    not_three_mul_rat_sq_of_forall_nat fun b h ↦ by
      have hsq8 : ∀ n : ℕ, (3 * n ^ 2) % 8 ≠ 7 := fun n ↦ by
        have h1 : (3 * n ^ 2) % 8 = (3 * (n % 8) ^ 2) % 8 := by
          rw [Nat.mul_mod, sq, sq, Nat.mul_mod n n, ← Nat.mul_mod 3]
        have : n % 8 < 8 := Nat.mod_lt n (by decide)
        rw [h1]; interval_cases (n % 8) <;> decide
      exact hsq8 b (by rw [← h]; exact hd8)
  have hK := bianchiField_isRigidTraceField hd1 hnot3
  have htr := bianchiPSL2_range_hasIntegralSubTwoTraces hd4 hd15
  have hle6 : Collision.collisionCapacity (BianchiPSL2 d) ≤ 6 := by
    rw [collisionCapacity_congr (bianchiPSL2EquivRange d)]
    refine (psl2_capacity_le_of_no_subgroups hK (bianchiPSL2ToField d).range htr).1 ?_
    rintro ⟨u, v, _, _, hu0, hv0, huv0⟩
    exact no_q8_in_bianchiField_mod8_seven hd8 ⟨u, v, hu0, hv0, huv0⟩
  let ω : bianchiRing d := ⟨bianchiGen d, Subring.subset_closure (Set.mem_singleton _)⟩
  have hωsq : ω ^ 2 = ω - ((4 * m ^ 2 + 4 * m + 2 : ℕ) : bianchiRing d) := by
    apply Subtype.ext
    have hsq := (bianchiGen_sq d).1 hd4
    have hdiv : (d + 1) / 4 = 4 * m ^ 2 + 4 * m + 2 := by omega
    rw [hdiv] at hsq
    change bianchiGen d ^ 2 = bianchiGen d - (((4 * m ^ 2 + 4 * m + 2 : ℕ) : bianchiRing d) : ℂ)
    rw [hsq]; push_cast; rfl
  let g : BianchiSL2 d :=
    ⟨!![1 - ω, ((2 * m + 1 : ℕ) : bianchiRing d); ((2 * m + 1 : ℕ) : bianchiRing d), ω], by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hquad : (1 - ω) * ω -
          ((2 * m + 1 : ℕ) : bianchiRing d) * ((2 * m + 1 : ℕ) : bianchiRing d) = 1 := by
        push_cast at hωsq ⊢
        linear_combination -hωsq
      exact hquad⟩
  let h : BianchiSL2 d := ⟨!![0, 1; -1, 0], by rw [Matrix.det_fin_two]; simp⟩
  let gK : SL2 (bianchiField d) := bianchiSL2ToField d g
  let hK' : SL2 (bianchiField d) := bianchiSL2ToField d h
  have hgK_tr : Matrix.trace gK.1 = 1 := by
    have h1 : Matrix.trace g.1 = 1 := by simp [g, Matrix.trace, Matrix.diag]
    rw [trace_bianchiSL2ToField, h1, map_one]
  have hhK_tr : Matrix.trace hK'.1 = 0 := by
    have h1 : Matrix.trace h.1 = 0 := by simp [h, Matrix.trace, Matrix.diag]
    rw [trace_bianchiSL2ToField, h1, map_zero]
  have hghK_tr : Matrix.trace (gK * hK'⁻¹).1 = 0 := by
    have hmul : gK * hK'⁻¹ = bianchiSL2ToField d (g * h⁻¹) := by
      dsimp only [gK, hK']; rw [map_mul, map_inv]
    have h1 : Matrix.trace (g * h⁻¹).1 = 0 := by
      rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      simp [g, h, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmul, trace_bianchiSL2ToField, h1, map_zero]
  have ho := dic3_card_of_traces hgK_tr hhK_tr hghK_tr
  have _ := ho.2.2.1
  have hF_le : (Subgroup.closure ({gK, hK'} : Set (SL2 (bianchiField d)))).map
      (projPSL (bianchiField d)) ≤ (bianchiPSL2ToField d).range := by
    rintro _ ⟨x, hx, rfl⟩
    refine Subgroup.closure_induction
      (p := fun y _ ↦ projPSL (bianchiField d) y ∈ (bianchiPSL2ToField d).range)
      ?_ (by rw [map_one]; exact Subgroup.one_mem _)
      (fun y z _ _ hy hz ↦ by rw [map_mul]; exact Subgroup.mul_mem _ hy hz)
      (fun y _ hy ↦ by rw [map_inv]; exact Subgroup.inv_mem _ hy) hx
    rintro _ (rfl | rfl)
    · exact ⟨QuotientGroup.mk g, mapPSL2_mk_eq' (bianchiRingToField d) g⟩
    · exact ⟨QuotientGroup.mk h, mapPSL2_mk_eq' (bianchiRingToField d) h⟩
  let F' : Subgroup (bianchiPSL2ToField d).range :=
    ((Subgroup.closure ({gK, hK'} : Set (SL2 (bianchiField d)))).map
      (projPSL (bianchiField d))).comap (bianchiPSL2ToField d).range.subtype
  let e : F' ≃* (Subgroup.closure ({gK, hK'} : Set (SL2 (bianchiField d)))).map
      (projPSL (bianchiField d)) :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, hF_le x.2⟩, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have _ : Finite F' := Finite.of_equiv _ e.symm.toEquiv
  have hcard : Nat.card F' = 6 := by rw [Nat.card_congr e.toEquiv, ho.2.2.2]
  have hge6 : (6 : ℕ∞) ≤ Collision.collisionCapacity (BianchiPSL2 d) := by
    rw [collisionCapacity_congr (bianchiPSL2EquivRange d)]
    calc (6 : ℕ∞) = (Nat.card F' : ℕ∞) := by rw [hcard]; rfl
      _ ≤ Collision.collisionCapacity (bianchiPSL2ToField d).range :=
          card_le_collisionCapacity_of_finite_subgroup F'
  have hpsl6 : Collision.collisionCapacity (BianchiPSL2 d) = 6 := le_antisymm hle6 hge6
  have hsl := (bianchi_sl2_capacity_eq_two_mul hd4 hd15 hK).2
  rw [hpsl6] at hsl
  exact ⟨hpsl6, by rw [hsl]; decide⟩

/-! ### Theorem 10: Infinite `κ = 12 / 24` family (`d = 12 r² + 28 r + 19`, `r : ℕ`) -/

/-- **Theorem 10 (Infinite `κ = 12 / 24` Bianchi family)**: for every `r : ℕ` and
`d = 12 r² + 28 r + 19`, `κ(PSL₂(𝒪_d)) = 12` and `κ(SL₂(𝒪_d)) = 24`. -/
theorem bianchi_capacity_a4_family (r : ℕ) :
    Collision.collisionCapacity (BianchiPSL2 (12 * r ^ 2 + 28 * r + 19)) = 12 ∧
      Collision.collisionCapacity (BianchiSL2 (12 * r ^ 2 + 28 * r + 19)) = 24 := by
  set d : ℕ := 12 * r ^ 2 + 28 * r + 19
  have hd1 : 1 ≤ d := by omega
  have hd15 : 15 ≤ d := by omega
  have hd4 : d % 4 = 3 := by omega
  have hnot3 : ∀ q : ℚ, (d : ℚ) * q ^ 2 ≠ 3 :=
    not_three_mul_rat_sq_of_forall_nat fun b hnum ↦ by
      have hr3 : r % 3 = 2 := by omega
      let k : ℕ := r / 3
      have hr_eq : r = 3 * k + 2 := by omega
      have hb_sq : b ^ 2 = 36 * k ^ 2 + 76 * k + 41 := by
        have h3eq : 3 * b ^ 2 = 3 * (36 * k ^ 2 + 76 * k + 41) := by
          rw [← hnum]; dsimp only [d]; rw [hr_eq]; ring
        omega
      have hlo : (6 * k + 6) ^ 2 < b ^ 2 := by nlinarith
      have hhi : b ^ 2 < (6 * k + 7) ^ 2 := by nlinarith
      have h1 : 6 * k + 6 < b := by nlinarith
      have h2 : b < 6 * k + 7 := by nlinarith
      omega
  have hK := bianchiField_isRigidTraceField hd1 hnot3
  have hsub2 : ∀ z ∈ bianchiRing d, ‖z‖ < 2 → z ∈ ({(-1 : ℂ), 0, 1} : Set ℂ) :=
    fun _ hz hlt ↦ bianchiRing_subTwo_of_mod4_three hd4 hd15 hz hlt
  have hle12 : Collision.collisionCapacity (BianchiPSL2 d) ≤ 12 := by
    have hboth := (bianchi_capacity_eq_tau_of_subTwo hK hsub2).1 ⊤
    rw [collisionCapacity_congr Subgroup.topEquiv,
      finiteSubgroupCeiling_congr Subgroup.topEquiv] at hboth
    rw [hboth.1]; exact hboth.2
  let ω : bianchiRing d := ⟨bianchiGen d, Subring.subset_closure (Set.mem_singleton _)⟩
  have hωsq : ω ^ 2 = ω - ((3 * r ^ 2 + 7 * r + 5 : ℕ) : bianchiRing d) := by
    apply Subtype.ext
    have hsq := (bianchiGen_sq d).1 hd4
    have hdiv : (d + 1) / 4 = 3 * r ^ 2 + 7 * r + 5 := by omega
    rw [hdiv] at hsq
    change bianchiGen d ^ 2 = bianchiGen d - (((3 * r ^ 2 + 7 * r + 5 : ℕ) : bianchiRing d) : ℂ)
    rw [hsq]; push_cast; rfl
  let R : bianchiRing d := (r : bianchiRing d)
  let g : BianchiSL2 d := ⟨!![0, -1; 1, 1], by rw [Matrix.det_fin_two]; simp⟩
  let h : BianchiSL2 d :=
    ⟨!![ω - R - 1, -(2 * R + 2); -ω - R - 1, R + 2 - ω], by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      push_cast at hωsq
      linear_combination -hωsq⟩
  let gK : SL2 (bianchiField d) := bianchiSL2ToField d g
  let hK' : SL2 (bianchiField d) := bianchiSL2ToField d h
  have hgK_tr : Matrix.trace gK.1 = 1 := by
    have h1 : Matrix.trace g.1 = 1 := by simp [g, Matrix.trace, Matrix.diag]
    rw [trace_bianchiSL2ToField, h1, map_one]
  have hhK_tr : Matrix.trace hK'.1 = 1 := by
    have h1 : Matrix.trace h.1 = 1 := by simp [h, Matrix.trace, Matrix.diag]; ring
    rw [trace_bianchiSL2ToField, h1, map_one]
  have hghK_tr : Matrix.trace (gK * hK'⁻¹).1 = 0 := by
    have hmul : gK * hK'⁻¹ = bianchiSL2ToField d (g * h⁻¹) := by
      dsimp only [gK, hK']; rw [map_mul, map_inv]
    have h1 : Matrix.trace (g * h⁻¹).1 = 0 := by
      rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      simp [g, h, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hmul, trace_bianchiSL2ToField, h1, map_zero]
  have ho := a4_card_of_traces hgK_tr hhK_tr hghK_tr
  have _ := ho.2.2.1
  have hF_le : (Subgroup.closure ({gK, hK'} : Set (SL2 (bianchiField d)))).map
      (projPSL (bianchiField d)) ≤ (bianchiPSL2ToField d).range := by
    rintro _ ⟨x, hx, rfl⟩
    refine Subgroup.closure_induction
      (p := fun y _ ↦ projPSL (bianchiField d) y ∈ (bianchiPSL2ToField d).range)
      ?_ (by rw [map_one]; exact Subgroup.one_mem _)
      (fun y z _ _ hy hz ↦ by rw [map_mul]; exact Subgroup.mul_mem _ hy hz)
      (fun y _ hy ↦ by rw [map_inv]; exact Subgroup.inv_mem _ hy) hx
    rintro _ (rfl | rfl)
    · exact ⟨QuotientGroup.mk g, mapPSL2_mk_eq' (bianchiRingToField d) g⟩
    · exact ⟨QuotientGroup.mk h, mapPSL2_mk_eq' (bianchiRingToField d) h⟩
  let F' : Subgroup (bianchiPSL2ToField d).range :=
    ((Subgroup.closure ({gK, hK'} : Set (SL2 (bianchiField d)))).map
      (projPSL (bianchiField d))).comap (bianchiPSL2ToField d).range.subtype
  let e : F' ≃* (Subgroup.closure ({gK, hK'} : Set (SL2 (bianchiField d)))).map
      (projPSL (bianchiField d)) :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, hF_le x.2⟩, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have _ : Finite F' := Finite.of_equiv _ e.symm.toEquiv
  have hcard : Nat.card F' = 12 := by rw [Nat.card_congr e.toEquiv, ho.2.2.2.1]
  have hge12 : (12 : ℕ∞) ≤ Collision.collisionCapacity (BianchiPSL2 d) := by
    rw [collisionCapacity_congr (bianchiPSL2EquivRange d)]
    calc (12 : ℕ∞) = (Nat.card F' : ℕ∞) := by rw [hcard]; rfl
      _ ≤ Collision.collisionCapacity (bianchiPSL2ToField d).range :=
          card_le_collisionCapacity_of_finite_subgroup F'
  have hpsl12 : Collision.collisionCapacity (BianchiPSL2 d) = 12 := le_antisymm hle12 hge12
  have hsl := (bianchi_sl2_capacity_eq_two_mul hd4 hd15 hK).2
  rw [hpsl12] at hsl
  exact ⟨hpsl12, by rw [hsl]; decide⟩

end KappaPred.BianchiFamilies
