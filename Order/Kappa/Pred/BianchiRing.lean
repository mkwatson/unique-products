/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Kappa.Pred.Statement

import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Imaginary quadratic rings `𝒪_d = bianchiRing d` and the norm-Euclidean dichotomy

This module characterizes `bianchiRing d = ℤ[ω_d]` and its fraction field
`bianchiField d = ℚ(√(-d))`, and proves:
* **Theorem 1** (`KappaPred.BianchiRing.bianchiRing_subTwo_iff_nonEuclidean`): for squarefree
  `d ≥ 1`, all elements `z ∈ bianchiRing d` with `‖z‖ < 2` lie in `{-1, 0, 1}` if and only if
  `d ∉ {1, 2, 3, 7, 11}`.
* `KappaPred.BianchiRing.bianchiRing_subTwo_of_mod4_three`: for any `d` with `d % 4 = 3` and
  `15 ≤ d` (no squarefree assumption needed), all sub-2 elements of `bianchiRing d` lie in
  `{-1, 0, 1}`.
* `KappaPred.BianchiRing.bianchiField_isRigidTraceField`: whenever `1 ≤ d` and `d` is not of the
  form `3 * q ^ 2` for `q : ℚ`, `bianchiField d` satisfies `IsRigidTraceField`.
-/

@[expose] public section

namespace KappaPred.BianchiRing

open Complex

/-! ### Explicit `ℤ`-basis of `bianchiRing d` -/

/-- `bianchiGen d` satisfies its monic quadratic equation over `ℤ`. -/
lemma bianchiGen_sq (d : ℕ) :
    (d % 4 = 3 → bianchiGen d ^ 2 = bianchiGen d - (((d + 1) / 4 : ℕ) : ℂ)) ∧
    (d % 4 ≠ 3 → bianchiGen d ^ 2 = -(d : ℂ)) := by
  have hsqrt : ((Real.sqrt (d : ℝ) : ℂ)) ^ 2 = (d : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg d), Complex.ofReal_natCast]
  constructor
  · intro h3
    simp only [bianchiGen, h3, ↓reduceIte]
    have hd4 : 4 * ((d + 1) / 4) = d + 1 := by omega
    have hd4C : (4 : ℂ) * (((d + 1) / 4 : ℕ) : ℂ) = (d : ℂ) + 1 := by exact_mod_cast hd4
    linear_combination (1 / 4 : ℂ) * ((Real.sqrt (d : ℝ) : ℂ) ^ 2) * Complex.I_sq -
      (1 / 4 : ℂ) * hsqrt + (1 / 4 : ℂ) * hd4C
  · intro hne
    simp only [bianchiGen, hne, ↓reduceIte]
    calc ((Real.sqrt (d : ℝ) : ℂ) * Complex.I) ^ 2
        = (Real.sqrt (d : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 := mul_pow _ _ 2
      _ = (d : ℂ) * (-1) := by rw [hsqrt, Complex.I_sq]
      _ = -(d : ℂ) := by ring

/-- Every element of `bianchiRing d` has the form `a + b * ω_d` with `a, b : ℤ`. -/
theorem mem_bianchiRing_iff (d : ℕ) (z : ℂ) :
    z ∈ bianchiRing d ↔ ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * bianchiGen d := by
  constructor
  · intro hz
    let S : Subring ℂ :=
      { carrier := { w : ℂ | ∃ a b : ℤ, w = (a : ℂ) + (b : ℂ) * bianchiGen d }
        zero_mem' := ⟨0, 0, by simp⟩
        one_mem' := ⟨1, 0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
        neg_mem' := by
          rintro _ ⟨a, b, rfl⟩
          exact ⟨-a, -b, by push_cast; ring⟩
        mul_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          by_cases h3 : d % 4 = 3
          · have hsq := (bianchiGen_sq d).1 h3
            let m : ℕ := (d + 1) / 4
            refine ⟨a₁ * a₂ - b₁ * b₂ * (m : ℤ),
              a₁ * b₂ + b₁ * a₂ + b₁ * b₂, ?_⟩
            have hsq' : bianchiGen d ^ 2 = bianchiGen d - (m : ℂ) := hsq
            push_cast
            linear_combination (b₁ : ℂ) * (b₂ : ℂ) * hsq'
          · have hsq := (bianchiGen_sq d).2 h3
            refine ⟨a₁ * a₂ - b₁ * b₂ * (d : ℤ), a₁ * b₂ + b₁ * a₂, ?_⟩
            push_cast
            linear_combination (b₁ : ℂ) * (b₂ : ℂ) * hsq }
    have hle : bianchiRing d ≤ S :=
      Subring.closure_le.mpr (by
        intro w hw
        rw [Set.mem_singleton_iff.mp hw]
        exact ⟨0, 1, by simp⟩)
    exact hle hz
  · rintro ⟨a, b, rfl⟩
    have hω : bianchiGen d ∈ bianchiRing d :=
      Subring.subset_closure (Set.mem_singleton _)
    exact (bianchiRing d).add_mem (intCast_mem _ a) ((bianchiRing d).mul_mem (intCast_mem _ b) hω)

/-! ### Norm-squared formulas in `bianchiRing d` -/

lemma norm_sq_bianchiRing_mod4_three {d : ℕ} (h3 : d % 4 = 3) (a b : ℤ) :
    4 * ‖(a : ℂ) + (b : ℂ) * bianchiGen d‖ ^ 2 =
      ((2 * a + b) ^ 2 + (d : ℤ) * b ^ 2 : ℤ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [bianchiGen, h3, ↓reduceIte, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.intCast_re,
    Complex.intCast_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one, zero_add]
  have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg d)
  push_cast
  nlinarith

lemma norm_sq_bianchiRing_mod4_ne_three {d : ℕ} (hne : d % 4 ≠ 3) (a b : ℤ) :
    ‖(a : ℂ) + (b : ℂ) * bianchiGen d‖ ^ 2 = ((a ^ 2 + (d : ℤ) * b ^ 2 : ℤ) : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [bianchiGen, hne, ↓reduceIte, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one, zero_add]
  have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg d)
  push_cast
  nlinarith

/-- For any `d` with `d % 4 = 3` and `15 ≤ d`, every element of `bianchiRing d` of norm `< 2`
belongs to `{-1, 0, 1}`. (No `Squarefree` assumption needed.) -/
theorem bianchiRing_subTwo_of_mod4_three {d : ℕ} (h3 : d % 4 = 3) (hd15 : 15 ≤ d)
    {z : ℂ} (hz : z ∈ bianchiRing d) (hnorm : ‖z‖ < 2) :
    z ∈ ({(-1 : ℂ), 0, 1} : Set ℂ) := by
  obtain ⟨a, b, rfl⟩ := (mem_bianchiRing_iff d z).mp hz
  have hsqR : 4 * ‖(a : ℂ) + (b : ℂ) * bianchiGen d‖ ^ 2 < 16 := by
    nlinarith [norm_nonneg ((a : ℂ) + (b : ℂ) * bianchiGen d)]
  rw [norm_sq_bianchiRing_mod4_three h3 a b] at hsqR
  have hsqZ : (2 * a + b) ^ 2 + (d : ℤ) * b ^ 2 < 16 := by exact_mod_cast hsqR
  have hb0 : b = 0 := by
    by_contra hne
    have hb2 : 1 ≤ b ^ 2 := by
      have : 0 < b ^ 2 := sq_pos_of_ne_zero hne
      omega
    have hdZ : (15 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd15
    by_cases hb1 : b ^ 2 = 1
    · have hodd : 2 * a + b ≠ 0 := by
        have hfac : (b - 1) * (b + 1) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h | h <;> omega
      have hsq1 : 1 ≤ (2 * a + b) ^ 2 := by
        have : 0 < (2 * a + b) ^ 2 := sq_pos_of_ne_zero hodd
        omega
      nlinarith
    · have hb4 : 2 ≤ b ^ 2 := by omega
      nlinarith [sq_nonneg (2 * a + b)]
  subst hb0
  have ha2 : a ^ 2 < 4 := by nlinarith
  have ha_cases : a = -1 ∨ a = 0 ∨ a = 1 := by
    have : -2 < a ∧ a < 2 := ⟨by nlinarith, by nlinarith⟩
    omega
  rcases ha_cases with rfl | rfl | rfl <;> simp

/-- **Theorem 1 (Norm-Euclidean sub-2 dichotomy)**: for squarefree `d ≥ 1`, every element
`z ∈ bianchiRing d` with `‖z‖ < 2` lies in `{-1, 0, 1}` if and only if `d ∉ {1, 2, 3, 7, 11}`. -/
theorem bianchiRing_subTwo_iff_nonEuclidean (d : ℕ) (hd : 1 ≤ d) (hsq : Squarefree d) :
    (∀ z ∈ bianchiRing d, ‖z‖ < 2 → z ∈ ({(-1 : ℂ), 0, 1} : Set ℂ)) ↔
      d ∉ ({1, 2, 3, 7, 11} : Set ℕ) := by
  constructor
  · intro hall hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    have hω_mem : bianchiGen d ∈ bianchiRing d :=
      Subring.subset_closure (Set.mem_singleton _)
    have hω_not_in : bianchiGen d ∉ ({(-1 : ℂ), 0, 1} : Set ℂ) := by
      intro hin
      have him_pos : 0 < (bianchiGen d).im := by
        have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
        by_cases h3 : d % 4 = 3
        · simp only [bianchiGen, h3, ↓reduceIte, Complex.div_ofNat_im, Complex.add_im,
            Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
            Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
          linarith
        · simp only [bianchiGen, h3, ↓reduceIte, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
          exact hsd
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hin
      rcases hin with h | h | h <;> simp [h] at him_pos
    have hω_lt : ‖bianchiGen d‖ < 2 := by
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · have h := norm_sq_bianchiRing_mod4_ne_three (d := 1) (by decide) 0 1
        simp only [Int.cast_zero, Int.cast_one, one_mul, zero_add] at h
        norm_num at h
        have h1 : ‖bianchiGen 1‖ ^ 2 = 1 := by
          rcases h with h | h <;> nlinarith [norm_nonneg (bianchiGen 1)]
        nlinarith [norm_nonneg (bianchiGen 1)]
      · have h := norm_sq_bianchiRing_mod4_ne_three (d := 2) (by decide) 0 1
        simp only [Int.cast_zero, Int.cast_one, one_mul, zero_add] at h
        norm_num at h
        nlinarith [norm_nonneg (bianchiGen 2)]
      · have h := norm_sq_bianchiRing_mod4_three (d := 3) (by decide) 0 1
        simp only [Int.cast_zero, Int.cast_one, one_mul, zero_add] at h
        norm_num at h
        have h1 : ‖bianchiGen 3‖ ^ 2 = 1 := by
          rcases h with h | h <;> nlinarith [norm_nonneg (bianchiGen 3)]
        nlinarith [norm_nonneg (bianchiGen 3)]
      · have h := norm_sq_bianchiRing_mod4_three (d := 7) (by decide) 0 1
        simp only [Int.cast_zero, Int.cast_one, one_mul, zero_add] at h
        norm_num at h
        nlinarith [norm_nonneg (bianchiGen 7)]
      · have h := norm_sq_bianchiRing_mod4_three (d := 11) (by decide) 0 1
        simp only [Int.cast_zero, Int.cast_one, one_mul, zero_add] at h
        norm_num at h
        nlinarith [norm_nonneg (bianchiGen 11)]
    exact hω_not_in (hall (bianchiGen d) hω_mem hω_lt)
  · intro hne z hz hnorm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    by_cases h3 : d % 4 = 3
    · have hd15 : 15 ≤ d := by omega
      exact bianchiRing_subTwo_of_mod4_three h3 hd15 hz hnorm
    · obtain ⟨a, b, rfl⟩ := (mem_bianchiRing_iff d z).mp hz
      have hsqR : ‖(a : ℂ) + (b : ℂ) * bianchiGen d‖ ^ 2 < 4 := by
        nlinarith [norm_nonneg ((a : ℂ) + (b : ℂ) * bianchiGen d)]
      rw [norm_sq_bianchiRing_mod4_ne_three h3 a b] at hsqR
      have hsqZ : a ^ 2 + (d : ℤ) * b ^ 2 < 4 := by exact_mod_cast hsqR
      have hd4 : 4 ≤ d := by omega
      have hb0 : b = 0 := by
        by_contra hbne
        have hb2 : 1 ≤ b ^ 2 := by
          have : 0 < b ^ 2 := sq_pos_of_ne_zero hbne
          omega
        have hdZ : (4 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd4
        nlinarith [sq_nonneg a]
      subst hb0
      have ha2 : a ^ 2 < 4 := by nlinarith
      have ha_cases : a = -1 ∨ a = 0 ∨ a = 1 := by
        have : -2 < a ∧ a < 2 := ⟨by nlinarith, by nlinarith⟩
        omega
      rcases ha_cases with rfl | rfl | rfl <;> simp

/-! ### The quadratic subfield `ℚ(√(-d))` and `IsRigidTraceField` -/

/-- The imaginary quadratic subfield `ℚ(√(-d)) ⊆ ℂ` generated by `bianchiGen d`. -/
noncomputable def bianchiField (d : ℕ) : Subfield ℂ :=
  Subfield.closure {bianchiGen d}

/-- `bianchiRing d` is contained in `bianchiField d`. -/
lemma bianchiRing_le_bianchiField (d : ℕ) :
    bianchiRing d ≤ (bianchiField d).toSubring :=
  Subring.closure_le.mpr (by
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact Subfield.subset_closure (Set.mem_singleton _))

/-- Every element of `bianchiField d` (`1 ≤ d`) has the form `p + q * (√d * i)` with `p, q : ℚ`. -/
lemma mem_bianchiField_subset {d : ℕ} (hd : 1 ≤ d) {x : ℂ} (hx : x ∈ bianchiField d) :
    ∃ p q : ℚ, x = (p : ℂ) + (q : ℂ) * ((Real.sqrt (d : ℝ) : ℂ) * Complex.I) := by
  have hsd2 : ((Real.sqrt (d : ℝ) : ℂ) * Complex.I) ^ 2 = -(d : ℂ) := by
    have hsqrt : ((Real.sqrt (d : ℝ) : ℂ)) ^ 2 = (d : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg d), Complex.ofReal_natCast]
    calc ((Real.sqrt (d : ℝ) : ℂ) * Complex.I) ^ 2
        = (Real.sqrt (d : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 := mul_pow _ _ 2
      _ = (d : ℂ) * (-1) := by rw [hsqrt, Complex.I_sq]
      _ = -(d : ℂ) := by ring
  let S : Subfield ℂ :=
    { carrier := { w : ℂ | ∃ p q : ℚ,
        w = (p : ℂ) + (q : ℂ) * ((Real.sqrt (d : ℝ) : ℂ) * Complex.I) }
      zero_mem' := ⟨0, 0, by simp⟩
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, rfl⟩ ⟨p₂, q₂, rfl⟩
        exact ⟨p₁ + p₂, q₁ + q₂, by push_cast; ring⟩
      neg_mem' := by
        rintro _ ⟨p, q, rfl⟩
        exact ⟨-p, -q, by push_cast; ring⟩
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, rfl⟩ ⟨p₂, q₂, rfl⟩
        refine ⟨p₁ * p₂ - q₁ * q₂ * (d : ℚ), p₁ * q₂ + q₁ * p₂, ?_⟩
        push_cast
        linear_combination (q₁ : ℂ) * (q₂ : ℂ) * hsd2
      inv_mem' := by
        rintro _ ⟨p, q, rfl⟩
        by_cases hpq : p = 0 ∧ q = 0
        · rcases hpq with ⟨rfl, rfl⟩
          exact ⟨0, 0, by simp⟩
        · let D : ℚ := p ^ 2 + (d : ℚ) * q ^ 2
          have hDpos : (0 : ℚ) < D := by
            have hdQ : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
            by_cases hp : p = 0
            · have hq : q ≠ 0 := fun hq0 ↦ hpq ⟨hp, hq0⟩
              have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero hq
              nlinarith
            · have hp2 : 0 < p ^ 2 := sq_pos_of_ne_zero hp
              nlinarith [sq_nonneg q]
          have hDne : (D : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
          refine ⟨p / D, -q / D, ?_⟩
          have hmul : ((p : ℂ) + (q : ℂ) * ((Real.sqrt (d : ℝ) : ℂ) * Complex.I)) *
              (((p / D : ℚ) : ℂ) + ((-q / D : ℚ) : ℂ) * ((Real.sqrt (d : ℝ) : ℂ) * Complex.I)) =
              1 := by
            have hDC : (D : ℂ) = (p : ℂ) ^ 2 + (d : ℂ) * (q : ℂ) ^ 2 := by
              simp [D]
            push_cast
            field_simp [hDne]
            linear_combination -(q : ℂ) ^ 2 * hsd2 - hDC
          exact inv_eq_of_mul_eq_one_right hmul }
  have hle : bianchiField d ≤ S :=
    Subfield.closure_le.mpr (by
      intro w hw
      rw [Set.mem_singleton_iff.mp hw]
      by_cases h3 : d % 4 = 3
      · refine ⟨1 / 2, 1 / 2, ?_⟩
        simp only [bianchiGen, h3, ↓reduceIte]
        push_cast; ring
      · refine ⟨0, 1, ?_⟩
        simp only [bianchiGen, h3, ↓reduceIte]
        simp)
  exact hle hx

/-- No rational square equals `5`, `8`, or `12`. -/
lemma rat_sq_ne_of_not_square {c : ℕ} (hc : c = 5 ∨ c = 8 ∨ c = 12) (p : ℚ) :
    p ^ 2 ≠ (c : ℚ) := by
  intro h
  have hnum : p.num.natAbs ^ 2 = c * p.den ^ 2 := by
    have hmul : (p.num : ℚ) ^ 2 = (c : ℚ) * (p.den : ℚ) ^ 2 := by
      have hp : p = (p.num : ℚ) / (p.den : ℚ) := (Rat.num_div_den p).symm
      have hden : (p.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.den_nz
      rw [hp, div_pow] at h
      field_simp [hden] at h
      linarith
    have hZ : p.num ^ 2 = (c : ℤ) * (p.den : ℤ) ^ 2 := by exact_mod_cast hmul
    have hnat := congrArg Int.natAbs hZ
    simpa [Int.natAbs_pow, Int.natAbs_mul] using hnat
  have hcop : Nat.Coprime (p.num.natAbs ^ 2) (p.den ^ 2) := p.reduced.pow 2 2
  have hdvd : p.den ^ 2 ∣ 1 := by
    have h1 : p.den ^ 2 ∣ p.num.natAbs ^ 2 := ⟨c, by linarith⟩
    exact hcop.symm.dvd_of_dvd_mul_left (by simpa using h1)
  have hden1 : p.den = 1 := by
    have hle : p.den ^ 2 ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one hdvd
    nlinarith [p.den_pos]
  rw [hden1, one_pow, mul_one] at hnum
  rcases hc with rfl | rfl | rfl <;>
  · have hlt : p.num.natAbs ≤ 4 := by nlinarith
    interval_cases p.num.natAbs <;> norm_num at hnum

/-- `bianchiField d` is a rigid trace field whenever `1 ≤ d` and `d` is not of the form `3 * q ^ 2`
for `q : ℚ`. -/
theorem bianchiField_isRigidTraceField {d : ℕ} (hd : 1 ≤ d)
    (h3 : ∀ q : ℚ, (d : ℚ) * q ^ 2 ≠ 3) :
    IsRigidTraceField (bianchiField d) := by
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hsq_eq : ∀ x ∈ bianchiField d, ∀ c : ℚ, x ^ 2 = (c : ℂ) →
      (∃ p : ℚ, p ^ 2 = c) ∨ (∃ q : ℚ, -(d : ℚ) * q ^ 2 = c) := by
    intro x hx c hxc
    obtain ⟨p, q, rfl⟩ := mem_bianchiField_subset hd hx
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
      push_cast
      linear_combination (q : ℂ) ^ 2 * hsd2
    rw [hexp] at hxc
    have him := congrArg Complex.im hxc
    have hre := congrArg Complex.re hxc
    simp only [Complex.add_im, Complex.ratCast_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero,
      Complex.add_re, Complex.ratCast_re, Complex.mul_re, mul_zero, sub_zero] at him hre
    have hpq0 : (2 * p * q : ℝ) = 0 := by
      have := mul_eq_zero.mp him
      rcases this with h | h
      · exact_mod_cast h
      · exact absurd h hsd_pos.ne'
    have hpqQ : p = 0 ∨ q = 0 := by
      have : (2 : ℚ) * p * q = 0 := by exact_mod_cast hpq0
      rcases mul_eq_zero.mp this with h2p | hq
      · exact Or.inl ((mul_eq_zero.mp h2p).resolve_left (by norm_num))
      · exact Or.inr hq
    have hreQ : p ^ 2 - (d : ℚ) * q ^ 2 = c := by exact_mod_cast hre
    rcases hpqQ with rfl | rfl
    · right; refine ⟨q, ?_⟩; linarith
    · left; refine ⟨p, ?_⟩; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx h
    rcases hsq_eq x hx (-3) (by simpa using h) with ⟨p, hp⟩ | ⟨q, hq⟩
    · nlinarith [sq_nonneg p]
    · exact h3 q (by linarith)
  · intro x hx h
    rcases hsq_eq x hx 5 (by simpa using h) with ⟨p, hp⟩ | ⟨q, hq⟩
    · exact rat_sq_ne_of_not_square (Or.inl rfl) p hp
    · have hdQ : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
      nlinarith [sq_nonneg q]
  · intro x hx h
    rcases hsq_eq x hx 8 (by simpa using h) with ⟨p, hp⟩ | ⟨q, hq⟩
    · exact rat_sq_ne_of_not_square (Or.inr (Or.inl rfl)) p hp
    · have hdQ : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
      nlinarith [sq_nonneg q]
  · intro x hx h
    rcases hsq_eq x hx 12 (by simpa using h) with ⟨p, hp⟩ | ⟨q, hq⟩
    · exact rat_sq_ne_of_not_square (Or.inr (Or.inr rfl)) p hp
    · have hdQ : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
      nlinarith [sq_nonneg q]

/-- For squarefree `d ≠ 3`, `d` is not of the form `3 * q ^ 2` for any `q : ℚ`. -/
lemma not_three_mul_rat_sq_of_squarefree {d : ℕ} (hsq : Squarefree d) (hd3 : d ≠ 3) (q : ℚ) :
    (d : ℚ) * q ^ 2 ≠ 3 := by
  intro h
  have hmul : (d : ℚ) * (q.num : ℚ) ^ 2 = 3 * (q.den : ℚ) ^ 2 := by
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    rw [hq, div_pow] at h
    field_simp [hden] at h
    linarith
  have hZ : (d : ℤ) * q.num ^ 2 = 3 * (q.den : ℤ) ^ 2 := by exact_mod_cast hmul
  have hnat : d * q.num.natAbs ^ 2 = 3 * q.den ^ 2 := by
    have := congrArg Int.natAbs hZ
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hcop : Nat.Coprime (q.num.natAbs ^ 2) (q.den ^ 2) := q.reduced.pow 2 2
  have ha_dvd : q.num.natAbs ^ 2 ∣ 3 :=
    hcop.dvd_of_dvd_mul_right ⟨d, by linarith⟩
  have ha1 : q.num.natAbs = 1 := by
    have hle : q.num.natAbs ^ 2 ≤ 3 := Nat.le_of_dvd (by decide) ha_dvd
    have hpos : 0 < q.num.natAbs := by
      by_contra h0
      have : q.num.natAbs = 0 := by omega
      rw [this, zero_pow (by decide), mul_zero] at hnat
      have : q.den = 0 := by nlinarith
      exact q.den_nz this
    nlinarith
  rw [ha1, one_pow, mul_one] at hnat
  have hb_unit : IsUnit q.den := hsq q.den ⟨3, by rw [hnat]; ring⟩
  have hb1 : q.den = 1 := Nat.isUnit_iff.mp hb_unit
  rw [hb1, one_pow, mul_one] at hnat
  exact hd3 hnat

/-! ### Polymorphic `SL₂` and `PSL₂` embeddings along injective ring homomorphisms -/

/-- Any ring homomorphism preserves `negOneSL2`. -/
lemma map_negOneSL2 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    Matrix.SpecialLinearGroup.map f (negOneSL2 R) = negOneSL2 S := by
  apply Subtype.ext
  ext i j
  change f (-(1 : Matrix (Fin 2) (Fin 2) R) i j) = (-(1 : Matrix (Fin 2) (Fin 2) S)) i j
  fin_cases i <;> fin_cases j <;> simp

/-- `SpecialLinearGroup.map f` is injective whenever `f` is injective. -/
lemma map_sl2_injective {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) :
    Function.Injective (Matrix.SpecialLinearGroup.map (n := Fin 2) f) := by
  intro a b h
  apply Subtype.ext
  ext i j
  have hij : f (a.1 i j) = f (b.1 i j) :=
    congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) S ↦ M.1 i j) h
  exact hf hij

/-- Induced group homomorphism `PSL2 R →* PSL2 S` from a ring homomorphism `f : R →+* S`. -/
def mapPSL2 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PSL2 R →* PSL2 S :=
  QuotientGroup.map (negOneSubgroup R) (negOneSubgroup S)
    (Matrix.SpecialLinearGroup.map f) (by
      intro g hg
      change Matrix.SpecialLinearGroup.map f g ∈ negOneSubgroup S
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
      rw [map_zpow, map_negOneSL2])

/-- `mapPSL2 f` is injective whenever `f` is injective. -/
lemma mapPSL2_injective {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) : Function.Injective (mapPSL2 f) := by
  rw [injective_iff_map_eq_one]
  intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hmem : Matrix.SpecialLinearGroup.map f g ∈ negOneSubgroup S :=
    (QuotientGroup.eq_one_iff (Matrix.SpecialLinearGroup.map f g)).mp hq
  apply (QuotientGroup.eq_one_iff g).mpr
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  refine Subgroup.mem_zpowers_iff.mpr ⟨k, map_sl2_injective hf ?_⟩
  rw [map_zpow, map_negOneSL2, hk]

/-- Ring inclusion `bianchiRing d →+* bianchiField d`. -/
noncomputable def bianchiRingToField (d : ℕ) : bianchiRing d →+* bianchiField d :=
  Subring.inclusion (bianchiRing_le_bianchiField d)

lemma bianchiRingToField_injective (d : ℕ) : Function.Injective (bianchiRingToField d) :=
  Subring.inclusion_injective (bianchiRing_le_bianchiField d)

/-- Group embedding `BianchiSL2 d →* SL₂(bianchiField d)`. -/
noncomputable def bianchiSL2ToField (d : ℕ) :
    BianchiSL2 d →* Matrix.SpecialLinearGroup (Fin 2) (bianchiField d) :=
  Matrix.SpecialLinearGroup.map (bianchiRingToField d)

lemma bianchiSL2ToField_injective (d : ℕ) : Function.Injective (bianchiSL2ToField d) :=
  map_sl2_injective (bianchiRingToField_injective d)

/-- Group embedding `BianchiPSL2 d →* PSL2 (bianchiField d)`. -/
noncomputable def bianchiPSL2ToField (d : ℕ) :
    BianchiPSL2 d →* PSL2 (bianchiField d) :=
  mapPSL2 (bianchiRingToField d)

lemma bianchiPSL2ToField_injective (d : ℕ) : Function.Injective (bianchiPSL2ToField d) :=
  mapPSL2_injective (bianchiRingToField_injective d)

/-- The subfield `ℚ ⊆ ℂ` (`⊥ : Subfield ℂ`) is a rigid trace field. -/
theorem ratSubfield_isRigidTraceField : IsRigidTraceField (⊥ : Subfield ℂ) := by
  let S : Subfield ℂ :=
    { carrier := Set.range ((↑) : ℚ → ℂ)
      zero_mem' := ⟨0, by simp⟩
      one_mem' := ⟨1, by simp⟩
      add_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p + q, by push_cast; rfl⟩
      neg_mem' := by rintro _ ⟨p, rfl⟩; exact ⟨-p, by push_cast; rfl⟩
      mul_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p * q, by push_cast; rfl⟩
      inv_mem' := by rintro _ ⟨p, rfl⟩; exact ⟨p⁻¹, by push_cast; rfl⟩ }
  have hmem : ∀ x ∈ (⊥ : Subfield ℂ), ∃ p : ℚ, x = (p : ℂ) := by
    intro x hx
    obtain ⟨p, hp⟩ := (bot_le : (⊥ : Subfield ℂ) ≤ S) hx
    exact ⟨p, hp.symm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx h
    obtain ⟨p, rfl⟩ := hmem x hx
    have : p ^ 2 = -3 := by exact_mod_cast h
    nlinarith [sq_nonneg p]
  · intro x hx h
    obtain ⟨p, rfl⟩ := hmem x hx
    exact rat_sq_ne_of_not_square (Or.inl rfl) p (by exact_mod_cast h)
  · intro x hx h
    obtain ⟨p, rfl⟩ := hmem x hx
    exact rat_sq_ne_of_not_square (Or.inr (Or.inl rfl)) p (by exact_mod_cast h)
  · intro x hx h
    obtain ⟨p, rfl⟩ := hmem x hx
    exact rat_sq_ne_of_not_square (Or.inr (Or.inr rfl)) p (by exact_mod_cast h)

end KappaPred.BianchiRing
