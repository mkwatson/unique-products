/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.Order

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Theorem 3: Trace gap, torsion-freeness, and discreteness of `q7Group`

This file proves `Depth1.TraceGap.q7Group_trace_gap`:
1. `q7Group` is torsion-free (`IsMulTorsionFree q7Group`) and has no element of order `2`.
2. Every nontrivial `g ∈ q7Group` with `‖tr(g)‖ < 2√2` satisfies `tr(g) = ±ω̄` (`‖tr(g)‖ = √2`).
3. Every nontrivial `g ∈ q7Group` satisfies the explicit discreteness gap
   `1 / 4 ≤ sl2FrobSq (g.1 - 1)`.
-/

@[expose] public section

namespace Depth1.TraceGap

open Complex Matrix UPMech UPMech.SL2 Depth1 Depth1.Order

/-! ### Trace congruence and finite classification of small traces in `ℤ[ω]` -/

/-- Augmentation trace law: `φ₄(r0Tr x) = 2 * chi4 x` in `ZMod 4`. -/
lemma phi4_r0Tr (x : R0) : ZW.phi4 (r0Tr x) = 2 * chi4 x := by
  simp only [r0Tr, chi4, map_add, map_mul]
  have h2 : ZW.phi4 ⟨2, 0⟩ = 2 := by decide
  have hwb : ZW.phi4 ZW.omegaBar = 2 := by decide
  have hm2w : ZW.phi4 ⟨0, -2⟩ = 2 := by decide
  rw [h2, hwb, hm2w]
  ring

/-- `r0Norm (x - 1) = r0Norm x - r0Tr x + 1`. -/
lemma r0Norm_sub_one (x : R0) : r0Norm (r0Sub x r0One) = r0Norm x - r0Tr x + 1 := by
  ext <;> simp [r0Norm, r0Sub, r0One, r0Mul, r0Conj, r0Tr, ZW.omegaBar] <;> ring

/-- `r0Norm (x + 1) = r0Norm x + r0Tr x + 1`. -/
lemma r0Norm_add_one (x : R0) : r0Norm (r0Add x r0One) = r0Norm x + r0Tr x + 1 := by
  ext <;> simp [r0Norm, r0Add, r0One, r0Mul, r0Conj, r0Tr, ZW.omegaBar] <;> ring

/-- Classification of elements `z ∈ ℤ[ω]` with `N(z) < 8` and `φ₄(z) = 2`. -/
lemma zw_small_of_phi4_two (z : ZW) (hnorm : z.normInt < 8) (hphi : ZW.phi4 z = 2) :
    z = ⟨2, 0⟩ ∨ z = ⟨-2, 0⟩ ∨ z = ZW.omegaBar ∨ z = -ZW.omegaBar := by
  unfold ZW.normInt at hnorm
  have h4 : (2 * z.u + z.v) ^ 2 + 7 * z.v ^ 2 < 32 := by nlinarith
  have hv_bd : -2 ≤ z.v ∧ z.v ≤ 2 := by
    constructor <;> nlinarith [sq_nonneg (2 * z.u + z.v)]
  have huv_bd : -5 ≤ 2 * z.u + z.v ∧ 2 * z.u + z.v ≤ 5 := by
    constructor <;> nlinarith [sq_nonneg z.v]
  have hu_bd : -3 ≤ z.u ∧ z.u ≤ 3 := by omega
  have hmod : (z.u + 3 * z.v) % 4 = 2 := by
    have hval : ((z.u + 3 * z.v : ℤ) : ZMod 4) = 2 := by
      simpa [ZW.phi4, Int.cast_add, Int.cast_mul, Int.cast_ofNat] using hphi
    have hv' : (((z.u + 3 * z.v : ℤ) : ZMod 4).val : ℤ) = 2 := by
      rw [hval]; rfl
    have hcast : (((z.u + 3 * z.v : ℤ) : ZMod 4).val : ℤ) = (z.u + 3 * z.v) % 4 := by
      simpa using ZMod.val_intCast (n := 4) (z.u + 3 * z.v)
    omega
  rcases z with ⟨u, v⟩
  dsimp only at hnorm hv_bd hu_bd hmod
  -- Finite case split on `v ∈ {-2, -1, 0, 1, 2}` and `u ∈ {-3, ..., 3}`.
  have hv_cases : v = -2 ∨ v = -1 ∨ v = 0 ∨ v = 1 ∨ v = 2 := by omega
  have hu_cases : u = -3 ∨ u = -2 ∨ u = -1 ∨ u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
  rcases hv_cases with rfl | rfl | rfl | rfl | rfl <;>
    rcases hu_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr rfl))
    | omega

/-! ### Trace gap for nontrivial elements of `q7Group` -/

/-- Every nontrivial `g ∈ q7Group` with `‖tr(g)‖ < 2√2` has `tr(g) = ±ω̄`. -/
lemma trace_eq_pm_wbC_of_lt {g : SL2C} (hg : g ∈ q7Group) (hne : g ≠ 1)
    (hlt : ‖Matrix.trace g.1‖ < 2 * Real.sqrt 2) :
    Matrix.trace g.1 = wbC ∨ Matrix.trace g.1 = -wbC := by
  rcases hg with ⟨X, hXn, hXc, hXm⟩
  have htr : Matrix.trace g.1 = zwToC (r0Tr X) := by
    rw [← hXm, r0ToMat_trace]
  have hsq : ((r0Tr X).normInt : ℝ) < 8 := by
    rw [zw_normInt_eq_normSq, ← htr, ← Complex.sq_norm]
    have h2 : (2 * Real.sqrt 2) ^ 2 = 8 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [norm_nonneg (Matrix.trace g.1), Real.sqrt_nonneg 2]
  have hnorm_lt : (r0Tr X).normInt < 8 := by exact_mod_cast hsq
  have hphi : ZW.phi4 (r0Tr X) = 2 := by
    rw [phi4_r0Tr, hXc, mul_one]
  rcases zw_small_of_phi4_two (r0Tr X) hnorm_lt hphi with h2 | hm2 | hwb | hmwb
  · exfalso
    have hn0 : r0Norm (r0Sub X r0One) = 0 := by
      rw [r0Norm_sub_one, hXn, h2]; decide
    have hsub0 := r0Norm_eq_zero_imp _ hn0
    have hX1 : X = r0One := by
      apply R0.ext
      · exact sub_eq_zero.mp (congrArg R0.c0 hsub0)
      · exact sub_eq_zero.mp (congrArg R0.c1 hsub0)
      · exact sub_eq_zero.mp (congrArg R0.c2 hsub0)
      · exact sub_eq_zero.mp (congrArg R0.c3 hsub0)
    apply hne
    apply Subtype.ext
    rw [← hXm, hX1, r0ToMat_one]
    rfl
  · exfalso
    have hn0 : r0Norm (r0Add X r0One) = 0 := by
      rw [r0Norm_add_one, hXn, hm2]; decide
    have hadd0 := r0Norm_eq_zero_imp _ hn0
    have hXm1 : X = r0Neg r0One := by
      apply R0.ext
      · exact eq_neg_of_add_eq_zero_left (congrArg R0.c0 hadd0)
      · exact eq_neg_of_add_eq_zero_left (congrArg R0.c1 hadd0)
      · exact eq_neg_of_add_eq_zero_left (congrArg R0.c2 hadd0)
      · exact eq_neg_of_add_eq_zero_left (congrArg R0.c3 hadd0)
    rw [hXm1] at hXc
    exact absurd hXc (by decide)
  · left; rw [htr, hwb, zwToC_omegaBar]
  · right; rw [htr, hmwb, map_neg, zwToC_omegaBar]

/-! ### Torsion-freeness and `NoOrderTwo` -/

private lemma diag_pow (a b : ℂ) (n : ℕ) :
    (!![a, (0 : ℂ); 0, b] : Matrix (Fin 2) (Fin 2) ℂ) ^ n = !![a ^ n, 0; 0, b ^ n] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

/-- Every finite-order element of `q7Group` is `1`. -/
private lemma q7Group_eq_one_of_pow_eq_one (x : q7Group) {n : ℕ} (hn : n ≠ 0) (hpow : x ^ n = 1) :
    x = 1 := by
  rcases x with ⟨g, hg⟩
  apply Subtype.ext
  by_contra hne
  have hgn : g ^ n = 1 := congrArg Subtype.val hpow
  set t : ℂ := Matrix.trace g.1
  obtain ⟨s, hs⟩ := exists_csqrt (t ^ 2 - 4)
  let lam : ℂ := (t + s) / 2
  have hroot : lam ^ 2 - t * lam + 1 = 0 := by
    dsimp only [lam]; linear_combination hs / 4
  have hlam : lam ≠ 0 := by
    intro h0; rw [h0] at hroot; norm_num at hroot
  have hsum : lam + lam⁻¹ = t := by
    apply mul_left_cancel₀ hlam
    linear_combination hroot + mul_inv_cancel₀ hlam
  have hlt22 : (2 : ℝ) < 2 * Real.sqrt 2 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    linarith
  have hwb_im_ne : wbC.im ≠ 0 := by
    simp only [wbC, ne_eq, neg_eq_zero, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false]
    exact ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  by_cases hne_eig : lam = lam⁻¹
  · have hlam2 : lam ^ 2 = 1 := by
      calc lam ^ 2 = lam * lam := sq lam
        _ = lam * lam⁻¹ := by rw [← hne_eig]
        _ = 1 := mul_inv_cancel₀ hlam
    have hlam_pm : lam = 1 ∨ lam = -1 := sq_eq_one_iff.mp hlam2
    have ht_pm : t = 2 ∨ t = -2 := by
      rcases hlam_pm with h1 | hm1
      · left; rw [← hsum, h1]; norm_num
      · right; rw [← hsum, hm1]; norm_num
    have htn : ‖t‖ < 2 * Real.sqrt 2 := by
      rcases ht_pm with h2 | hm2
      · rw [h2]; simpa using hlt22
      · rw [hm2]; simpa using hlt22
    rcases trace_eq_pm_wbC_of_lt hg hne htn with hwb | hmwb
    · rcases ht_pm with h2 | hm2
      · have him := congrArg Complex.im (h2.symm.trans hwb)
        simp at him; exact hwb_im_ne him.symm
      · have him := congrArg Complex.im (hm2.symm.trans hwb)
        simp at him; exact hwb_im_ne him.symm
    · rcases ht_pm with h2 | hm2
      · have him := congrArg Complex.im (h2.symm.trans hmwb)
        simp only [Complex.im_ofNat, Complex.neg_im] at him
        exact hwb_im_ne (by linarith)
      · have him := congrArg Complex.im (hm2.symm.trans hmwb)
        simp only [Complex.neg_im, Complex.im_ofNat] at him
        exact hwb_im_ne (by linarith)
  · obtain ⟨P, hP⟩ := sl2_diagonalize g lam hlam hne_eig hroot
    have hpow_conj : (P * g * P⁻¹) ^ n = 1 := by
      rw [conj_pow, hgn, mul_one, mul_inv_cancel]
    have hpow_mat : (P * g * P⁻¹).1 ^ n = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_pow, hpow_conj, Matrix.SpecialLinearGroup.coe_one]
    rw [hP, diag_pow] at hpow_mat
    have hlamn : lam ^ n = 1 := by
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hpow_mat
      simpa using h00
    have hnorm_lam : ‖lam‖ = 1 := by
      have h1 : ‖lam‖ ^ n = 1 := by
        rw [← norm_pow, hlamn, norm_one]
      have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
      rcases lt_trichotomy ‖lam‖ 1 with hlt | heq | hgt
      · exfalso
        have : ‖lam‖ ^ n < 1 ^ n := pow_lt_pow_left₀ hlt hpos.le hn
        rw [one_pow] at this; linarith
      · exact heq
      · exfalso
        have : 1 ^ n < ‖lam‖ ^ n := pow_lt_pow_left₀ hgt zero_le_one hn
        rw [one_pow] at this; linarith
    have hinv_conj : lam⁻¹ = starRingEnd ℂ lam := by
      have hmul : lam * starRingEnd ℂ lam = 1 := by
        rw [Complex.mul_conj, ← Complex.sq_norm, hnorm_lam]
        norm_num
      exact inv_eq_of_mul_eq_one_right hmul
    have ht_im : t.im = 0 := by
      rw [← hsum, hinv_conj]
      simp
    have ht_le : ‖t‖ ≤ 2 := by
      rw [← hsum]
      calc ‖lam + lam⁻¹‖ ≤ ‖lam‖ + ‖lam⁻¹‖ := norm_add_le _ _
        _ = 1 + 1 := by rw [norm_inv, hnorm_lam, inv_one]
        _ = 2 := by norm_num
    rcases trace_eq_pm_wbC_of_lt hg hne (lt_of_le_of_lt ht_le hlt22) with hwb | hmwb
    · have him : wbC.im = 0 := by rw [← hwb]; exact ht_im
      exact hwb_im_ne him
    · have him : (-wbC).im = 0 := by rw [← hmwb]; exact ht_im
      rw [Complex.neg_im, neg_eq_zero] at him
      exact hwb_im_ne him

/-- `q7Group` is torsion-free (`IsMulTorsionFree q7Group`). -/
lemma q7Group_isMulTorsionFree : IsMulTorsionFree q7Group where
  eq_of_pow_eq_pow_of_commute {n} hn {a b} hab hpow := by
    have hgn : (a * b⁻¹) ^ n = 1 := by
      rw [hab.inv_right.mul_pow, hpow, inv_pow, mul_inv_cancel]
    exact mul_inv_eq_one.mp (q7Group_eq_one_of_pow_eq_one (a * b⁻¹) hn hgn)

/-- `q7Group` has no element of order `2`. -/
lemma q7Group_noOrderTwo : NoOrderTwo q7Group := by
  intro g hsq
  have hpow : g ^ 2 = 1 := by rw [sq]; exact hsq
  exact q7Group_eq_one_of_pow_eq_one g (by norm_num) hpow

/-! ### Explicit discreteness gap `1 / 4 ≤ sl2FrobSq (g - 1)` -/

/-- For every `M : Matrix (Fin 2) (Fin 2) ℂ`, `‖tr(M) - 2‖² ≤ 2 * sl2FrobSq (M - 1)`. -/
private lemma trace_sub_two_sq_le_two_frob (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖Matrix.trace M - 2‖ ^ 2 ≤ 2 * sl2FrobSq (M - 1) := by
  have htr : Matrix.trace M - 2 = (M - 1) 0 0 + (M - 1) 1 1 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
      ↓reduceIte]
    ring
  rw [htr]
  have htri : ‖(M - 1) 0 0 + (M - 1) 1 1‖ ≤ ‖(M - 1) 0 0‖ + ‖(M - 1) 1 1‖ := norm_add_le _ _
  have hsq : ‖(M - 1) 0 0 + (M - 1) 1 1‖ ^ 2 ≤ (‖(M - 1) 0 0‖ + ‖(M - 1) 1 1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  unfold sl2FrobSq
  nlinarith [sq_nonneg (‖(M - 1) 0 0‖ - ‖(M - 1) 1 1‖),
    sq_nonneg ‖(M - 1) 0 1‖, sq_nonneg ‖(M - 1) 1 0‖]

/-- Every nontrivial `g ∈ q7Group` satisfies `1 / 4 ≤ sl2FrobSq (g - 1)`. -/
lemma q7Group_frob_gap {g : SL2C} (hg : g ∈ q7Group) (hne : g ≠ 1) :
    (1 / 4 : ℝ) ≤ sl2FrobSq (g.1 - 1) := by
  have hcs := trace_sub_two_sq_le_two_frob g.1
  by_cases hlt : ‖Matrix.trace g.1‖ < 2 * Real.sqrt 2
  · rcases trace_eq_pm_wbC_of_lt hg hne hlt with hwb | hmwb
    · have hnorm : ‖Matrix.trace g.1 - 2‖ ^ 2 = 4 := by
        rw [hwb, Complex.sq_norm, Complex.normSq_apply]
        have h7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
        simp [wbC]
        nlinarith
      linarith
    · have hnorm : ‖Matrix.trace g.1 - 2‖ ^ 2 = 8 := by
        rw [hmwb, Complex.sq_norm, Complex.normSq_apply]
        have h7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
        simp [wbC]
        nlinarith
      linarith
  · push Not at hlt
    have hsub : 2 * Real.sqrt 2 - 2 ≤ ‖Matrix.trace g.1 - 2‖ := by
      have hrev := norm_sub_norm_le (Matrix.trace g.1) (2 : ℂ)
      rw [Complex.norm_ofNat] at hrev
      linarith
    have hpos : 0 ≤ 2 * Real.sqrt 2 - 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hsq : (2 * Real.sqrt 2 - 2) ^ 2 ≤ ‖Matrix.trace g.1 - 2‖ ^ 2 :=
      pow_le_pow_left₀ hpos hsub 2
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnum : (1 / 2 : ℝ) ≤ (2 * Real.sqrt 2 - 2) ^ 2 := by
      have h42 : 4 * Real.sqrt 2 ≤ 23 / 4 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      nlinarith
    linarith

/-! ### Theorem 3 -/

/-- **Theorem 3 (Trace gap, torsion-freeness, and discreteness of `q7Group`)**: `q7Group` is
torsion-free, has no element of order `2`, satisfies `tr(g) = ±ω̄` (`‖tr(g)‖ = √2`) for every
nontrivial element with `‖tr(g)‖ < 2 √2`, and is discrete with `1 / 4 ≤ sl2FrobSq (g - 1)`. -/
theorem q7Group_trace_gap :
    IsMulTorsionFree q7Group ∧ NoOrderTwo q7Group ∧
      (∀ g ∈ q7Group, g ≠ 1 → ‖Matrix.trace g.1‖ < 2 * Real.sqrt 2 →
        Matrix.trace g.1 = wbC ∨ Matrix.trace g.1 = -wbC) ∧
      (∀ g ∈ q7Group, g ≠ 1 → (1 / 4 : ℝ) ≤ sl2FrobSq (g.1 - 1)) :=
  ⟨q7Group_isMulTorsionFree, q7Group_noOrderTwo,
    fun _ hg hne hlt ↦ trace_eq_pm_wbC_of_lt hg hne hlt,
    fun _ hg hne ↦ q7Group_frob_gap hg hne⟩

end Depth1.TraceGap
end
