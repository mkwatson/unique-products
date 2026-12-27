/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Depth.Inv.Counterexamples
public import Order.Depth.Inv.TraceObstructions
public import Order.Hyperbolic3.PeakFree.AxisGap

import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-elementary discrete depth-1 Schottky group: Theorem 12

This file proves Theorem 12 (`schottkyGroup_nonElementary_depthOne`): the explicit 2-generator
Schottky subgroup `schottkyGroup = Subgroup.closure {axisGapGen, schottkyB} ≤ SL(2, ℂ)` is
isomorphic to `FreeGroup (Fin 2)`, torsion-free, discrete (`IsDiscreteSL2`), non-abelian, contains
`axisGapGen` (`‖tr‖ = 1.9 < 2`), satisfies `AxisGap`, and realizes exact
`sl2PairingDepth schottkyGroup = 1`.
-/

@[expose] public section

noncomputable section

namespace DepthInv.Schottky

open Complex Matrix Finset UPMech UPMech.Game UPMech.SL2 UPMech.AxisGap DepthInv DepthInv.Basic
  DepthInv.Counterexamples DepthInv.TraceObstructions

/-! ### Basic properties of `exampleLam`, `axisGapGen`, and `schottkyB` -/

private lemma exampleLam_im_bounds :
    (232 : ℝ) / 100 < exampleLam.im ∧ exampleLam.im < (234 : ℝ) / 100 := by
  dsimp only [exampleLam]
  have h1 : (274 : ℝ) / 10 < Real.sqrt (761 / 100) * 10 := by
    have hsq : ((274 : ℝ) / 10) ^ 2 < 761 := by norm_num
    have hrt : (274 : ℝ) / 100 < Real.sqrt (761 / 100) := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 274 / 100 by norm_num)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have h2 : Real.sqrt (761 / 100) < (278 : ℝ) / 100 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 278 / 100 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

private lemma exampleLam_norm_eq_im : ‖exampleLam‖ = exampleLam.im := by
  have him : 0 ≤ exampleLam.im := by linarith [exampleLam_im_bounds.1]
  have hsq : ‖exampleLam‖ ^ 2 = exampleLam.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [exampleLam, sq]
  nlinarith [norm_nonneg exampleLam]

private lemma exampleLam_norm_bounds :
    (232 : ℝ) / 100 < ‖exampleLam‖ ∧ ‖exampleLam‖ < (234 : ℝ) / 100 := by
  rw [exampleLam_norm_eq_im]
  exact exampleLam_im_bounds

private lemma exampleLam_add_inv_eq : exampleLam + exampleLam⁻¹ = ⟨0, 19 / 10⟩ := by
  have hmul : exampleLam * (exampleLam + exampleLam⁻¹) = exampleLam * ⟨0, 19 / 10⟩ := by
    rw [mul_add, mul_inv_cancel₀ exampleLam_ne_zero]
    have hsq : Real.sqrt (761 / 100) ^ 2 = 761 / 100 := Real.sq_sqrt (by norm_num)
    apply Complex.ext
    · simp only [exampleLam, Complex.add_re, Complex.mul_re, Complex.one_re]
      nlinarith
    · simp only [exampleLam, Complex.add_im, Complex.mul_im, Complex.one_im]
      ring
  exact mul_left_cancel₀ exampleLam_ne_zero hmul

private lemma exampleLam_trace_eq : Matrix.trace axisGapGen.1 = ⟨0, 19 / 10⟩ := by
  rw [sl2_trace]
  simpa [axisGapGen] using exampleLam_add_inv_eq

private lemma exampleLam_trace_norm : ‖Matrix.trace axisGapGen.1‖ = 19 / 10 := by
  rw [exampleLam_trace_eq]
  have hsq : ‖(⟨0, 19 / 10⟩ : ℂ)‖ ^ 2 = (19 / 10 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
  nlinarith [norm_nonneg (⟨0, 19 / 10⟩ : ℂ)]

private lemma exampleLam_sub_inv_norm :
    ‖exampleLam - exampleLam⁻¹‖ = ‖exampleLam‖ + ‖exampleLam‖⁻¹ := by
  have hinv : exampleLam⁻¹ = ⟨0, -(exampleLam.im)⁻¹⟩ := by
    apply mul_left_cancel₀ exampleLam_ne_zero
    rw [mul_inv_cancel₀ exampleLam_ne_zero]
    have him : exampleLam.im ≠ 0 := by linarith [exampleLam_im_bounds.1]
    apply Complex.ext
    · rw [Complex.mul_re, Complex.one_re]
      have hre : exampleLam.re = 0 := rfl
      rw [hre]; simp [mul_inv_cancel₀ him]
    · simp [exampleLam]
  have hsub : exampleLam - exampleLam⁻¹ = ⟨0, exampleLam.im + (exampleLam.im)⁻¹⟩ := by
    rw [hinv]
    apply Complex.ext <;> simp [exampleLam]
  rw [hsub, exampleLam_norm_eq_im]
  have hpos : 0 ≤ exampleLam.im + (exampleLam.im)⁻¹ := by
    have : 0 < exampleLam.im := by linarith [exampleLam_im_bounds.1]
    positivity
  have hsq : ‖(⟨0, exampleLam.im + (exampleLam.im)⁻¹⟩ : ℂ)‖ ^ 2 =
      (exampleLam.im + (exampleLam.im)⁻¹) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  nlinarith [norm_nonneg (⟨0, exampleLam.im + (exampleLam.im)⁻¹⟩ : ℂ)]

/-- Explicit upper bound `axisCeilingNum exampleLam < 400`. -/
private lemma axisCeilingNum_exampleLam_lt : axisCeilingNum exampleLam < 400 := by
  unfold axisCeilingNum
  set L : ℝ := ‖exampleLam‖
  set M : ℝ := L⁻¹
  set Δ : ℝ := ‖exampleLam - exampleLam⁻¹‖
  set T : ℝ := ‖exampleLam + exampleLam⁻¹‖
  have hL := exampleLam_norm_bounds
  have hL_pos : 0 < L := by linarith
  have hM_lo : (42 : ℝ) / 100 < M := by
    dsimp only [M]
    rw [lt_inv_comm₀ (by norm_num) hL_pos]
    linarith
  have hM_hi : M < (44 : ℝ) / 100 := by
    dsimp only [M]
    rw [inv_lt_comm₀ hL_pos (by norm_num)]
    linarith
  have hT : T = 19 / 10 := by
    dsimp only [T]
    rw [exampleLam_add_inv_eq, ← exampleLam_trace_eq]
    exact exampleLam_trace_norm
  have hΔ : Δ = L + M := exampleLam_sub_inv_norm
  have hΔ_gt : (274 : ℝ) / 100 < Δ := by rw [hΔ]; linarith
  set r₀ : ℝ := (L - 1) / (1 + M)
  have hr₀_gt : (9 : ℝ) / 10 < r₀ := by
    dsimp only [r₀]
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hrΔ_gt : (2 : ℝ) < r₀ * Δ := by nlinarith
  have hA_num : Real.sqrt (2 + L ^ 2 + M ^ 2 + 2 * (L + M)) < 4 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 4 by norm_num)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hA_lt : Real.sqrt (2 + L ^ 2 + M ^ 2 + 2 * (L + M)) / (r₀ * Δ) < 2 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hB_num : Real.sqrt (2 + L ^ 2 + M ^ 2 + 2 * T) < 4 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 4 by norm_num)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hB_lt : Real.sqrt (2 + L ^ 2 + M ^ 2 + 2 * T) / Δ < 2 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hLM_rt : Real.sqrt (L ^ 2 + M ^ 2) < 3 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 3 by norm_num)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have h2_rt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hA_nn : 0 ≤ Real.sqrt (2 + L ^ 2 + M ^ 2 + 2 * (L + M)) / (r₀ * Δ) := by
    have : 0 < r₀ * Δ := by linarith
    positivity
  have hB_nn : 0 ≤ Real.sqrt (2 + L ^ 2 + M ^ 2 + 2 * T) / Δ := by
    have : 0 < Δ := by linarith
    positivity
  have hsum_lt : Real.sqrt (2 + L ^ 2 + M ^ 2 + 2 * (L + M)) / (r₀ * Δ) *
      Real.sqrt (L ^ 2 + M ^ 2) +
      Real.sqrt (2 + L ^ 2 + M ^ 2 + 2 * T) / Δ * Real.sqrt 2 < 10 := by
    nlinarith [Real.sqrt_nonneg (L ^ 2 + M ^ 2), Real.sqrt_nonneg 2]
  have hsum_nn : 0 ≤ Real.sqrt (2 + L ^ 2 + M ^ 2 + 2 * (L + M)) / (r₀ * Δ) *
      Real.sqrt (L ^ 2 + M ^ 2) +
      Real.sqrt (2 + L ^ 2 + M ^ 2 + 2 * T) / Δ * Real.sqrt 2 := by positivity
  nlinarith

/-! ### Four ping-pong cones and `ℓ^∞` norm expansion -/

/-- `ℓ^∞` norm `max ‖v.1‖ ‖v.2‖` on `ℂ²`. -/
private def vecN (v : ℂ × ℂ) : ℝ :=
  max ‖v.1‖ ‖v.2‖

private lemma vecN_nonneg (v : ℂ × ℂ) : 0 ≤ vecN v :=
  le_max_of_le_left (norm_nonneg _)

private lemma vecN_pos_of_ne_zero {v : ℂ × ℂ} (hv : v ≠ 0) : 0 < vecN v := by
  by_contra hle
  push Not at hle
  apply hv
  have h1 : ‖v.1‖ ≤ 0 := (le_max_left _ _).trans hle
  have h2 : ‖v.2‖ ≤ 0 := (le_max_right _ _).trans hle
  exact Prod.ext (norm_le_zero_iff.mp h1) (norm_le_zero_iff.mp h2)

private lemma vecN_smul (c : ℂ) (v : ℂ × ℂ) : vecN (c * v.1, c * v.2) = ‖c‖ * vecN v := by
  dsimp only [vecN]
  rw [norm_mul, norm_mul, mul_max_of_nonneg _ _ (norm_nonneg c)]

private lemma vecN_add_ge (u v : ℂ × ℂ) : vecN u - vecN v ≤ vecN (u.1 + v.1, u.2 + v.2) := by
  dsimp only [vecN]
  have h1 : ‖u.1‖ - ‖v.1‖ ≤ ‖u.1 + v.1‖ := by
    have := norm_sub_norm_le u.1 (-v.1)
    simpa [sub_neg_eq_add] using this
  have h2 : ‖u.2‖ - ‖v.2‖ ≤ ‖u.2 + v.2‖ := by
    have := norm_sub_norm_le u.2 (-v.2)
    simpa [sub_neg_eq_add] using this
  have hl : ‖u.1‖ - max ‖v.1‖ ‖v.2‖ ≤ max ‖u.1 + v.1‖ ‖u.2 + v.2‖ := by
    have := le_max_left ‖v.1‖ ‖v.2‖
    have := le_max_left ‖u.1 + v.1‖ ‖u.2 + v.2‖
    linarith
  have hr : ‖u.2‖ - max ‖v.1‖ ‖v.2‖ ≤ max ‖u.1 + v.1‖ ‖u.2 + v.2‖ := by
    have := le_max_right ‖v.1‖ ‖v.2‖
    have := le_max_right ‖u.1 + v.1‖ ‖u.2 + v.2‖
    linarith
  rw [sub_le_iff_le_add]
  exact max_le (by linarith) (by linarith)

/-- Cayley-Hamilton identity `W (W v) + v = tr(W) • (W v)` in `SL(2, ℂ)`. -/
private lemma sl2_cayley_hamilton (W : SL2C) (v : ℂ × ℂ) :
    ((sl2Act W (sl2Act W v)).1 + v.1, (sl2Act W (sl2Act W v)).2 + v.2) =
      (Matrix.trace W.1 * (sl2Act W v).1, Matrix.trace W.1 * (sl2Act W v).2) := by
  have hdet := sl2_det W
  rw [sl2_trace]
  apply Prod.ext <;> dsimp only [sl2Act]
  · linear_combination -v.1 * hdet
  · linear_combination -v.2 * hdet

/-- The four pairwise disjoint Schottky cones in `ℂ² \ {0}` indexed by `Fin 4`:
`0 = A₊` (`2 ‖v₂‖ ≤ ‖v₁‖`), `1 = B₊` (`10 ‖v₁ - v₂‖ ≤ ‖v₁ + v₂‖`),
`2 = A₋` (`2 ‖v₁‖ ≤ ‖v₂‖`), `3 = B₋` (`10 ‖v₁ + v₂‖ ≤ ‖v₁ - v₂‖`). -/
private def inCone (r : Fin 4) (v : ℂ × ℂ) : Prop :=
  v ≠ 0 ∧ match r with
  | ⟨0, _⟩ => 2 * ‖v.2‖ ≤ ‖v.1‖
  | ⟨1, _⟩ => 10 * ‖v.1 - v.2‖ ≤ ‖v.1 + v.2‖
  | ⟨2, _⟩ => 2 * ‖v.1‖ ≤ ‖v.2‖
  | ⟨3, _⟩ => 10 * ‖v.1 + v.2‖ ≤ ‖v.1 - v.2‖

/-- Canonical unit-norm (`vecN = 1`) vector in each of the four cones. -/
private def coneVec : Fin 4 → ℂ × ℂ
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (1, 1)
  | ⟨2, _⟩ => (0, 1)
  | ⟨3, _⟩ => (1, -1)

private lemma coneVec_inCone (r : Fin 4) : inCone r (coneVec r) := by
  fin_cases r
  · exact ⟨by simp [coneVec], by simp [coneVec]⟩
  · refine ⟨by simp [coneVec], ?_⟩
    change 10 * ‖(1 : ℂ) - 1‖ ≤ ‖(1 : ℂ) + 1‖
    simp
  · exact ⟨by simp [coneVec], by simp [coneVec]⟩
  · refine ⟨by simp [coneVec], ?_⟩
    change 10 * ‖(1 : ℂ) + (-1)‖ ≤ ‖(1 : ℂ) - (-1)‖
    simp

private lemma coneVec_vecN (r : Fin 4) : vecN (coneVec r) = 1 := by
  fin_cases r <;> simp [coneVec, vecN]

private lemma inCone_disjoint {r₁ r₂ : Fin 4} (hne : r₁ ≠ r₂) {v : ℂ × ℂ}
    (h1 : inCone r₁ v) (h2 : inCone r₂ v) : False := by
  have hpos : 0 < vecN v := vecN_pos_of_ne_zero h1.1
  have hA_ratio : ∀ {w : ℂ × ℂ}, (2 * ‖w.2‖ ≤ ‖w.1‖ ∨ 2 * ‖w.1‖ ≤ ‖w.2‖) →
      ‖w.1 + w.2‖ ≤ 3 * ‖w.1 - w.2‖ ∧ ‖w.1 - w.2‖ ≤ 3 * ‖w.1 + w.2‖ := by
    intro w hw
    have ha1 : ‖w.1 + w.2‖ ≤ ‖w.1‖ + ‖w.2‖ := norm_add_le _ _
    have ha2 : ‖w.1 - w.2‖ ≤ ‖w.1‖ + ‖w.2‖ := norm_sub_le _ _
    have hs1 : ‖w.1‖ - ‖w.2‖ ≤ ‖w.1 - w.2‖ := norm_sub_norm_le _ _
    have hs2 : ‖w.2‖ - ‖w.1‖ ≤ ‖w.1 - w.2‖ := by
      have := norm_sub_norm_le w.2 w.1; rwa [norm_sub_rev] at this
    have hs3 : ‖w.1‖ - ‖w.2‖ ≤ ‖w.1 + w.2‖ := by
      have := norm_sub_norm_le w.1 (-w.2); simpa [sub_neg_eq_add] using this
    have hs4 : ‖w.2‖ - ‖w.1‖ ≤ ‖w.1 + w.2‖ := by
      have := norm_sub_norm_le w.2 (-w.1); simpa [sub_neg_eq_add, add_comm] using this
    rcases hw with h | h <;> constructor <;> linarith
  have hB_pos : ∀ {w : ℂ × ℂ}, w ≠ 0 → 0 < ‖w.1 + w.2‖ + ‖w.1 - w.2‖ := by
    intro w hw
    have hp := vecN_pos_of_ne_zero hw
    have h1' : ‖(2 : ℂ) * w.1‖ ≤ ‖w.1 + w.2‖ + ‖w.1 - w.2‖ := by
      calc ‖(2 : ℂ) * w.1‖ = ‖(w.1 + w.2) + (w.1 - w.2)‖ := by congr 1; ring
        _ ≤ ‖w.1 + w.2‖ + ‖w.1 - w.2‖ := norm_add_le _ _
    have h2' : ‖(2 : ℂ) * w.2‖ ≤ ‖w.1 + w.2‖ + ‖w.1 - w.2‖ := by
      calc ‖(2 : ℂ) * w.2‖ = ‖(w.1 + w.2) - (w.1 - w.2)‖ := by congr 1; ring
        _ ≤ ‖w.1 + w.2‖ + ‖w.1 - w.2‖ := norm_sub_le _ _
    rw [norm_mul, Complex.norm_ofNat] at h1' h2'
    dsimp only [vecN] at hp
    have : max ‖w.1‖ ‖w.2‖ ≤ (‖w.1 + w.2‖ + ‖w.1 - w.2‖) / 2 := max_le (by linarith) (by linarith)
    linarith
  have hbp := hB_pos h1.1
  fin_cases r₁ <;> fin_cases r₂
  · exact hne rfl
  · have := (hA_ratio (Or.inl h1.2)).1; have := h2.2; dsimp only [inCone] at this; linarith
  · have a1 := h1.2; have a2 := h2.2; dsimp only [inCone] at a1 a2
    dsimp only [vecN] at hpos
    have : max ‖v.1‖ ‖v.2‖ ≤ 0 := max_le (by linarith) (by linarith)
    linarith
  · have := (hA_ratio (Or.inl h1.2)).2; have := h2.2; dsimp only [inCone] at this; linarith
  · have := (hA_ratio (Or.inl h2.2)).1; have := h1.2; dsimp only [inCone] at this; linarith
  · exact hne rfl
  · have := (hA_ratio (Or.inr h2.2)).1; have := h1.2; dsimp only [inCone] at this; linarith
  · have a1 := h1.2; have a2 := h2.2; dsimp only [inCone] at a1 a2; linarith
  · have a1 := h1.2; have a2 := h2.2; dsimp only [inCone] at a1 a2
    dsimp only [vecN] at hpos
    have : max ‖v.1‖ ‖v.2‖ ≤ 0 := max_le (by linarith) (by linarith)
    linarith
  · have := (hA_ratio (Or.inr h1.2)).1; have := h2.2; dsimp only [inCone] at this; linarith
  · exact hne rfl
  · have := (hA_ratio (Or.inr h1.2)).2; have := h2.2; dsimp only [inCone] at this; linarith
  · have := (hA_ratio (Or.inl h2.2)).2; have := h1.2; dsimp only [inCone] at this; linarith
  · have a1 := h1.2; have a2 := h2.2; dsimp only [inCone] at a1 a2; linarith
  · have := (hA_ratio (Or.inr h2.2)).2; have := h1.2; dsimp only [inCone] at this; linarith
  · exact hne rfl

/-- Coordinate bounds inside `B₊ ∪ B₋`: `9/11 * vecN v ≤ ‖v.1‖` and `9/11 * vecN v ≤ ‖v.2‖`. -/
private lemma coneB_coord_bounds {r : Fin 4} (hr : r = 1 ∨ r = 3) {v : ℂ × ℂ} (hv : inCone r v) :
    (9 : ℝ) / 11 * vecN v ≤ ‖v.1‖ ∧ (9 : ℝ) / 11 * vecN v ≤ ‖v.2‖ := by
  have ha1 : ‖v.1 + v.2‖ ≤ ‖v.1‖ + ‖v.2‖ := norm_add_le _ _
  have ha2 : ‖v.1 - v.2‖ ≤ ‖v.1‖ + ‖v.2‖ := norm_sub_le _ _
  have hs1 : ‖v.1‖ - ‖v.2‖ ≤ ‖v.1 - v.2‖ := norm_sub_norm_le _ _
  have hs2 : ‖v.2‖ - ‖v.1‖ ≤ ‖v.1 - v.2‖ := by
    have := norm_sub_norm_le v.2 v.1; rwa [norm_sub_rev] at this
  have hs3 : ‖v.1‖ - ‖v.2‖ ≤ ‖v.1 + v.2‖ := by
    have := norm_sub_norm_le v.1 (-v.2); simpa [sub_neg_eq_add] using this
  have hs4 : ‖v.2‖ - ‖v.1‖ ≤ ‖v.1 + v.2‖ := by
    have := norm_sub_norm_le v.2 (-v.1); simpa [sub_neg_eq_add, add_comm] using this
  have hratios : 9 * ‖v.2‖ ≤ 11 * ‖v.1‖ ∧ 9 * ‖v.1‖ ≤ 11 * ‖v.2‖ := by
    rcases hr with rfl | rfl
    · have := hv.2; constructor <;> linarith
    · have := hv.2; constructor <;> linarith
  dsimp only [vecN]
  constructor
  · have : max ‖v.1‖ ‖v.2‖ ≤ (11 / 9 : ℝ) * ‖v.1‖ :=
      max_le (by linarith [norm_nonneg v.1]) (by linarith)
    linarith
  · have : max ‖v.1‖ ‖v.2‖ ≤ (11 / 9 : ℝ) * ‖v.2‖ :=
      max_le (by linarith) (by linarith [norm_nonneg v.2])
    linarith

/-- Action of `axisGapGen` on cones `≠ A₋`: maps into `A₊` and expands `vecN` by at least `3/2`. -/
private lemma axisGapGen_maps {r : Fin 4} (hr : r ≠ 2) {v : ℂ × ℂ} (hv : inCone r v) :
    inCone 0 (sl2Act axisGapGen v) ∧ (3 / 2 : ℝ) * vecN v ≤ vecN (sl2Act axisGapGen v) := by
  have hL := exampleLam_norm_bounds.1
  have h1 : 9 * ‖v.2‖ ≤ 11 * ‖v.1‖ := by
    fin_cases r
    · have := hv.2; linarith [norm_nonneg v.1, norm_nonneg v.2]
    · have := (coneB_coord_bounds (Or.inl rfl) hv).1
      dsimp only [vecN] at this
      have := le_max_right ‖v.1‖ ‖v.2‖
      linarith
    · exact (hr rfl).elim
    · have := (coneB_coord_bounds (Or.inr rfl) hv).1
      dsimp only [vecN] at this
      have := le_max_right ‖v.1‖ ‖v.2‖
      linarith
  have hv1_ge : (9 / 11 : ℝ) * vecN v ≤ ‖v.1‖ := by
    dsimp only [vecN]
    have : max ‖v.1‖ ‖v.2‖ ≤ (11 / 9 : ℝ) * ‖v.1‖ :=
      max_le (by linarith [norm_nonneg v.1]) (by linarith)
    linarith
  have hact : sl2Act axisGapGen v = (exampleLam * v.1, exampleLam⁻¹ * v.2) := by
    apply Prod.ext <;> simp [axisGapGen, sl2Act]
  rw [hact]
  have hnorm1 : ‖exampleLam * v.1‖ = ‖exampleLam‖ * ‖v.1‖ := norm_mul _ _
  have hnorm2 : ‖exampleLam⁻¹ * v.2‖ = ‖exampleLam‖⁻¹ * ‖v.2‖ := by rw [norm_mul, norm_inv]
  have hpos : 0 < vecN v := vecN_pos_of_ne_zero hv.1
  have hv1_pos : 0 < ‖v.1‖ := by linarith
  have hne0 : (exampleLam * v.1, exampleLam⁻¹ * v.2) ≠ 0 := by
    intro h0
    have h10 : exampleLam * v.1 = 0 := congrArg Prod.fst h0
    have hn0 : ‖exampleLam * v.1‖ = 0 := by rw [h10, norm_zero]
    rw [hnorm1] at hn0
    nlinarith
  have hL2 : (5 : ℝ) < ‖exampleLam‖ ^ 2 := by nlinarith
  have hcone : 2 * ‖exampleLam⁻¹ * v.2‖ ≤ ‖exampleLam * v.1‖ := by
    rw [hnorm1, hnorm2]
    have hL_pos : 0 < ‖exampleLam‖ := by linarith
    have hdiv := (div_le_iff₀ hL_pos).mpr (show 2 * ‖v.2‖ ≤ ‖exampleLam‖ * ‖v.1‖ * ‖exampleLam‖ by
      nlinarith)
    have : 2 * (‖exampleLam‖⁻¹ * ‖v.2‖) = (2 * ‖v.2‖) / ‖exampleLam‖ := by
      rw [div_eq_mul_inv]; ring
    linarith
  have hexp : (3 / 2 : ℝ) * vecN v ≤ vecN (exampleLam * v.1, exampleLam⁻¹ * v.2) := by
    dsimp only [vecN] at hv1_ge hpos ⊢
    rw [hnorm1]
    have hle := le_max_left (‖exampleLam‖ * ‖v.1‖) ‖exampleLam⁻¹ * v.2‖
    nlinarith
  exact ⟨⟨hne0, hcone⟩, hexp⟩

/-- Action of `axisGapGen⁻¹` on cones `≠ A₊`: maps into `A₋` and expands `vecN` by at least `3/2`.
-/
private lemma axisGapGen_inv_maps {r : Fin 4} (hr : r ≠ 0) {v : ℂ × ℂ} (hv : inCone r v) :
    inCone 2 (sl2Act axisGapGen⁻¹ v) ∧ (3 / 2 : ℝ) * vecN v ≤ vecN (sl2Act axisGapGen⁻¹ v) := by
  have hL := exampleLam_norm_bounds.1
  have h1 : 9 * ‖v.1‖ ≤ 11 * ‖v.2‖ := by
    fin_cases r
    · exact (hr rfl).elim
    · have := (coneB_coord_bounds (Or.inl rfl) hv).2
      dsimp only [vecN] at this
      have := le_max_left ‖v.1‖ ‖v.2‖
      linarith
    · have := hv.2; linarith [norm_nonneg v.1, norm_nonneg v.2]
    · have := (coneB_coord_bounds (Or.inr rfl) hv).2
      dsimp only [vecN] at this
      have := le_max_left ‖v.1‖ ‖v.2‖
      linarith
  have hv2_ge : (9 / 11 : ℝ) * vecN v ≤ ‖v.2‖ := by
    dsimp only [vecN]
    have : max ‖v.1‖ ‖v.2‖ ≤ (11 / 9 : ℝ) * ‖v.2‖ :=
      max_le (by linarith) (by linarith [norm_nonneg v.2])
    linarith
  have hact : sl2Act axisGapGen⁻¹ v = (exampleLam⁻¹ * v.1, exampleLam * v.2) := by
    unfold sl2Act
    rw [sl2_inv_coe]
    simp only [axisGapGen, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    apply Prod.ext <;> ring
  rw [hact]
  have hnorm1 : ‖exampleLam⁻¹ * v.1‖ = ‖exampleLam‖⁻¹ * ‖v.1‖ := by rw [norm_mul, norm_inv]
  have hnorm2 : ‖exampleLam * v.2‖ = ‖exampleLam‖ * ‖v.2‖ := norm_mul _ _
  have hpos : 0 < vecN v := vecN_pos_of_ne_zero hv.1
  have hv2_pos : 0 < ‖v.2‖ := by linarith
  have hne0 : (exampleLam⁻¹ * v.1, exampleLam * v.2) ≠ 0 := by
    intro h0
    have h20 : exampleLam * v.2 = 0 := congrArg Prod.snd h0
    have hn0 : ‖exampleLam * v.2‖ = 0 := by rw [h20, norm_zero]
    rw [hnorm2] at hn0
    nlinarith
  have hL2 : (5 : ℝ) < ‖exampleLam‖ ^ 2 := by nlinarith
  have hcone : 2 * ‖exampleLam⁻¹ * v.1‖ ≤ ‖exampleLam * v.2‖ := by
    rw [hnorm1, hnorm2]
    have hL_pos : 0 < ‖exampleLam‖ := by linarith
    have hdiv := (div_le_iff₀ hL_pos).mpr (show 2 * ‖v.1‖ ≤ ‖exampleLam‖ * ‖v.2‖ * ‖exampleLam‖ by
      nlinarith)
    have : 2 * (‖exampleLam‖⁻¹ * ‖v.1‖) = (2 * ‖v.1‖) / ‖exampleLam‖ := by
      rw [div_eq_mul_inv]; ring
    linarith
  have hexp : (3 / 2 : ℝ) * vecN v ≤ vecN (exampleLam⁻¹ * v.1, exampleLam * v.2) := by
    dsimp only [vecN] at hv2_ge hpos ⊢
    rw [hnorm2]
    have hle := le_max_right ‖exampleLam⁻¹ * v.1‖ (‖exampleLam‖ * ‖v.2‖)
    nlinarith
  exact ⟨⟨hne0, hcone⟩, hexp⟩

/-- Action of `schottkyB` on cones `≠ B₋`: maps into `B₊` and expands `vecN` by at least `5`. -/
private lemma schottkyB_maps {r : Fin 4} (hr : r ≠ 3) {v : ℂ × ℂ} (hv : inCone r v) :
    inCone 1 (sl2Act schottkyB v) ∧ (5 : ℝ) * vecN v ≤ vecN (sl2Act schottkyB v) := by
  have hsum : (sl2Act schottkyB v).1 + (sl2Act schottkyB v).2 = (20 : ℂ) * (v.1 + v.2) := by
    simp only [sl2Act, schottkyB, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hdiff : (sl2Act schottkyB v).1 - (sl2Act schottkyB v).2 = ((1 : ℂ) / 20) * (v.1 - v.2) := by
    simp only [sl2Act, schottkyB, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hratio : ‖v.1 - v.2‖ ≤ 3 * ‖v.1 + v.2‖ ∧ (1 / 2 : ℝ) * vecN v ≤ ‖v.1 + v.2‖ := by
    have ha2 : ‖v.1 - v.2‖ ≤ ‖v.1‖ + ‖v.2‖ := norm_sub_le _ _
    have hs3 : ‖v.1‖ - ‖v.2‖ ≤ ‖v.1 + v.2‖ := by
      have := norm_sub_norm_le v.1 (-v.2); simpa [sub_neg_eq_add] using this
    have hs4 : ‖v.2‖ - ‖v.1‖ ≤ ‖v.1 + v.2‖ := by
      have := norm_sub_norm_le v.2 (-v.1); simpa [sub_neg_eq_add, add_comm] using this
    fin_cases r
    · have h0 := hv.2
      dsimp only [vecN]
      have hmax : max ‖v.1‖ ‖v.2‖ = ‖v.1‖ := max_eq_left (by linarith [norm_nonneg v.2])
      rw [hmax]
      constructor <;> linarith
    · have h1 := hv.2
      have h2v : 2 * vecN v ≤ ‖v.1 + v.2‖ + ‖v.1 - v.2‖ := by
        have e1 : ‖(2 : ℂ) * v.1‖ ≤ ‖v.1 + v.2‖ + ‖v.1 - v.2‖ := by
          calc ‖(2 : ℂ) * v.1‖ = ‖(v.1 + v.2) + (v.1 - v.2)‖ := by congr 1; ring
            _ ≤ _ := norm_add_le _ _
        have e2 : ‖(2 : ℂ) * v.2‖ ≤ ‖v.1 + v.2‖ + ‖v.1 - v.2‖ := by
          calc ‖(2 : ℂ) * v.2‖ = ‖(v.1 + v.2) - (v.1 - v.2)‖ := by congr 1; ring
            _ ≤ _ := norm_sub_le _ _
        rw [norm_mul, Complex.norm_ofNat] at e1 e2
        dsimp only [vecN]
        have : max ‖v.1‖ ‖v.2‖ ≤ (‖v.1 + v.2‖ + ‖v.1 - v.2‖) / 2 :=
          max_le (by linarith) (by linarith)
        linarith
      constructor <;> linarith
    · have h2 := hv.2
      dsimp only [vecN]
      have hmax : max ‖v.1‖ ‖v.2‖ = ‖v.2‖ := max_eq_right (by linarith [norm_nonneg v.1])
      rw [hmax]
      constructor <;> linarith
    · exact (hr rfl).elim
  have hnsum : ‖(sl2Act schottkyB v).1 + (sl2Act schottkyB v).2‖ = 20 * ‖v.1 + v.2‖ := by
    rw [hsum, norm_mul, Complex.norm_ofNat]
  have hndiff : ‖(sl2Act schottkyB v).1 - (sl2Act schottkyB v).2‖ = (1 / 20) * ‖v.1 - v.2‖ := by
    rw [hdiff, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  have hpos : 0 < vecN v := vecN_pos_of_ne_zero hv.1
  have hne0 : sl2Act schottkyB v ≠ 0 := by
    intro h0
    have hs0 : ‖(sl2Act schottkyB v).1 + (sl2Act schottkyB v).2‖ = 0 := by simp [h0]
    rw [hnsum] at hs0
    linarith
  have hcone : 10 * ‖(sl2Act schottkyB v).1 - (sl2Act schottkyB v).2‖ ≤
      ‖(sl2Act schottkyB v).1 + (sl2Act schottkyB v).2‖ := by
    rw [hnsum, hndiff]; linarith
  have hexp : 5 * vecN v ≤ vecN (sl2Act schottkyB v) := by
    have htri : ‖(sl2Act schottkyB v).1 + (sl2Act schottkyB v).2‖ ≤
        2 * vecN (sl2Act schottkyB v) := by
      have := norm_add_le (sl2Act schottkyB v).1 (sl2Act schottkyB v).2
      dsimp only [vecN]
      have := le_max_left ‖(sl2Act schottkyB v).1‖ ‖(sl2Act schottkyB v).2‖
      have := le_max_right ‖(sl2Act schottkyB v).1‖ ‖(sl2Act schottkyB v).2‖
      linarith
    linarith
  exact ⟨⟨hne0, hcone⟩, hexp⟩

/-- Action of `schottkyB⁻¹` on cones `≠ B₊`: maps into `B₋` and expands `vecN` by at least `5`. -/
private lemma schottkyB_inv_maps {r : Fin 4} (hr : r ≠ 1) {v : ℂ × ℂ} (hv : inCone r v) :
    inCone 3 (sl2Act schottkyB⁻¹ v) ∧ (5 : ℝ) * vecN v ≤ vecN (sl2Act schottkyB⁻¹ v) := by
  have hsum : (sl2Act schottkyB⁻¹ v).1 + (sl2Act schottkyB⁻¹ v).2 =
      ((1 : ℂ) / 20) * (v.1 + v.2) := by
    simp only [sl2Act, sl2_inv_coe]
    simp only [schottkyB, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hdiff : (sl2Act schottkyB⁻¹ v).1 - (sl2Act schottkyB⁻¹ v).2 =
      (20 : ℂ) * (v.1 - v.2) := by
    simp only [sl2Act, sl2_inv_coe]
    simp only [schottkyB, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hratio : ‖v.1 + v.2‖ ≤ 3 * ‖v.1 - v.2‖ ∧ (1 / 2 : ℝ) * vecN v ≤ ‖v.1 - v.2‖ := by
    have ha1 : ‖v.1 + v.2‖ ≤ ‖v.1‖ + ‖v.2‖ := norm_add_le _ _
    have hs1 : ‖v.1‖ - ‖v.2‖ ≤ ‖v.1 - v.2‖ := norm_sub_norm_le _ _
    have hs2 : ‖v.2‖ - ‖v.1‖ ≤ ‖v.1 - v.2‖ := by
      have := norm_sub_norm_le v.2 v.1; rwa [norm_sub_rev] at this
    fin_cases r
    · have h0 := hv.2
      dsimp only [vecN]
      have hmax : max ‖v.1‖ ‖v.2‖ = ‖v.1‖ := max_eq_left (by linarith [norm_nonneg v.2])
      rw [hmax]
      constructor <;> linarith
    · exact (hr rfl).elim
    · have h2 := hv.2
      dsimp only [vecN]
      have hmax : max ‖v.1‖ ‖v.2‖ = ‖v.2‖ := max_eq_right (by linarith [norm_nonneg v.1])
      rw [hmax]
      constructor <;> linarith
    · have h3 := hv.2
      have h2v : 2 * vecN v ≤ ‖v.1 + v.2‖ + ‖v.1 - v.2‖ := by
        have e1 : ‖(2 : ℂ) * v.1‖ ≤ ‖v.1 + v.2‖ + ‖v.1 - v.2‖ := by
          calc ‖(2 : ℂ) * v.1‖ = ‖(v.1 + v.2) + (v.1 - v.2)‖ := by congr 1; ring
            _ ≤ _ := norm_add_le _ _
        have e2 : ‖(2 : ℂ) * v.2‖ ≤ ‖v.1 + v.2‖ + ‖v.1 - v.2‖ := by
          calc ‖(2 : ℂ) * v.2‖ = ‖(v.1 + v.2) - (v.1 - v.2)‖ := by congr 1; ring
            _ ≤ _ := norm_sub_le _ _
        rw [norm_mul, Complex.norm_ofNat] at e1 e2
        dsimp only [vecN]
        have : max ‖v.1‖ ‖v.2‖ ≤ (‖v.1 + v.2‖ + ‖v.1 - v.2‖) / 2 :=
          max_le (by linarith) (by linarith)
        linarith
      constructor <;> linarith
  have hnsum : ‖(sl2Act schottkyB⁻¹ v).1 + (sl2Act schottkyB⁻¹ v).2‖ =
      (1 / 20) * ‖v.1 + v.2‖ := by
    rw [hsum, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  have hndiff : ‖(sl2Act schottkyB⁻¹ v).1 - (sl2Act schottkyB⁻¹ v).2‖ = 20 * ‖v.1 - v.2‖ := by
    rw [hdiff, norm_mul, Complex.norm_ofNat]
  have hpos : 0 < vecN v := vecN_pos_of_ne_zero hv.1
  have hne0 : sl2Act schottkyB⁻¹ v ≠ 0 := by
    intro h0
    have hs0 : ‖(sl2Act schottkyB⁻¹ v).1 - (sl2Act schottkyB⁻¹ v).2‖ = 0 := by simp [h0]
    rw [hndiff] at hs0
    linarith
  have hcone : 10 * ‖(sl2Act schottkyB⁻¹ v).1 + (sl2Act schottkyB⁻¹ v).2‖ ≤
      ‖(sl2Act schottkyB⁻¹ v).1 - (sl2Act schottkyB⁻¹ v).2‖ := by
    rw [hnsum, hndiff]; linarith
  have hexp : 5 * vecN v ≤ vecN (sl2Act schottkyB⁻¹ v) := by
    have htri : ‖(sl2Act schottkyB⁻¹ v).1 - (sl2Act schottkyB⁻¹ v).2‖ ≤
        2 * vecN (sl2Act schottkyB⁻¹ v) := by
      have := norm_sub_le (sl2Act schottkyB⁻¹ v).1 (sl2Act schottkyB⁻¹ v).2
      dsimp only [vecN]
      have := le_max_left ‖(sl2Act schottkyB⁻¹ v).1‖ ‖(sl2Act schottkyB⁻¹ v).2‖
      have := le_max_right ‖(sl2Act schottkyB⁻¹ v).1‖ ‖(sl2Act schottkyB⁻¹ v).2‖
      linarith
    linarith
  exact ⟨⟨hne0, hcone⟩, hexp⟩

/-! ### Free-group homomorphism `schottkyHom : FreeGroup (Fin 2) →* SL2C` and ping-pong -/

private def schottkyHom : FreeGroup (Fin 2) →* SL2C :=
  FreeGroup.lift fun i ↦ if i = 0 then axisGapGen else schottkyB

private def coneTarget : Fin 2 × Bool → Fin 4
  | (⟨0, _⟩, true) => 0
  | (⟨0, _⟩, false) => 2
  | (⟨1, _⟩, true) => 1
  | (⟨1, _⟩, false) => 3

private def coneForbid : Fin 2 × Bool → Fin 4
  | (⟨0, _⟩, true) => 2
  | (⟨0, _⟩, false) => 0
  | (⟨1, _⟩, true) => 3
  | (⟨1, _⟩, false) => 1

private lemma coneTarget_ne_forbid {l₁ l₂ : Fin 2 × Bool}
    (h : l₁.1 = l₂.1 → l₁.2 = l₂.2) : coneTarget l₂ ≠ coneForbid l₁ := by
  rcases l₁ with ⟨i₁, b₁⟩
  rcases l₂ with ⟨i₂, b₂⟩
  have h1 : i₁ = 0 ∨ i₁ = 1 := by omega
  have h2 : i₂ = 0 ∨ i₂ = 1 := by omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    cases b₁ <;> cases b₂ <;> simp_all [coneTarget, coneForbid]

/-- Single-letter cone mapping and expansion factor (`5` for `b^{±1}`, `3/2` for `a^{±1}`). -/
private lemma schottkyHom_letter_maps (l : Fin 2 × Bool) {r : Fin 4}
    (hr : r ≠ coneForbid l) {v : ℂ × ℂ} (hv : inCone r v) :
    inCone (coneTarget l) (sl2Act (schottkyHom (FreeGroup.mk [l])) v) ∧
      (if l.1 = 1 then (5 : ℝ) else 3 / 2) * vecN v ≤
        vecN (sl2Act (schottkyHom (FreeGroup.mk [l])) v) := by
  rcases l with ⟨i, b⟩
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> cases b
  · have hm : schottkyHom (FreeGroup.mk [(0, false)]) = axisGapGen⁻¹ := by
      have : FreeGroup.mk [(0, false)] = (FreeGroup.of (0 : Fin 2))⁻¹ := rfl
      rw [this, map_inv, schottkyHom, FreeGroup.lift_apply_of]; simp
    rw [hm]; simpa [coneTarget] using axisGapGen_inv_maps hr hv
  · have hm : schottkyHom (FreeGroup.mk [(0, true)]) = axisGapGen := by
      have : FreeGroup.mk [(0, true)] = FreeGroup.of (0 : Fin 2) := rfl
      rw [this, schottkyHom, FreeGroup.lift_apply_of]; simp
    rw [hm]; simpa [coneTarget] using axisGapGen_maps hr hv
  · have hm : schottkyHom (FreeGroup.mk [(1, false)]) = schottkyB⁻¹ := by
      have : FreeGroup.mk [(1, false)] = (FreeGroup.of (1 : Fin 2))⁻¹ := rfl
      rw [this, map_inv, schottkyHom, FreeGroup.lift_apply_of]; simp
    rw [hm]; simpa [coneTarget] using schottkyB_inv_maps hr hv
  · have hm : schottkyHom (FreeGroup.mk [(1, true)]) = schottkyB := by
      have : FreeGroup.mk [(1, true)] = FreeGroup.of (1 : Fin 2) := rfl
      rw [this, schottkyHom, FreeGroup.lift_apply_of]; simp
    rw [hm]; simpa [coneTarget] using schottkyB_maps hr hv

/-- Word-level ping-pong and norm expansion: every nonempty reduced word expands `vecN` by at
least `3/2`, and by at least `5` if it contains any `b^{±1}` letter. -/
private lemma schottkyHom_word_maps :
    ∀ (L : List (Fin 2 × Bool)), FreeGroup.IsReduced L → ∀ (hne : L ≠ []),
      ∀ {r : Fin 4}, r ≠ coneForbid (L.getLast hne) →
      ∀ {v : ℂ × ℂ}, inCone r v →
      inCone (coneTarget (L.head hne)) (sl2Act (schottkyHom (FreeGroup.mk L)) v) ∧
      (3 / 2 : ℝ) * vecN v ≤ vecN (sl2Act (schottkyHom (FreeGroup.mk L)) v) ∧
      ((∃ l ∈ L, l.1 = 1) → (5 : ℝ) * vecN v ≤ vecN (sl2Act (schottkyHom (FreeGroup.mk L)) v)) := by
  intro L
  induction L with
  | nil => intro _ hne; exact (hne rfl).elim
  | cons l₁ rest ih =>
    intro hred _ r hr v hv
    cases rest with
    | nil =>
      obtain ⟨hc, hexp⟩ := schottkyHom_letter_maps l₁ hr hv
      refine ⟨hc, ?_, ?_⟩
      · by_cases h1 : l₁.1 = 1
        · simp only [h1, ↓reduceIte] at hexp
          linarith [vecN_nonneg v]
        · simp only [h1, ↓reduceIte] at hexp
          exact hexp
      · rintro ⟨l, hl, h1⟩
        have hll : l = l₁ := List.mem_singleton.mp hl
        subst hll
        simpa only [h1, ↓reduceIte] using hexp
    | cons l₂ tail =>
      have hred_cons : (l₁.1 = l₂.1 → l₁.2 = l₂.2) ∧ FreeGroup.IsReduced (l₂ :: tail) := by
        simpa [FreeGroup.IsReduced] using hred
      have hne_tail : l₂ :: tail ≠ [] := List.cons_ne_nil _ _
      have hlast : (l₁ :: l₂ :: tail).getLast (List.cons_ne_nil _ _) =
          (l₂ :: tail).getLast hne_tail := rfl
      rw [hlast] at hr
      obtain ⟨hmid_c, hmid_32, hmid_5⟩ := ih hred_cons.2 hne_tail hr hv
      have hne_f : coneTarget l₂ ≠ coneForbid l₁ := coneTarget_ne_forbid hred_cons.1
      obtain ⟨hfin_c, hfin_e⟩ := schottkyHom_letter_maps l₁ hne_f hmid_c
      have hsplit : FreeGroup.mk (l₁ :: l₂ :: tail) =
          FreeGroup.mk [l₁] * FreeGroup.mk (l₂ :: tail) := rfl
      rw [hsplit, map_mul, sl2Act_mul]
      have hv_nn : 0 ≤ vecN v := vecN_nonneg v
      have hm_nn : 0 ≤ vecN (sl2Act (schottkyHom (FreeGroup.mk (l₂ :: tail))) v) := vecN_nonneg _
      refine ⟨hfin_c, ?_, ?_⟩
      · have hfin_ge1 : (3 / 2 : ℝ) * vecN (sl2Act (schottkyHom (FreeGroup.mk (l₂ :: tail))) v) ≤
            vecN (sl2Act (schottkyHom (FreeGroup.mk [l₁]))
              (sl2Act (schottkyHom (FreeGroup.mk (l₂ :: tail))) v)) := by
          by_cases h1 : l₁.1 = 1
          · simp only [h1, ↓reduceIte] at hfin_e; linarith
          · simp only [h1, ↓reduceIte] at hfin_e; exact hfin_e
        linarith
      · rintro ⟨l, hl, hl1⟩
        rcases List.mem_cons.mp hl with rfl | hltail
        · simp only [hl1, ↓reduceIte] at hfin_e
          linarith
        · have hm5 := hmid_5 ⟨l, hltail, hl1⟩
          have hfin_ge1 : vecN (sl2Act (schottkyHom (FreeGroup.mk (l₂ :: tail))) v) ≤
              vecN (sl2Act (schottkyHom (FreeGroup.mk [l₁]))
                (sl2Act (schottkyHom (FreeGroup.mk (l₂ :: tail))) v)) := by
            by_cases h1 : l₁.1 = 1
            · simp only [h1, ↓reduceIte] at hfin_e; linarith
            · simp only [h1, ↓reduceIte] at hfin_e; linarith
          linarith

/-- `schottkyHom` is injective and surjects onto `schottkyGroup`, giving
`FreeGroup (Fin 2) ≃* schottkyGroup`. -/
private lemma schottkyHom_injective : Function.Injective schottkyHom := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hne
  let L := FreeGroup.toWord w
  have hL_ne : L ≠ [] := fun hemp ↦ hne (FreeGroup.toWord_eq_nil_iff.mp hemp)
  have hex : ∃ r : Fin 4, r ≠ coneForbid (L.getLast hL_ne) ∧ r ≠ coneTarget (L.head hL_ne) := by
    generalize coneForbid (L.getLast hL_ne) = r₁
    generalize coneTarget (L.head hL_ne) = r₂
    fin_cases r₁ <;> fin_cases r₂
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
  obtain ⟨r, hrf, hrt⟩ := hex
  have hmaps := (schottkyHom_word_maps L
    (FreeGroup.IsReduced.of_reduce_eq (FreeGroup.reduce_toWord w))
    hL_ne hrf (coneVec_inCone r)).1
  rw [FreeGroup.mk_toWord, hw, sl2Act_one] at hmaps
  exact inCone_disjoint hrt (coneVec_inCone r) hmaps

private lemma schottkyHom_range : schottkyHom.range = schottkyGroup := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    refine FreeGroup.induction_on w (by simp) (fun i ↦ ?_) (fun i hi ↦ ?_) (fun x y hx hy ↦ ?_)
    · have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · rw [show schottkyHom (FreeGroup.of 0) = axisGapGen by simp [schottkyHom]]
        exact Subgroup.subset_closure (by simp)
      · rw [show schottkyHom (FreeGroup.of 1) = schottkyB by simp [schottkyHom]]
        exact Subgroup.subset_closure (by simp)
    · rw [map_inv]; exact schottkyGroup.inv_mem hi
    · rw [map_mul]; exact schottkyGroup.mul_mem hx hy
  · rw [schottkyGroup, Subgroup.closure_le]
    intro g hg
    rcases hg with rfl | rfl
    · exact ⟨FreeGroup.of 0, by simp [schottkyHom]⟩
    · exact ⟨FreeGroup.of 1, by simp [schottkyHom]⟩

private def schottkyEquiv : FreeGroup (Fin 2) ≃* schottkyGroup := by
  let φ : FreeGroup (Fin 2) →* schottkyGroup :=
    { toFun := fun w ↦ ⟨schottkyHom w, schottkyHom_range ▸ ⟨w, rfl⟩⟩
      map_one' := Subtype.ext (map_one schottkyHom)
      map_mul' := fun x y ↦ Subtype.ext (map_mul schottkyHom x y) }
  have hinj : Function.Injective φ := fun x y h ↦ schottkyHom_injective (congrArg Subtype.val h)
  have hsurj : Function.Surjective φ := by
    rintro ⟨g, hg⟩
    rw [← schottkyHom_range] at hg
    obtain ⟨w, rfl⟩ := hg
    exact ⟨w, rfl⟩
  exact MulEquiv.ofBijective φ ⟨hinj, hsurj⟩

/-! ### Cyclic reduction and trace lower bound `‖tr‖ ≥ 24/5` on words with `b^{±1}` -/

private lemma exists_cyclically_reduced_conj (w : FreeGroup (Fin 2)) :
    ∃ u c : FreeGroup (Fin 2), w = u * c * u⁻¹ ∧
      (c = 1 ∨ ∃ (hne : (FreeGroup.toWord c) ≠ []),
        coneTarget ((FreeGroup.toWord c).head hne) ≠
          coneForbid ((FreeGroup.toWord c).getLast hne)) := by
  induction hn : (FreeGroup.toWord w).length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    let L := FreeGroup.toWord w
    by_cases hL : L = []
    · refine ⟨1, 1, ?_, Or.inl rfl⟩
      have hw1 : w = 1 := FreeGroup.toWord_eq_nil_iff.mp hL
      simp [hw1]
    · by_cases hcyc : coneTarget (L.head hL) ≠ coneForbid (L.getLast hL)
      · exact ⟨1, w, by simp, Or.inr ⟨hL, hcyc⟩⟩
      · push Not at hcyc
        -- Since `target (head L) = forbid (last L)`, `L` has length `≥ 2` and `last = inv head`.
        cases hL_eq : L with
        | nil => exact (hL hL_eq).elim
        | cons l₁ rest =>
          cases rest with
          | nil =>
            -- Single letter: `coneTarget l₁ = coneForbid l₁` is impossible.
            simp only [hL_eq, List.head_cons, List.getLast_singleton] at hcyc
            rcases l₁ with ⟨i, b⟩
            fin_cases i <;> cases b <;> simp [coneTarget, coneForbid] at hcyc
          | cons l₂ tail =>
            let mid := (l₂ :: tail).dropLast
            let l_last := (l₂ :: tail).getLast (List.cons_ne_nil _ _)
            have hcons_last : l₁ :: l₂ :: tail = l₁ :: (mid ++ [l_last]) := by
              congr 1
              exact (List.dropLast_append_getLast (List.cons_ne_nil l₂ tail)).symm
            have hinv_last : FreeGroup.mk [l_last] = (FreeGroup.mk [l₁])⁻¹ := by
              have hl : l_last = (l₁.1, !l₁.2) := by
                simp only [hL_eq, List.head_cons] at hcyc
                have hgl : (l₁ :: l₂ :: tail).getLast (by simp) = l_last := rfl
                rw [hgl] at hcyc
                rcases l₁ with ⟨i₁, b₁⟩
                rcases l_last with ⟨i₂, b₂⟩
                fin_cases i₁ <;> fin_cases i₂ <;> cases b₁ <;> cases b₂ <;>
                  simp_all [coneTarget, coneForbid]
              rw [hl]
              rcases l₁ with ⟨i, b⟩
              cases b <;> rfl
            let w' := FreeGroup.mk mid
            have hw_eq : w = FreeGroup.mk [l₁] * w' * (FreeGroup.mk [l₁])⁻¹ := by
              rw [← FreeGroup.mk_toWord (x := w), show FreeGroup.toWord w = L from rfl, hL_eq,
                hcons_last, ← hinv_last]
              change FreeGroup.mk ([l₁] ++ mid ++ [l_last]) =
                FreeGroup.mk [l₁] * FreeGroup.mk mid * FreeGroup.mk [l_last]
              rfl
            have hred_L : FreeGroup.IsReduced (l₁ :: (mid ++ [l_last])) := by
              rw [← hcons_last, ← hL_eq]
              exact FreeGroup.IsReduced.of_reduce_eq (FreeGroup.reduce_toWord w)
            have hlen_mid : (FreeGroup.toWord w').length < n := by
              have hmid_len : mid.length + 2 = n := by
                rw [← hn, show FreeGroup.toWord w = L from rfl, hL_eq, hcons_last]
                simp [List.length_append]
              have hred_mid : FreeGroup.IsReduced mid :=
                hred_L.infix ⟨[l₁], [l_last], by simp⟩
              have htw : FreeGroup.toWord w' = mid := by
                rw [show w' = FreeGroup.mk mid from rfl, FreeGroup.toWord_mk, hred_mid.reduce_eq]
              rw [htw]; omega
            obtain ⟨u', c, hc_eq, hc_prop⟩ := ih (FreeGroup.toWord w').length hlen_mid w' rfl
            refine ⟨FreeGroup.mk [l₁] * u', c, ?_, hc_prop⟩
            rw [hw_eq, hc_eq]
            group

/-- Any cyclically reduced word containing `b^{±1}` has `‖tr(schottkyHom c)‖ ≥ 24/5 = 4.8`. -/
private lemma trace_ge_of_cyclically_reduced_hasB {c : FreeGroup (Fin 2)}
    (hne : FreeGroup.toWord c ≠ [])
    (hcyc : coneTarget ((FreeGroup.toWord c).head hne) ≠
      coneForbid ((FreeGroup.toWord c).getLast hne))
    (hasB : ∃ l ∈ FreeGroup.toWord c, l.1 = 1) :
    (24 : ℝ) / 5 ≤ ‖Matrix.trace (schottkyHom c).1‖ := by
  let L := FreeGroup.toWord c
  let r₀ := coneTarget (L.head hne)
  let v := coneVec r₀
  let W := schottkyHom c
  have h1 := schottkyHom_word_maps L (FreeGroup.IsReduced.of_reduce_eq (FreeGroup.reduce_toWord c))
    hne hcyc (coneVec_inCone r₀)
  rw [FreeGroup.mk_toWord] at h1
  have hWv_cone : inCone r₀ (sl2Act W v) := h1.1
  have hWv_ge : 5 * vecN v ≤ vecN (sl2Act W v) := h1.2.2 hasB
  have h2 := schottkyHom_word_maps L (FreeGroup.IsReduced.of_reduce_eq (FreeGroup.reduce_toWord c))
    hne hcyc hWv_cone
  rw [FreeGroup.mk_toWord] at h2
  have hWWv_ge : 5 * vecN (sl2Act W v) ≤ vecN (sl2Act W (sl2Act W v)) := h2.2.2 hasB
  have hch := sl2_cayley_hamilton W v
  have hN_eq : vecN ((sl2Act W (sl2Act W v)).1 + v.1, (sl2Act W (sl2Act W v)).2 + v.2) =
      ‖Matrix.trace W.1‖ * vecN (sl2Act W v) := by
    rw [hch, vecN_smul]
  have hsub := vecN_add_ge (sl2Act W (sl2Act W v)) v
  rw [hN_eq] at hsub
  have hv1 : vecN v = 1 := coneVec_vecN r₀
  have hWv_pos : 0 < vecN (sl2Act W v) := by linarith
  nlinarith

/-- Stripping leading and trailing `a^{±1}` powers from a word in `FreeGroup (Fin 2)`. -/
private lemma strip_a_powers (w : FreeGroup (Fin 2)) :
    ∃ (n₁ n₂ : ℤ) (w' : FreeGroup (Fin 2)),
      w = (FreeGroup.of 0) ^ n₁ * w' * (FreeGroup.of 0) ^ n₂ ∧
      (w' = 1 ∨ ∃ (hne : FreeGroup.toWord w' ≠ []),
        ((FreeGroup.toWord w').head hne).1 = 1 ∧
        ((FreeGroup.toWord w').getLast hne).1 = 1) := by
  induction hn : (FreeGroup.toWord w).length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    let L := FreeGroup.toWord w
    by_cases hL : L = []
    · refine ⟨0, 0, 1, ?_, Or.inl rfl⟩
      have hw1 : w = 1 := FreeGroup.toWord_eq_nil_iff.mp hL
      simp [hw1]
    · by_cases hh : (L.head hL).1 = 0
      · cases hL_eq : L with
        | nil => exact (hL hL_eq).elim
        | cons l₁ tail =>
          have hl1 : l₁.1 = 0 := by simpa [hL_eq] using hh
          have hred_tail : FreeGroup.IsReduced tail := by
            have hred : FreeGroup.IsReduced (l₁ :: tail) := by
              rw [← hL_eq]; exact FreeGroup.IsReduced.of_reduce_eq (FreeGroup.reduce_toWord w)
            exact hred.infix ⟨[l₁], [], by simp⟩
          let w₁ := FreeGroup.mk tail
          have htw : FreeGroup.toWord w₁ = tail := by
            rw [show w₁ = FreeGroup.mk tail from rfl, FreeGroup.toWord_mk, hred_tail.reduce_eq]
          have hlen : (FreeGroup.toWord w₁).length < n := by
            rw [htw, ← hn, show FreeGroup.toWord w = L from rfl, hL_eq]; simp
          obtain ⟨n₁, n₂, w', hw', hprop⟩ := ih (FreeGroup.toWord w₁).length hlen w₁ rfl
          have hl_pow : FreeGroup.mk [l₁] = (FreeGroup.of 0) ^ (if l₁.2 then (1 : ℤ) else -1) := by
            rcases l₁ with ⟨i, b⟩
            have hi : i = 0 := hl1
            subst hi
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, zpow_neg_one]; rfl
            · simp only [↓reduceIte, zpow_one]; rfl
          refine ⟨(if l₁.2 then (1 : ℤ) else -1) + n₁, n₂, w', ?_, hprop⟩
          rw [← FreeGroup.mk_toWord (x := w), show FreeGroup.toWord w = L from rfl, hL_eq]
          change FreeGroup.mk [l₁] * w₁ = _
          rw [hl_pow, hw', zpow_add]
          group
      · by_cases hl : (L.getLast hL).1 = 0
        · let pref := L.dropLast
          let l_last := L.getLast hL
          have hL_split : L = pref ++ [l_last] := (List.dropLast_append_getLast hL).symm
          have hred_pref : FreeGroup.IsReduced pref := by
            have hred : FreeGroup.IsReduced (pref ++ [l_last]) := by
              rw [← hL_split]; exact FreeGroup.IsReduced.of_reduce_eq (FreeGroup.reduce_toWord w)
            exact hred.infix ⟨[], [l_last], by simp⟩
          let w₁ := FreeGroup.mk pref
          have htw : FreeGroup.toWord w₁ = pref := by
            rw [show w₁ = FreeGroup.mk pref from rfl, FreeGroup.toWord_mk, hred_pref.reduce_eq]
          have hlen : (FreeGroup.toWord w₁).length < n := by
            rw [htw, ← hn, show FreeGroup.toWord w = L from rfl, hL_split]; simp
          obtain ⟨n₁, n₂, w', hw', hprop⟩ := ih (FreeGroup.toWord w₁).length hlen w₁ rfl
          have hl_pow : FreeGroup.mk [l_last] =
              (FreeGroup.of 0) ^ (if l_last.2 then (1 : ℤ) else -1) := by
            have hll0 : l_last.1 = 0 := hl
            rcases l_last with ⟨i, b⟩
            have hi : i = 0 := hll0
            subst hi
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, zpow_neg_one]; rfl
            · simp only [↓reduceIte, zpow_one]; rfl
          refine ⟨n₁, n₂ + (if l_last.2 then (1 : ℤ) else -1), w', ?_, hprop⟩
          rw [← FreeGroup.mk_toWord (x := w), show FreeGroup.toWord w = L from rfl, hL_split]
          change w₁ * FreeGroup.mk [l_last] = _
          rw [hl_pow, hw', zpow_add]
          group
        · refine ⟨0, 0, w, by simp, Or.inr ⟨hL, ?_, ?_⟩⟩
          · have : (L.head hL).1 = 0 ∨ (L.head hL).1 = 1 := by
              generalize (L.head hL).1 = i; fin_cases i <;> simp
            exact this.resolve_left hh
          · have : (L.getLast hL).1 = 0 ∨ (L.getLast hL).1 = 1 := by
              generalize (L.getLast hL).1 = i; fin_cases i <;> simp
            exact this.resolve_left hl

/-- Every word whose letters all have generator `0` is an integer power of `FreeGroup.of 0`. -/
private lemma eq_zpow_of_all_gen0 (c : FreeGroup (Fin 2))
    (hall : ∀ l ∈ FreeGroup.toWord c, l.1 = 0) :
    ∃ n : ℤ, c = (FreeGroup.of 0) ^ n := by
  have hlist : ∀ L : List (Fin 2 × Bool), (∀ l ∈ L, l.1 = 0) →
      ∃ n : ℤ, FreeGroup.mk L = (FreeGroup.of 0) ^ n := by
    intro L
    induction L with
    | nil => intro _; exact ⟨0, rfl⟩
    | cons l rest ih =>
      intro h
      obtain ⟨n, hn⟩ := ih (fun x hx ↦ h x (List.mem_cons_of_mem l hx))
      have hl : l.1 = 0 := h l List.mem_cons_self
      have hl_pow : FreeGroup.mk [l] = (FreeGroup.of 0) ^ (if l.2 then (1 : ℤ) else -1) := by
        rcases l with ⟨i, b⟩
        have hi : i = 0 := hl; subst hi
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, zpow_neg_one]; rfl
        · simp only [↓reduceIte, zpow_one]; rfl
      refine ⟨(if l.2 then (1 : ℤ) else -1) + n, ?_⟩
      change FreeGroup.mk [l] * FreeGroup.mk rest = _
      rw [hl_pow, hn, zpow_add]
  obtain ⟨n, hn⟩ := hlist (FreeGroup.toWord c) hall
  exact ⟨n, by rwa [FreeGroup.mk_toWord] at hn⟩

/-- Trace of `axisGapGen ^ n` exceeds `4` for `|n| ≥ 2`. -/
private lemma axisGapGen_trace_ge_four {n : ℤ} (hn : 2 ≤ n.natAbs) :
    (4 : ℝ) < ‖Matrix.trace (axisGapGen ^ n).1‖ := by
  have hdiag : ((1 : SL2C) * axisGapGen * (1 : SL2C)⁻¹).1 = !![exampleLam, 0; 0, exampleLam⁻¹] := by
    rw [one_mul, inv_one, mul_one]; rfl
  rw [sl2_trace_zpow_of_diag hdiag n]
  have hnorm_eq : ‖exampleLam ^ n + exampleLam ^ (-n)‖ =
      ‖exampleLam ^ n.natAbs + (exampleLam ^ n.natAbs)⁻¹‖ := by
    cases n with
    | ofNat m => simp [zpow_neg, zpow_natCast]
    | negSucc m =>
      rw [add_comm]
      have h1 : exampleLam ^ (-Int.negSucc m) = exampleLam ^ (m + 1) := by
        rw [Int.neg_negSucc, zpow_natCast]
      have h2 : exampleLam ^ Int.negSucc m = (exampleLam ^ (m + 1))⁻¹ := zpow_negSucc _ _
      rw [h1, h2]; rfl
  rw [hnorm_eq]
  have hL := exampleLam_norm_bounds.1
  have hLk : ((232 : ℝ) / 100) ^ 2 ≤ ‖exampleLam‖ ^ n.natAbs := by
    calc ((232 : ℝ) / 100) ^ 2 ≤ ‖exampleLam‖ ^ 2 := by nlinarith
      _ ≤ ‖exampleLam‖ ^ n.natAbs := pow_le_pow_right₀ (by linarith) hn
  have hinv : (‖exampleLam‖ ^ n.natAbs)⁻¹ ≤ 1 / 5 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  have hsub := norm_sub_norm_le (exampleLam ^ n.natAbs) (-(exampleLam ^ n.natAbs)⁻¹)
  rw [sub_neg_eq_add, norm_neg, norm_inv, norm_pow] at hsub
  nlinarith

/-- Any nontrivial element `g ∈ schottkyGroup` with `‖tr g‖ < 4` is a conjugate of
`axisGapGen` or `axisGapGen⁻¹` inside `schottkyGroup`. -/
private lemma schottky_short_is_conj_a {g : SL2C} (hg : g ∈ schottkyGroup) (hg1 : g ≠ 1)
    (hlt : ‖Matrix.trace g.1‖ < 4) :
    ∃ u ∈ schottkyGroup, g = u * axisGapGen * u⁻¹ ∨ g = u * axisGapGen⁻¹ * u⁻¹ := by
  rw [← schottkyHom_range] at hg
  obtain ⟨w, rfl⟩ := hg
  obtain ⟨u, c, hw, hc⟩ := exists_cyclically_reduced_conj w
  have hc_ne : c ≠ 1 := by
    intro hc1
    apply hg1
    rw [hw, hc1]; simp
  have htr_eq : Matrix.trace (schottkyHom w).1 = Matrix.trace (schottkyHom c).1 := by
    rw [hw, map_mul, map_mul, map_inv]
    exact sl2_trace_conj _ _
  rw [htr_eq] at hlt
  rcases hc with rfl | ⟨hne, hcyc⟩
  · exact (hc_ne rfl).elim
  · have hnoB : ∀ l ∈ FreeGroup.toWord c, l.1 = 0 := by
      intro l hl
      by_contra h0
      have hl1 : l.1 = 1 := by
        generalize l.1 = i at h0 ⊢; fin_cases i <;> simp_all
      have hge := trace_ge_of_cyclically_reduced_hasB hne hcyc ⟨l, hl, hl1⟩
      linarith
    obtain ⟨n, rfl⟩ := eq_zpow_of_all_gen0 c hnoB
    have hcm : schottkyHom ((FreeGroup.of 0) ^ n) = axisGapGen ^ n := by
      rw [map_zpow, schottkyHom, FreeGroup.lift_apply_of]; simp
    rw [hcm] at hlt
    have hn0 : n ≠ 0 := fun h0 ↦ hc_ne (by rw [h0, zpow_zero])
    have hn_lt2 : n.natAbs < 2 := by
      by_contra hge
      push Not at hge
      linarith [axisGapGen_trace_ge_four hge]
    have hcases : n = 1 ∨ n = -1 := by omega
    refine ⟨schottkyHom u, schottkyHom_range ▸ ⟨u, rfl⟩, ?_⟩
    rw [hw, map_mul, map_mul, map_inv, hcm]
    rcases hcases with rfl | rfl
    · left; simp
    · right; simp

/-! ### Conjugation invariance of `axisDisp` and proof of `AxisGap schottkyGroup` -/

private lemma axisDisp_conj (u g h : SL2C) (lam : ℂ) :
    axisDisp (u * g * u⁻¹) lam (u * h * u⁻¹) = axisDisp g lam h := by
  unfold axisDisp
  have h1 : Matrix.trace (u * g * u⁻¹).1 = Matrix.trace g.1 := sl2_trace_conj u g
  have h2 : Matrix.trace (u * h * u⁻¹).1 = Matrix.trace h.1 := sl2_trace_conj u h
  have h3 : Matrix.trace (u * g * u⁻¹ * (u * h * u⁻¹)).1 = Matrix.trace (g * h).1 := by
    have : u * g * u⁻¹ * (u * h * u⁻¹) = u * (g * h) * u⁻¹ := by group
    rw [this]; exact sl2_trace_conj u (g * h)
  have h4 : Matrix.trace (u * g * u⁻¹ * (u * h * u⁻¹) * (u * g * u⁻¹)⁻¹ * (u * h * u⁻¹)⁻¹).1 =
      Matrix.trace (g * h * g⁻¹ * h⁻¹).1 := by
    have : u * g * u⁻¹ * (u * h * u⁻¹) * (u * g * u⁻¹)⁻¹ * (u * h * u⁻¹)⁻¹ =
        u * (g * h * g⁻¹ * h⁻¹) * u⁻¹ := by group
    rw [this]; exact sl2_trace_conj u _
  rw [h1, h2, h3, h4]

/-- Lower bound `axisDisp (axisGapGen ^ ε) exampleLam (W * axisGapGen ^ η * W⁻¹) ≥ 1000` whenever
`W = schottkyHom w'` with `w'` starting and ending in `b^{±1}`. -/
private lemma axisDisp_conjugate_ge {w' : FreeGroup (Fin 2)}
    (hne : FreeGroup.toWord w' ≠ [])
    (hhead : ((FreeGroup.toWord w').head hne).1 = 1)
    (hlast : ((FreeGroup.toWord w').getLast hne).1 = 1)
    (ε η : Bool) :
    let g := if ε then axisGapGen else axisGapGen⁻¹
    let h := schottkyHom w' * (if η then axisGapGen else axisGapGen⁻¹) * (schottkyHom w')⁻¹
    (1000 : ℝ) ≤ axisDisp g exampleLam h := by
  intro g h
  let W := schottkyHom w'
  let J : SL2C := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩
  let P : SL2C := if ε then 1 else J
  have hJinv : J⁻¹.1 = !![0, -1; 1, 0] := by
    rw [sl2_inv_coe]
    ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  have ha_inv : axisGapGen⁻¹.1 = !![exampleLam⁻¹, 0; 0, exampleLam] := by
    rw [sl2_inv_coe]
    ext i j; fin_cases i <;> fin_cases j <;> simp [axisGapGen]
  have hdiag : (P * g * P⁻¹).1 = !![exampleLam, 0; 0, exampleLam⁻¹] := by
    cases ε
    · change J.1 * axisGapGen⁻¹.1 * J⁻¹.1 = !![exampleLam, 0; 0, exampleLam⁻¹]
      rw [ha_inv, hJinv]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [P, g, ↓reduceIte, one_mul, inv_one, mul_one]; rfl
  have hlam_ne : exampleLam ≠ exampleLam⁻¹ := by
    intro heq
    have hnorm := congrArg norm heq
    rw [norm_inv] at hnorm
    have hL := exampleLam_norm_bounds.1
    have hlt : ‖exampleLam‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hdisp := (UPMech.SL2.axisDisp_eq_diag g h P exampleLam exampleLam_ne_zero hlam_ne hdiag).1
  -- Compute off-diagonal entries of `M = (P * h * P⁻¹).1`.
  -- Notice `P * h * P⁻¹` has the same `‖M 0 1 * M 1 0‖` as `h` (since `P` is either `1` or swap).
  have hoff : ‖(P * h * P⁻¹).1 0 1 * (P * h * P⁻¹).1 1 0‖ = ‖h.1 0 1 * h.1 1 0‖ := by
    cases ε
    · have h01 : (P * h * P⁻¹).1 0 1 = -h.1 1 0 := by
        change (J.1 * h.1 * J⁻¹.1) 0 1 = -h.1 1 0
        rw [hJinv]
        simp only [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      have h10 : (P * h * P⁻¹).1 1 0 = -h.1 0 1 := by
        change (J.1 * h.1 * J⁻¹.1) 1 0 = -h.1 0 1
        rw [hJinv]
        simp only [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      rw [h01, h10]; ring_nf
    · simp only [P, ↓reduceIte, one_mul, inv_one, mul_one]
  -- Explicit formula for `h.1 0 1 * h.1 1 0` in terms of `W = !![p, q; r, s]`.
  have h_off_formula : ‖h.1 0 1 * h.1 1 0‖ =
      ‖exampleLam - exampleLam⁻¹‖ ^ 2 * ‖W.1 0 0‖ * ‖W.1 0 1‖ * ‖W.1 1 0‖ * ‖W.1 1 1‖ := by
    set lam' : ℂ := if η then exampleLam else exampleLam⁻¹
    have hDη : (if η then axisGapGen else axisGapGen⁻¹).1 = !![lam', 0; 0, lam'⁻¹] := by
      cases η
      · simp only [lam', Bool.false_eq_true, ↓reduceIte, inv_inv]
        rw [sl2_inv_coe]
        ext i j; fin_cases i <;> fin_cases j <;> simp [axisGapGen]
      · simp only [lam', ↓reduceIte]; rfl
    have h01 : h.1 0 1 = -(W.1 0 0 * W.1 0 1) * (lam' - lam'⁻¹) := by
      change (W.1 * (if η then axisGapGen else axisGapGen⁻¹).1 * W⁻¹.1) 0 1 = _
      rw [hDη, sl2_inv_coe]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have h10 : h.1 1 0 = (W.1 1 0 * W.1 1 1) * (lam' - lam'⁻¹) := by
      change (W.1 * (if η then axisGapGen else axisGapGen⁻¹).1 * W⁻¹.1) 1 0 = _
      rw [hDη, sl2_inv_coe]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hnorm_diff : ‖lam' - lam'⁻¹‖ = ‖exampleLam - exampleLam⁻¹‖ := by
      cases η
      · simp only [lam', Bool.false_eq_true, ↓reduceIte, inv_inv, norm_sub_rev]
      · rfl
    rw [h01, h10]
    calc ‖-(W.1 0 0 * W.1 0 1) * (lam' - lam'⁻¹) * ((W.1 1 0 * W.1 1 1) * (lam' - lam'⁻¹))‖
        = ‖-(lam' - lam'⁻¹) ^ 2 * W.1 0 0 * W.1 0 1 * W.1 1 0 * W.1 1 1‖ := by congr 1; ring
      _ = ‖lam' - lam'⁻¹‖ ^ 2 * ‖W.1 0 0‖ * ‖W.1 0 1‖ * ‖W.1 1 0‖ * ‖W.1 1 1‖ := by
          simp only [norm_mul, norm_neg, norm_pow]
      _ = _ := by rw [hnorm_diff]
  -- Apply ping-pong to `(1, 0) ∈ A₊` and `(0, 1) ∈ A₋`: both land in `B₊ ∪ B₋` with `vecN ≥ 5`.
  have hforbid_B : coneForbid ((FreeGroup.toWord w').getLast hne) = 1 ∨
      coneForbid ((FreeGroup.toWord w').getLast hne) = 3 := by
    generalize (FreeGroup.toWord w').getLast hne = l at hlast
    rcases l with ⟨i, b⟩
    have hi : i = 1 := hlast; subst hi
    cases b <;> simp [coneForbid]
  have htarget_B : coneTarget ((FreeGroup.toWord w').head hne) = 1 ∨
      coneTarget ((FreeGroup.toWord w').head hne) = 3 := by
    generalize (FreeGroup.toWord w').head hne = l at hhead
    rcases l with ⟨i, b⟩
    have hi : i = 1 := hhead; subst hi
    cases b <;> simp [coneTarget]
  have h0_ne : (0 : Fin 4) ≠ coneForbid ((FreeGroup.toWord w').getLast hne) := by
    rcases hforbid_B with h' | h' <;> rw [h'] <;> decide
  have h2_ne : (2 : Fin 4) ≠ coneForbid ((FreeGroup.toWord w').getLast hne) := by
    rcases hforbid_B with h' | h' <;> rw [h'] <;> decide
  have hasB : ∃ l ∈ FreeGroup.toWord w', l.1 = 1 :=
    ⟨(FreeGroup.toWord w').head hne, List.head_mem hne, hhead⟩
  have hcol0 := schottkyHom_word_maps (FreeGroup.toWord w')
    (FreeGroup.IsReduced.of_reduce_eq (FreeGroup.reduce_toWord w')) hne h0_ne (coneVec_inCone 0)
  rw [FreeGroup.mk_toWord] at hcol0
  have hcol1 := schottkyHom_word_maps (FreeGroup.toWord w')
    (FreeGroup.IsReduced.of_reduce_eq (FreeGroup.reduce_toWord w')) hne h2_ne (coneVec_inCone 2)
  rw [FreeGroup.mk_toWord] at hcol1
  have hW10 : sl2Act W (coneVec 0) = (W.1 0 0, W.1 1 0) := by
    apply Prod.ext <;> simp [sl2Act, coneVec]
  have hW01 : sl2Act W (coneVec 2) = (W.1 0 1, W.1 1 1) := by
    apply Prod.ext <;> simp [sl2Act, coneVec]
  have hc0_b := coneB_coord_bounds htarget_B hcol0.1
  have hc1_b := coneB_coord_bounds htarget_B hcol1.1
  have hc0_N : 5 ≤ vecN (sl2Act W (coneVec 0)) := by
    have := hcol0.2.2 hasB; rwa [coneVec_vecN, mul_one] at this
  have hc1_N : 5 ≤ vecN (sl2Act W (coneVec 2)) := by
    have := hcol1.2.2 hasB; rwa [coneVec_vecN, mul_one] at this
  rw [hW10] at hc0_b hc0_N
  rw [hW01] at hc1_b hc1_N
  have hp : (4 : ℝ) ≤ ‖W.1 0 0‖ := by linarith [hc0_b.1]
  have hr : (4 : ℝ) ≤ ‖W.1 1 0‖ := by linarith [hc0_b.2]
  have hq : (4 : ℝ) ≤ ‖W.1 0 1‖ := by linarith [hc1_b.1]
  have hs : (4 : ℝ) ≤ ‖W.1 1 1‖ := by linarith [hc1_b.2]
  have hΔ_ge : (2 : ℝ) ≤ ‖exampleLam - exampleLam⁻¹‖ := by
    rw [exampleLam_sub_inv_norm]
    have := exampleLam_norm_bounds.1
    have : 0 ≤ ‖exampleLam‖⁻¹ := by positivity
    linarith
  have hΔ2 : (4 : ℝ) ≤ ‖exampleLam - exampleLam⁻¹‖ ^ 2 := by nlinarith
  have hprod_ge : (256 : ℝ) ≤ ‖W.1 0 0‖ * ‖W.1 0 1‖ * ‖W.1 1 0‖ * ‖W.1 1 1‖ := by
    have h1 : (16 : ℝ) ≤ ‖W.1 0 0‖ * ‖W.1 0 1‖ := by nlinarith
    have h2 : (16 : ℝ) ≤ ‖W.1 1 0‖ * ‖W.1 1 1‖ := by nlinarith
    nlinarith
  have hoff_ge : (1024 : ℝ) ≤ ‖h.1 0 1 * h.1 1 0‖ := by
    rw [h_off_formula]
    have : ‖exampleLam - exampleLam⁻¹‖ ^ 2 * ‖W.1 0 0‖ * ‖W.1 0 1‖ * ‖W.1 1 0‖ * ‖W.1 1 1‖ =
        ‖exampleLam - exampleLam⁻¹‖ ^ 2 * (‖W.1 0 0‖ * ‖W.1 0 1‖ * ‖W.1 1 0‖ * ‖W.1 1 1‖) := by
      ring
    rw [this]
    nlinarith
  rw [hdisp, hoff]
  have h00 : 0 ≤ ‖(P * h * P⁻¹).1 0 0‖ ^ 2 := sq_nonneg _
  have h11 : 0 ≤ ‖(P * h * P⁻¹).1 1 1‖ ^ 2 := sq_nonneg _
  linarith

/-! ### Theorem 12: Main theorem -/

/-- **Theorem 12 (Non-elementary discrete depth-1 counterexample)**: the explicit 2-generator
Schottky subgroup `schottkyGroup ≤ SL(2, ℂ)` is torsion-free (`≅ F₂`), discrete, non-abelian,
contains a nontrivial element with `‖tr g‖ < 2`, satisfies `AxisGap`, and has exact
`sl2Pairing`-depth `1`. -/
theorem schottkyGroup_nonElementary_depthOne :
    Nonempty (FreeGroup (Fin 2) ≃* schottkyGroup) ∧
    IsMulTorsionFree schottkyGroup ∧
    IsDiscreteSL2 schottkyGroup ∧
    (∃ x ∈ schottkyGroup, ∃ y ∈ schottkyGroup, x * y ≠ y * x) ∧
    (∃ g ∈ schottkyGroup, g ≠ 1 ∧ ‖Matrix.trace g.1‖ < 2) ∧
    AxisGap schottkyGroup ∧
    IsDepthPeakFree (sl2Pairing schottkyGroup) 1 ∧
    ¬ IsDepthPeakFree (sl2Pairing schottkyGroup) 0 ∧
    sl2PairingDepth schottkyGroup = 1 := by
  have he := schottkyEquiv
  have hloF2 : Collision.IsLeftOrderable (FreeGroup (Fin 2)) :=
    (DepthInv.Counterexamples.sl2Depth_trivially_top_on_diffuse.1).of_injective
      (MonoidHom.inl (FreeGroup (Fin 2)) (Multiplicative ℤ))
      (fun _ _ h ↦ congrArg Prod.fst h)
  have hdiff : Collision.Diffuse schottkyGroup :=
    (hloF2.of_injective he.symm.toMonoidHom he.symm.injective).diffuse
  have _ : Collision.Diffuse schottkyGroup := hdiff
  have htf : IsMulTorsionFree schottkyGroup := Collision.Diffuse.toIsMulTorsionFree
  have hno2 : NoOrderTwo schottkyGroup := noOrderTwo_of_isMulTorsionFree
  -- Discreteness: `c = 1/8` via `vecN ((g - 1) v_r) ≥ 1/2`.
  have hdisc : IsDiscreteSL2 schottkyGroup := by
    refine ⟨1 / 8, by norm_num, fun g hg hne ↦ ?_⟩
    rw [← schottkyHom_range] at hg
    obtain ⟨w, rfl⟩ := hg
    let L := FreeGroup.toWord w
    have hL_ne : L ≠ [] := fun hemp ↦ hne (by rw [FreeGroup.toWord_eq_nil_iff.mp hemp, map_one])
    have hex : ∃ r : Fin 4, r ≠ coneForbid (L.getLast hL_ne) := by
      generalize coneForbid (L.getLast hL_ne) = r₁
      fin_cases r₁
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    obtain ⟨r, hrf⟩ := hex
    have hexp := (schottkyHom_word_maps L
      (FreeGroup.IsReduced.of_reduce_eq (FreeGroup.reduce_toWord w))
      hL_ne hrf (coneVec_inCone r)).2.1
    rw [FreeGroup.mk_toWord, coneVec_vecN, mul_one] at hexp
    let v := coneVec r
    let M : Matrix (Fin 2) (Fin 2) ℂ := (schottkyHom w).1 - 1
    have hsub : vecN (sl2Act (schottkyHom w) v) - vecN v ≤
        vecN ((sl2Act (schottkyHom w) v).1 - v.1, (sl2Act (schottkyHom w) v).2 - v.2) := by
      have h := vecN_add_ge (sl2Act (schottkyHom w) v) (-v.1, -v.2)
      have hv_neg : vecN (-v.1, -v.2) = vecN v := by simp [vecN]
      simpa [hv_neg, sub_eq_add_neg] using h
    have hdiff_ge : (1 / 2 : ℝ) ≤
        vecN ((sl2Act (schottkyHom w) v).1 - v.1, (sl2Act (schottkyHom w) v).2 - v.2) := by
      rw [coneVec_vecN] at hsub
      linarith
    have hv1 : ‖v.1‖ ≤ 1 := (le_max_left ‖v.1‖ ‖v.2‖).trans (coneVec_vecN r).le
    have hv2 : ‖v.2‖ ≤ 1 := (le_max_right ‖v.1‖ ‖v.2‖).trans (coneVec_vecN r).le
    have hrow1 : ‖(sl2Act (schottkyHom w) v).1 - v.1‖ ^ 2 ≤ 2 * (‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2) := by
      have heq : (sl2Act (schottkyHom w) v).1 - v.1 = M 0 0 * v.1 + M 0 1 * v.2 := by
        simp [M, sl2Act]; ring
      rw [heq]
      have htri : ‖M 0 0 * v.1 + M 0 1 * v.2‖ ≤ ‖M 0 0‖ + ‖M 0 1‖ := by
        calc ‖M 0 0 * v.1 + M 0 1 * v.2‖
            ≤ ‖M 0 0 * v.1‖ + ‖M 0 1 * v.2‖ := norm_add_le _ _
          _ = ‖M 0 0‖ * ‖v.1‖ + ‖M 0 1‖ * ‖v.2‖ := by rw [norm_mul, norm_mul]
          _ ≤ ‖M 0 0‖ * 1 + ‖M 0 1‖ * 1 := by gcongr
          _ = ‖M 0 0‖ + ‖M 0 1‖ := by ring
      nlinarith [norm_nonneg (M 0 0 * v.1 + M 0 1 * v.2), sq_nonneg (‖M 0 0‖ - ‖M 0 1‖)]
    have hrow2 : ‖(sl2Act (schottkyHom w) v).2 - v.2‖ ^ 2 ≤ 2 * (‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2) := by
      have heq : (sl2Act (schottkyHom w) v).2 - v.2 = M 1 0 * v.1 + M 1 1 * v.2 := by
        simp [M, sl2Act]; ring
      rw [heq]
      have htri : ‖M 1 0 * v.1 + M 1 1 * v.2‖ ≤ ‖M 1 0‖ + ‖M 1 1‖ := by
        calc ‖M 1 0 * v.1 + M 1 1 * v.2‖
            ≤ ‖M 1 0 * v.1‖ + ‖M 1 1 * v.2‖ := norm_add_le _ _
          _ = ‖M 1 0‖ * ‖v.1‖ + ‖M 1 1‖ * ‖v.2‖ := by rw [norm_mul, norm_mul]
          _ ≤ ‖M 1 0‖ * 1 + ‖M 1 1‖ * 1 := by gcongr
          _ = ‖M 1 0‖ + ‖M 1 1‖ := by ring
      nlinarith [norm_nonneg (M 1 0 * v.1 + M 1 1 * v.2), sq_nonneg (‖M 1 0‖ - ‖M 1 1‖)]
    have hmax_sq :
        vecN ((sl2Act (schottkyHom w) v).1 - v.1, (sl2Act (schottkyHom w) v).2 - v.2) ^ 2 ≤
        2 * sl2FrobSq M := by
      unfold sl2FrobSq vecN
      rcases le_total ‖(sl2Act (schottkyHom w) v).1 - v.1‖
          ‖(sl2Act (schottkyHom w) v).2 - v.2‖ with h | h
      · rw [max_eq_right h]; nlinarith [sq_nonneg ‖M 0 0‖, sq_nonneg ‖M 0 1‖]
      · rw [max_eq_left h]; nlinarith [sq_nonneg ‖M 1 0‖, sq_nonneg ‖M 1 1‖]
    nlinarith
  -- Non-abelian: `axisGapGen` and `schottkyB` do not commute (from `FreeGroup (Fin 2) ≃*`).
  have hnonab : ∃ x ∈ schottkyGroup, ∃ y ∈ schottkyGroup, x * y ≠ y * x := by
    refine ⟨axisGapGen, Subgroup.subset_closure (by simp),
      schottkyB, Subgroup.subset_closure (by simp), ?_⟩
    intro hcomm
    have h0 : schottkyHom (FreeGroup.of 0 * FreeGroup.of 1) =
        schottkyHom (FreeGroup.of 1 * FreeGroup.of 0) := by
      simpa [schottkyHom] using hcomm
    have heq := schottkyHom_injective h0
    have h1 : FreeGroup.toWord (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1) =
        [(0, true), (1, true)] := by
      change FreeGroup.toWord (FreeGroup.mk [(0, true), (1, true)]) = _
      rw [FreeGroup.toWord_mk]; rfl
    have h2 : FreeGroup.toWord (FreeGroup.of (1 : Fin 2) * FreeGroup.of 0) =
        [(1, true), (0, true)] := by
      change FreeGroup.toWord (FreeGroup.mk [(1, true), (0, true)]) = _
      rw [FreeGroup.toWord_mk]; rfl
    have hcontra : ([(0, true), (1, true)] : List (Fin 2 × Bool)) = [(1, true), (0, true)] := by
      rw [← h1, ← h2, heq]
    exact absurd hcontra (by decide)
  -- Short element: `axisGapGen` has `‖tr‖ = 1.9 < 2`.
  have ha_ne1 : axisGapGen ≠ 1 := by
    intro h1
    have h00 := congrArg (fun M : SL2C ↦ M.1 0 0) h1
    simp only [axisGapGen, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq] at h00
    have := congrArg norm h00
    rw [norm_one] at this
    linarith [exampleLam_norm_bounds.1]
  have hshort : ∃ g ∈ schottkyGroup, g ≠ 1 ∧ ‖Matrix.trace g.1‖ < 2 :=
    ⟨axisGapGen, Subgroup.subset_closure (by simp), ha_ne1, by
      rw [exampleLam_trace_norm]; norm_num⟩
  -- `AxisGap schottkyGroup`.
  have hgap : AxisGap schottkyGroup := by
    intro g hg hne hlt
    obtain ⟨u, hu, hconj_g⟩ := schottky_short_is_conj_a hg hne (by linarith)
    have htr_g : Matrix.trace g.1 = ⟨0, 19 / 10⟩ := by
      rcases hconj_g with rfl | rfl
      · rw [sl2_trace_conj]; exact exampleLam_trace_eq
      · rw [sl2_trace_conj, sl2_trace_inv]; exact exampleLam_trace_eq
    have htr_g_norm : ‖Matrix.trace g.1‖ = 19 / 10 := by
      rw [htr_g, ← exampleLam_trace_eq]; exact exampleLam_trace_norm
    refine ⟨exampleLam, by linarith [exampleLam_norm_bounds.1], ?_, ?_⟩
    · rw [htr_g, ← exampleLam_add_inv_eq]
      linear_combination -mul_inv_cancel₀ exampleLam_ne_zero
    · intro h hh hhne hprod hmarg
      have hmarg_holds :
          2 + ‖Matrix.trace g.1‖ * Real.sqrt (4 - ‖Matrix.trace g.1‖ ^ 2) <
            ‖Matrix.trace g.1 ^ 2 - 2‖ := by
        rw [htr_g_norm, htr_g]
        have hsq_eq : (⟨0, 19 / 10⟩ : ℂ) ^ 2 - 2 = ⟨-(561 / 100), 0⟩ := by
          apply Complex.ext
          · simp [pow_two]; norm_num
          · simp [pow_two]
        have hnorm_sq : ‖(⟨0, 19 / 10⟩ : ℂ) ^ 2 - 2‖ = 561 / 100 := by
          rw [hsq_eq]
          have h2 : ‖(⟨-(561 / 100), 0⟩ : ℂ)‖ ^ 2 = (561 / 100 : ℝ) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
          nlinarith [norm_nonneg (⟨-(561 / 100), 0⟩ : ℂ)]
        have hrt : Real.sqrt (4 - (19 / 10 : ℝ) ^ 2) < 1 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        rw [hnorm_sq]; linarith
      obtain ⟨hneq_g, hneq_gi⟩ := hmarg hmarg_holds
      have htr_h_lt : ‖Matrix.trace h.1‖ < 4 := by
        rw [htr_g_norm] at hprod; linarith
      obtain ⟨v, hv, hconj_h⟩ := schottky_short_is_conj_a hh hhne htr_h_lt
      -- Conjugate both `g` and `h` by `u⁻¹`, so `g` becomes `axisGapGen ^ ε` and `h` becomes
      -- `w * axisGapGen ^ η * w⁻¹` for `w = u⁻¹ * v ∈ schottkyGroup`.
      have hwu : u⁻¹ * v ∈ schottkyGroup := schottkyGroup.mul_mem (schottkyGroup.inv_mem hu) hv
      rw [← schottkyHom_range] at hwu
      obtain ⟨w_fg, hw_fg⟩ := hwu
      obtain ⟨n₁, n₂, w', hw'_eq, hw'_prop⟩ := strip_a_powers w_fg
      -- Express `g` as `u * g₀ * u⁻¹` and `h` as `u * (w * h₀ * w⁻¹) * u⁻¹`.
      obtain ⟨ε, hg_eq⟩ : ∃ ε : Bool, g = u * (if ε then axisGapGen else axisGapGen⁻¹) * u⁻¹ :=
        hconj_g.elim (fun h1 ↦ ⟨true, h1⟩) (fun h1 ↦ ⟨false, h1⟩)
      obtain ⟨η, hv_eq⟩ : ∃ η : Bool, h = v * (if η then axisGapGen else axisGapGen⁻¹) * v⁻¹ :=
        hconj_h.elim (fun h1 ↦ ⟨true, h1⟩) (fun h1 ↦ ⟨false, h1⟩)
      have hh_eq : h = u * (schottkyHom w_fg * (if η then axisGapGen else axisGapGen⁻¹) *
          (schottkyHom w_fg)⁻¹) * u⁻¹ := by
        rw [hv_eq, hw_fg]; group
      have hpow_comm : ∀ (n : ℤ) (b : Bool),
          axisGapGen ^ n * (if b then axisGapGen else axisGapGen⁻¹) * (axisGapGen ^ n)⁻¹ =
            if b then axisGapGen else axisGapGen⁻¹ := by
        intro n b
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← zpow_neg_one, ← zpow_add, ← zpow_neg, ← zpow_add]
          have : n + -1 + -n = -1 := by omega
          rw [this, zpow_neg_one]
        · simp only [↓reduceIte]
          nth_rw 2 [← zpow_one axisGapGen]
          rw [← zpow_add, ← zpow_neg, ← zpow_add]
          have : n + 1 + -n = 1 := by omega
          rw [this, zpow_one]
      have hw'_ne1 : w' ≠ 1 := by
        intro hw'1
        have hw_pow : schottkyHom w_fg = axisGapGen ^ (n₁ + n₂) := by
          rw [hw'_eq, hw'1, mul_one, ← zpow_add, map_zpow, schottkyHom, FreeGroup.lift_apply_of]
          simp
        rw [hw_pow, hpow_comm] at hh_eq
        cases ε <;> cases η
        · simp only [Bool.false_eq_true, ↓reduceIte] at hg_eq hh_eq
          exact hneq_g (hh_eq.trans hg_eq.symm)
        · simp only [Bool.false_eq_true, ↓reduceIte] at hg_eq hh_eq
          apply hneq_gi
          rw [hh_eq, hg_eq]; group
        · simp only [Bool.false_eq_true, ↓reduceIte] at hg_eq hh_eq
          apply hneq_gi
          rw [hh_eq, hg_eq]; group
        · simp only [↓reduceIte] at hg_eq hh_eq
          exact hneq_g (hh_eq.trans hg_eq.symm)
      rcases hw'_prop with rfl | ⟨hne', hhead', hlast'⟩
      · exact (hw'_ne1 rfl).elim
      · have hw_eval : schottkyHom w_fg = axisGapGen ^ n₁ * schottkyHom w' * axisGapGen ^ n₂ := by
          rw [hw'_eq, map_mul, map_mul, map_zpow, map_zpow, schottkyHom, FreeGroup.lift_apply_of]
          simp
        have hdisp_eq : axisDisp g exampleLam h =
            axisDisp (if ε then axisGapGen else axisGapGen⁻¹) exampleLam
              (schottkyHom w' * (if η then axisGapGen else axisGapGen⁻¹) * (schottkyHom w')⁻¹) := by
          rw [hg_eq, hh_eq, axisDisp_conj, hw_eval]
          have h1 : axisGapGen ^ n₁ * schottkyHom w' * axisGapGen ^ n₂ *
              (if η then axisGapGen else axisGapGen⁻¹) *
              (axisGapGen ^ n₁ * schottkyHom w' * axisGapGen ^ n₂)⁻¹ =
              axisGapGen ^ n₁ * (schottkyHom w' * (if η then axisGapGen else axisGapGen⁻¹) *
                (schottkyHom w')⁻¹) * (axisGapGen ^ n₁)⁻¹ := by
            have hc := hpow_comm n₂ η
            calc _ = axisGapGen ^ n₁ * schottkyHom w' *
                  (axisGapGen ^ n₂ * (if η then axisGapGen else axisGapGen⁻¹) *
                    (axisGapGen ^ n₂)⁻¹) *
                  (schottkyHom w')⁻¹ * (axisGapGen ^ n₁)⁻¹ := by group
              _ = _ := by rw [hc]; group
          rw [h1]
          have h2 : (if ε then axisGapGen else axisGapGen⁻¹) =
              axisGapGen ^ n₁ * (if ε then axisGapGen else axisGapGen⁻¹) * (axisGapGen ^ n₁)⁻¹ :=
            (hpow_comm n₁ ε).symm
          conv_lhs => rw [h2]
          exact axisDisp_conj _ _ _ _
        have hdisp_ge := axisDisp_conjugate_ge hne' hhead' hlast' ε η
        rw [hdisp_eq, htr_g_norm]
        have hceil := axisCeilingNum_exampleLam_lt
        nlinarith
  -- Deduce depth-1 peak-freeness, failure of depth 0, and exact `sl2PairingDepth = 1`.
  have hdpf1 : IsDepthPeakFree (sl2Pairing schottkyGroup) 1 :=
    (UPMech.AxisGap.sl2C_depthOne_of_axisGap schottkyGroup hno2 hgap).1
  have hnot0 : ¬ IsDepthPeakFree (sl2Pairing schottkyGroup) 0 := by
    rw [UPMech.SL2.sl2C_depthZero_iff_trace_ge_two schottkyGroup hno2]
    push Not
    exact hshort
  have hdepth1 : sl2PairingDepth schottkyGroup = 1 := by
    apply le_antisymm
    · exact (sl2PairingDepth_le_coe_iff schottkyGroup 1).mpr ⟨hno2, hdpf1⟩
    · have hgt : (0 : ℕ∞) < sl2PairingDepth schottkyGroup := by
        rw [lt_iff_not_ge, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, sl2PairingDepth_le_coe_iff]
        exact fun ⟨_, h⟩ ↦ hnot0 h
      exact Order.add_one_le_of_lt hgt
  exact ⟨⟨he⟩, htf, hdisc, hnonab, hshort, hgap, hdpf1, hnot0, hdepth1⟩

end DepthInv.Schottky
end
