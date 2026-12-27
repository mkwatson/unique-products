/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.PeakFree.SL2
public import Order.Hyperbolic3.M036.Estimates

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Second-step trace-and-axis-gap criterion in `SL(2, ℂ)`

This file proves Theorems 8, 9, and 10 of `UPMech`:

* `UPMech.AxisGap.sl2C_second_step_obstruction` (Theorem 8): any subgroup `Γ ≤ SL(2, ℂ)` with no
  element of order `2` failing `UniqueProds` contains nontrivial `g, h` inside the trace and
  closed-form axis-displacement ceilings.
* `UPMech.AxisGap.sl2C_depthOne_of_axisGap` (Theorem 9): `AxisGap Γ` implies depth-1
  peak-freeness and hence `UniqueProds Γ`, with zero box covering.
* `UPMech.AxisGap.axisGapExample_strictly_below_two` (Theorem 10): the explicit cyclic loxodromic
  subgroup `axisGapExample` (`‖tr‖ = 1.9 < 2`) satisfies `AxisGap` and `IsDepthPeakFree · 1` while
  failing `IsDepthPeakFree · 0`.
-/

@[expose] public section

noncomputable section

namespace UPMech.AxisGap

open Complex Matrix Finset UPMech UPMech.Game UPMech.Hierarchy UPMech.SL2

/-! ### Bridge to `Boundary.Estimates` -/

/-- View a `2 × 2` complex matrix as a `Boundary.Mat` to reuse `Boundary.cap` and
`Boundary.ceiling`. -/
def matOfSL2 (M : Matrix (Fin 2) (Fin 2) ℂ) : Boundary.Mat :=
  ⟨M 0 0, M 0 1, M 1 0, M 1 1⟩

lemma boundary_F_eq_sl2FrobSq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Boundary.F (matOfSL2 M) = sl2FrobSq M := by
  simp only [Boundary.F, Boundary.sq, matOfSL2, sl2FrobSq, ← Complex.sq_norm]
  ring

lemma boundary_act_eq_sl2Act (g : SL2C) (v : ℂ × ℂ) :
    Boundary.act (matOfSL2 g.1) v = sl2Act g v := rfl

lemma boundary_wedge_eq_sl2Wedge (u v : ℂ × ℂ) :
    Boundary.wedge u v = sl2Wedge u v := rfl

/-! ### Strict cross-cell lower bound and trace-margin exclusion of `g^{±1}` -/

/-- Strict lower bound on the larger cross-cell: if `a₁ + a₂ = t` and `a₁ ≠ a₂`, then
`‖t‖ < 2 * max ‖a₁‖ ‖a₂‖`. -/
lemma norm_trace_lt_two_mul_max {a₁ a₂ t : ℂ} (hsum : a₁ + a₂ = t) (hne : a₁ ≠ a₂) :
    ‖t‖ < 2 * max ‖a₁‖ ‖a₂‖ := by
  have hpara : ‖a₁ + a₂‖ ^ 2 + ‖a₁ - a₂‖ ^ 2 = 2 * ‖a₁‖ ^ 2 + 2 * ‖a₂‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
    ring
  have hpos : 0 < ‖a₁ - a₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hm1 : ‖a₁‖ ^ 2 ≤ (max ‖a₁‖ ‖a₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
  have hm2 : ‖a₂‖ ^ 2 ≤ (max ‖a₁‖ ‖a₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
  have hsq : ‖t‖ ^ 2 < (2 * max ‖a₁‖ ‖a₂‖) ^ 2 := by
    rw [← hsum]; nlinarith
  have hm_nn : 0 ≤ 2 * max ‖a₁‖ ‖a₂‖ := by
    have : 0 ≤ max ‖a₁‖ ‖a₂‖ := le_trans (norm_nonneg a₁) (le_max_left _ _)
    linarith
  nlinarith [norm_nonneg t]

/-- Cayley–Hamilton identity for `SL(2, ℂ)`: `g² = tr(g) · g - I` acting on `ℂ²`. -/
lemma sl2Act_sq (g : SL2C) (v : ℂ × ℂ) :
    sl2Act (g * g) v =
      (Matrix.trace g.1 * (sl2Act g v).1 - v.1, Matrix.trace g.1 * (sl2Act g v).2 - v.2) := by
  have hdet := sl2_det g
  rw [sl2_trace, sl2Act_mul]
  apply Prod.ext <;> dsimp only [sl2Act]
  · linear_combination -v.1 * hdet
  · linear_combination -v.2 * hdet

/-- Cayley–Hamilton for `ω(g² p, q) = tr(g) ω(g p, q) - ω(p, q)`. -/
lemma sl2Wedge_sq_left (g : SL2C) (p q : ℂ × ℂ) :
    sl2Wedge (sl2Act (g * g) p) q =
      Matrix.trace g.1 * sl2Wedge (sl2Act g p) q - sl2Wedge p q := by
  rw [sl2Act_sq]
  simp only [sl2Wedge]
  ring

/-- Trace margin bound: if `a₁ + a₂ = t`, `‖a₁‖ ≤ 1`, `‖a₂‖ ≤ 1`, and `‖t * a₁ - 1‖ ≤ 1`, then
`‖t ^ 2 - 2‖ ≤ 2 + ‖t‖ * √(4 - ‖t‖ ^ 2)`. -/
lemma trace_sq_sub_two_le_of_mul_sub_one_le {a₁ a₂ t : ℂ}
    (hsum : a₁ + a₂ = t) (ha₁ : ‖a₁‖ ≤ 1) (ha₂ : ‖a₂‖ ≤ 1) (hsq : ‖t * a₁ - 1‖ ≤ 1) :
    ‖t ^ 2 - 2‖ ≤ 2 + ‖t‖ * Real.sqrt (4 - ‖t‖ ^ 2) := by
  let δ : ℂ := a₁ - t / 2
  have ha1_eq : a₁ = t / 2 + δ := by dsimp only [δ]; ring
  have ha2_eq : a₂ = t / 2 - δ := by dsimp only [δ]; linear_combination hsum
  have hpara : ‖t / 2 + δ‖ ^ 2 + ‖t / 2 - δ‖ ^ 2 = 2 * ‖t / 2‖ ^ 2 + 2 * ‖δ‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
    ring
  have h1 : ‖t / 2 + δ‖ ^ 2 ≤ 1 := by
    rw [← ha1_eq]; nlinarith [norm_nonneg a₁]
  have h2 : ‖t / 2 - δ‖ ^ 2 ≤ 1 := by
    rw [← ha2_eq]; nlinarith [norm_nonneg a₂]
  have htn : ‖t / 2‖ = ‖t‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
  have hδ2 : ‖δ‖ ^ 2 ≤ (4 - ‖t‖ ^ 2) / 4 := by
    rw [htn] at hpara; nlinarith
  have h4nn : 0 ≤ 4 - ‖t‖ ^ 2 := by nlinarith [sq_nonneg ‖δ‖]
  have hδle : ‖δ‖ ≤ Real.sqrt (4 - ‖t‖ ^ 2) / 2 := by
    have hsq' : ‖δ‖ ^ 2 ≤ (Real.sqrt (4 - ‖t‖ ^ 2) / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt h4nn]; norm_num; linarith
    nlinarith [norm_nonneg δ, Real.sqrt_nonneg (4 - ‖t‖ ^ 2)]
  have hid : t ^ 2 - 2 = 2 * (t * a₁ - 1) - 2 * (t * δ) := by
    rw [ha1_eq]; ring
  have htri : ‖t ^ 2 - 2‖ ≤ 2 * ‖t * a₁ - 1‖ + 2 * ‖t * δ‖ := by
    calc ‖t ^ 2 - 2‖ = ‖2 * (t * a₁ - 1) - 2 * (t * δ)‖ := by rw [hid]
      _ ≤ ‖2 * (t * a₁ - 1)‖ + ‖2 * (t * δ)‖ := norm_sub_le _ _
      _ = 2 * ‖t * a₁ - 1‖ + 2 * ‖t * δ‖ := by simp
  rw [norm_mul] at htri
  have hmul : ‖t‖ * ‖δ‖ ≤ ‖t‖ * (Real.sqrt (4 - ‖t‖ ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left hδle (norm_nonneg t)
  linarith

/-! ### Diagonalized Frobenius bound against `axisCeilingNum` -/

/-- Diagonalized `SL(2, ℂ)` matrix `diag(lam, lam⁻¹)`. -/
def diagSL2 (lam : ℂ) (hlam : lam ≠ 0) : SL2C :=
  ⟨!![lam, 0; 0, lam⁻¹], by simp [Matrix.det_fin_two, mul_inv_cancel₀ hlam]⟩

/-- For a diagonalized loxodromic `D_g = diag(lam, lam⁻¹)` (`1 < ‖lam‖`) and normalized vectors
`p̃ = (1, 1)`, `q̃ = (z, 1)` (`‖z‖ ≤ 1`), any `N ∈ SL(2, ℂ)` mapping either `(D_g p̃, q̃)` or
`(p̃, D_g q̃)` within `D = ‖ω(p̃, q̃)‖` satisfies `‖tr(D_g)‖² * sl2FrobSq N.1 ≤ axisCeilingNum lam`. -/
lemma diag_frob_le_axisCeilingNum {lam z : ℂ} (hL : 1 < ‖lam‖)
    (htr_lt : ‖lam + lam⁻¹‖ < 2) (hz_le : ‖z‖ ≤ 1)
    {p0 q0 : ℂ × ℂ} (hp0 : p0 = (1, 1)) (hq0 : q0 = (z, 1))
    (hDpos : 0 < ‖sl2Wedge p0 q0‖)
    (hgp : ‖sl2Wedge (sl2Act (diagSL2 lam (norm_pos_iff.mp (by linarith))) p0) q0‖ ≤ ‖sl2Wedge p0 q0‖)
    (N : SL2C) (cellLeft : Bool)
    (hcell : ‖lam + lam⁻¹‖ * ‖sl2Wedge p0 q0‖ ≤
      2 * ‖if cellLeft then sl2Wedge (sl2Act (diagSL2 lam (norm_pos_iff.mp (by linarith))) p0) q0
        else sl2Wedge p0 (sl2Act (diagSL2 lam (norm_pos_iff.mp (by linarith))) q0)‖)
    (hN1 : ‖sl2Wedge (sl2Act N (if cellLeft then sl2Act (diagSL2 lam (norm_pos_iff.mp (by linarith))) p0 else p0)) q0‖ ≤
      ‖sl2Wedge p0 q0‖)
    (hN2 : ‖sl2Wedge (sl2Act N (if cellLeft then sl2Act (diagSL2 lam (norm_pos_iff.mp (by linarith))) p0 else p0))
      (sl2Act (diagSL2 lam (norm_pos_iff.mp (by linarith))) q0)‖ ≤ ‖sl2Wedge p0 q0‖)
    (hN3 : ‖sl2Wedge p0 (sl2Act N (if cellLeft then q0 else sl2Act (diagSL2 lam (norm_pos_iff.mp (by linarith))) q0))‖ ≤
      ‖sl2Wedge p0 q0‖)
    (hN4 : ‖sl2Wedge (sl2Act (diagSL2 lam (norm_pos_iff.mp (by linarith))) p0)
      (sl2Act N (if cellLeft then q0 else sl2Act (diagSL2 lam (norm_pos_iff.mp (by linarith))) q0))‖ ≤
      ‖sl2Wedge p0 q0‖) :
    ‖lam + lam⁻¹‖ ^ 2 * sl2FrobSq N.1 ≤ axisCeilingNum lam := by
  have hlam : lam ≠ 0 := norm_pos_iff.mp (by linarith)
  set Dg : SL2C := diagSL2 lam hlam
  set D : ℝ := ‖sl2Wedge p0 q0‖
  set L : ℝ := ‖lam‖
  set M : ℝ := L⁻¹
  set Δ : ℝ := ‖lam - lam⁻¹‖
  set T : ℝ := ‖lam + lam⁻¹‖
  set r₀ : ℝ := (L - 1) / (1 + M)
  set A : ℝ := Real.sqrt (2 + L ^ 2 + M ^ 2 + 2 * (L + M)) / (r₀ * Δ)
  set B : ℝ := Real.sqrt (2 + L ^ 2 + M ^ 2 + 2 * T) / Δ
  have hMpos : 0 < M := inv_pos.mpr (by linarith)
  have hMlt : M < 1 := inv_lt_one_of_one_lt₀ hL
  have hΔpos : 0 < Δ := by
    have : lam - lam⁻¹ ≠ 0 := by
      intro h0
      have heq : lam = lam⁻¹ := sub_eq_zero.mp h0
      have hnorm : L = M := by
        dsimp only [L, M]; rw [← norm_inv, ← heq]
      linarith
    exact norm_pos_iff.mpr this
  have hr₀_pos : 0 < r₀ := div_pos (by linarith) (by linarith)
  have hr₀_lt_one : r₀ < 1 := by
    rw [div_lt_one (by linarith : 0 < 1 + M)]
    have hdiff : L - M ≤ T := by
      have hsub := norm_sub_norm_le lam (-lam⁻¹)
      simpa [L, M, T, norm_inv, sub_neg_eq_add] using hsub
    linarith
  -- Step 1: lower bound `r₀ ≤ ‖z‖`.
  have hDgp : sl2Act Dg p0 = (lam, lam⁻¹) := by
    apply Prod.ext <;> simp [Dg, diagSL2, sl2Act, hp0]
  have hDgq : sl2Act Dg q0 = (lam * z, lam⁻¹) := by
    apply Prod.ext <;> simp [Dg, diagSL2, sl2Act, hq0]
  have hr₀_le_z : r₀ ≤ ‖z‖ := by
    have hDle : D ≤ 1 + ‖z‖ := by
      have h1 : sl2Wedge p0 q0 = 1 - z := by simp [hp0, hq0, sl2Wedge]
      dsimp only [D]; rw [h1]
      simpa using norm_sub_le (1 : ℂ) z
    have hlow : L - M * ‖z‖ ≤ ‖sl2Wedge (sl2Act Dg p0) q0‖ := by
      have h2 : sl2Wedge (sl2Act Dg p0) q0 = lam - lam⁻¹ * z := by
        rw [hDgp]; simp [hq0, sl2Wedge]
      rw [h2]
      have hsub := norm_sub_norm_le lam (lam⁻¹ * z)
      simpa [L, M, norm_mul, norm_inv] using hsub
    have hcomb : L - M * ‖z‖ ≤ 1 + ‖z‖ := hlow.trans (hgp.trans hDle)
    rw [div_le_iff₀ (by linarith : 0 < 1 + M)]
    linarith
  -- Step 2: vector size bound `D * A` from `q0` and `Dg q0`.
  have hcap_q : ∀ v : ℂ × ℂ, ‖sl2Wedge v q0‖ ≤ D → ‖sl2Wedge v (sl2Act Dg q0)‖ ≤ D →
      Boundary.size v ≤ D * A := by
    intro v hv1 hv2
    have hcap := Boundary.cap v q0 (sl2Act Dg q0) D hv1 hv2
    have hw_eq : Boundary.wedge q0 (sl2Act Dg q0) = -z * (lam - lam⁻¹) := by
      rw [hDgq]; simp [hq0, Boundary.wedge]; ring
    have hwn : ‖Boundary.wedge q0 (sl2Act Dg q0)‖ = ‖z‖ * Δ := by
      rw [hw_eq, norm_mul, norm_neg]
    have hnsq_lo : (r₀ * Δ) ^ 2 ≤ Complex.normSq (Boundary.wedge q0 (sl2Act Dg q0)) := by
      rw [← Complex.sq_norm, hwn]
      exact pow_le_pow_left₀ (mul_nonneg hr₀_pos.le hΔpos.le)
        (mul_le_mul_of_nonneg_right hr₀_le_z hΔpos.le) 2
    have hsq_q : Boundary.sq q0 ≤ 2 := by
      simp only [Boundary.sq, hq0, ← Complex.sq_norm, norm_one, one_pow]
      nlinarith [norm_nonneg z]
    have hsq_Dq : Boundary.sq (sl2Act Dg q0) ≤ L ^ 2 + M ^ 2 := by
      rw [hDgq]
      simp only [Boundary.sq, ← Complex.sq_norm, norm_mul, norm_inv]
      have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      nlinarith [sq_nonneg L]
    have hdot_q : ‖Boundary.dot q0 (sl2Act Dg q0)‖ ≤ L + M := by
      rw [hDgq]
      simp only [Boundary.dot, hq0, map_mul, one_mul]
      calc ‖z * (starRingEnd ℂ lam * starRingEnd ℂ z) + starRingEnd ℂ lam⁻¹‖
          ≤ ‖z * (starRingEnd ℂ lam * starRingEnd ℂ z)‖ + ‖starRingEnd ℂ lam⁻¹‖ := norm_add_le _ _
        _ = ‖z‖ ^ 2 * L + M := by
          simp only [norm_mul, Complex.norm_conj, norm_inv, L, M]; ring
        _ ≤ L + M := by
          have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
          nlinarith [norm_nonneg lam]
    have hA_nn : 0 ≤ A := div_nonneg (Real.sqrt_nonneg _) (mul_nonneg hr₀_pos.le hΔpos.le)
    have hDA_nn : 0 ≤ D * A := mul_nonneg hDpos.le hA_nn
    have hnum_nn : 0 ≤ 2 + L ^ 2 + M ^ 2 + 2 * (L + M) := by positivity
    have hsq_ineq : Boundary.size v ^ 2 * (r₀ * Δ) ^ 2 ≤ (D * A) ^ 2 * (r₀ * Δ) ^ 2 := by
      rw [Boundary.size_sq]
      have h1 : Boundary.sq v * (r₀ * Δ) ^ 2 ≤
          Boundary.sq v * Complex.normSq (Boundary.wedge q0 (sl2Act Dg q0)) :=
        mul_le_mul_of_nonneg_left hnsq_lo (Boundary.positive v)
      have h2 : D ^ 2 * (Boundary.sq q0 + Boundary.sq (sl2Act Dg q0) +
          2 * ‖Boundary.dot q0 (sl2Act Dg q0)‖) ≤
          D ^ 2 * (2 + L ^ 2 + M ^ 2 + 2 * (L + M)) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg D)
      have h3 : (D * A) ^ 2 * (r₀ * Δ) ^ 2 = D ^ 2 * (2 + L ^ 2 + M ^ 2 + 2 * (L + M)) := by
        dsimp only [A]
        have hrΔ : r₀ * Δ ≠ 0 := (mul_pos hr₀_pos hΔpos).ne'
        rw [mul_pow, div_pow, Real.sq_sqrt hnum_nn]
        field_simp [hrΔ]
      linarith
    have hsq_v : Boundary.size v ^ 2 ≤ (D * A) ^ 2 :=
      le_of_mul_le_mul_right hsq_ineq (sq_pos_of_pos (mul_pos hr₀_pos hΔpos))
    exact le_of_sq_le_sq hsq_v hDA_nn
  -- Step 3: vector size bound `D * B` from `p0` and `Dg p0`.
  have hcap_p : ∀ v : ℂ × ℂ, ‖sl2Wedge p0 v‖ ≤ D → ‖sl2Wedge (sl2Act Dg p0) v‖ ≤ D →
      Boundary.size v ≤ D * B := by
    intro v hv1 hv2
    have hv1' : ‖Boundary.wedge v p0‖ ≤ D := by
      rw [Boundary.flip, norm_neg]; exact hv1
    have hv2' : ‖Boundary.wedge v (sl2Act Dg p0)‖ ≤ D := by
      rw [Boundary.flip, norm_neg]; exact hv2
    have hcap := Boundary.cap v p0 (sl2Act Dg p0) D hv1' hv2'
    have hw_eq : Boundary.wedge p0 (sl2Act Dg p0) = -(lam - lam⁻¹) := by
      rw [hDgp, hp0]; simp only [Boundary.wedge, one_mul]; ring
    have hnsq_eq : Complex.normSq (Boundary.wedge p0 (sl2Act Dg p0)) = Δ ^ 2 := by
      rw [← Complex.sq_norm, hw_eq, norm_neg]
    have hsq_p : Boundary.sq p0 = 2 := by
      rw [hp0]; simp only [Boundary.sq, map_one]; norm_num
    have hsq_Dp : Boundary.sq (sl2Act Dg p0) = L ^ 2 + M ^ 2 := by
      rw [hDgp]; simp [Boundary.sq, ← Complex.sq_norm, L, M]
    have hdot_p : ‖Boundary.dot p0 (sl2Act Dg p0)‖ = T := by
      rw [hDgp]
      simp only [Boundary.dot, hp0, one_mul, ← map_add, Complex.norm_conj, T]
    have hB_nn : 0 ≤ B := div_nonneg (Real.sqrt_nonneg _) hΔpos.le
    have hDB_nn : 0 ≤ D * B := mul_nonneg hDpos.le hB_nn
    have hnum_nn : 0 ≤ 2 + L ^ 2 + M ^ 2 + 2 * T := by positivity
    have hsq_ineq : Boundary.size v ^ 2 * Δ ^ 2 ≤ (D * B) ^ 2 * Δ ^ 2 := by
      rw [Boundary.size_sq, ← hnsq_eq]
      have h3 : (D * B) ^ 2 * Δ ^ 2 = D ^ 2 * (2 + L ^ 2 + M ^ 2 + 2 * T) := by
        dsimp only [B]
        rw [mul_pow, div_pow, Real.sq_sqrt hnum_nn]
        field_simp [hΔpos.ne']
      rw [hnsq_eq, h3]
      rw [hnsq_eq, hsq_p, hsq_Dp, hdot_p] at hcap
      linarith [hcap]
    have hsq_v : Boundary.size v ^ 2 ≤ (D * B) ^ 2 :=
      le_of_mul_le_mul_right hsq_ineq (sq_pos_of_pos hΔpos)
    exact le_of_sq_le_sq hsq_v hDB_nn
  -- Step 4: compare `A` and `B`, and `√2` vs `√(L² + M²)`.
  have hB_le_A : B ≤ A := by
    have hTle : T ≤ L + M := by
      calc T = ‖lam + lam⁻¹‖ := rfl
        _ ≤ ‖lam‖ + ‖lam⁻¹‖ := norm_add_le _ _
        _ = L + M := by rw [norm_inv]
    have hsqrt_le : Real.sqrt (2 + L ^ 2 + M ^ 2 + 2 * T) ≤
        Real.sqrt (2 + L ^ 2 + M ^ 2 + 2 * (L + M)) :=
      Real.sqrt_le_sqrt (by linarith)
    have hden_le : r₀ * Δ ≤ Δ := by nlinarith
    calc B = Real.sqrt (2 + L ^ 2 + M ^ 2 + 2 * T) / Δ := rfl
      _ ≤ Real.sqrt (2 + L ^ 2 + M ^ 2 + 2 * (L + M)) / Δ :=
        div_le_div_of_nonneg_right hsqrt_le hΔpos.le
      _ ≤ Real.sqrt (2 + L ^ 2 + M ^ 2 + 2 * (L + M)) / (r₀ * Δ) :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (mul_pos hr₀_pos hΔpos) hden_le
  have hsqrt2_le : Real.sqrt 2 ≤ Real.sqrt (L ^ 2 + M ^ 2) := by
    apply Real.sqrt_le_sqrt
    have hLM : L * M = 1 := mul_inv_cancel₀ (by linarith only [hL])
    nlinarith only [sq_nonneg (L - M), hLM]
  have hswap_bound : A * Real.sqrt 2 + B * Real.sqrt (L ^ 2 + M ^ 2) ≤
      A * Real.sqrt (L ^ 2 + M ^ 2) + B * Real.sqrt 2 := by
    nlinarith only [hB_le_A, hsqrt2_le]
  -- Step 5: apply `Boundary.ceiling` to the chosen cell `(x, y)`.
  have hA_nn : 0 ≤ A := div_nonneg (Real.sqrt_nonneg _) (mul_nonneg hr₀_pos.le hΔpos.le)
  have hB_nn : 0 ≤ B := div_nonneg (Real.sqrt_nonneg _) hΔpos.le
  have hfinish : ∀ (x y : ℂ × ℂ),
      Boundary.size (sl2Act N x) ≤ D * A →
      Boundary.size (sl2Act N y) ≤ D * B →
      D * A * Boundary.size y + D * B * Boundary.size x ≤
        D * (A * Real.sqrt (L ^ 2 + M ^ 2) + B * Real.sqrt 2) →
      T * D ≤ 2 * ‖sl2Wedge x y‖ →
      ‖lam + lam⁻¹‖ ^ 2 * sl2FrobSq N.1 ≤ axisCeilingNum lam := by
    intro x y hx_size hy_size hxy_sum_le hcell'
    have hceil := Boundary.ceiling (matOfSL2 N.1) x y (D * A) (D * B) hx_size hy_size
    rw [boundary_F_eq_sl2FrobSq, boundary_wedge_eq_sl2Wedge] at hceil
    have hcauchy := Boundary.cauchy y x
    have hF_bound : sl2FrobSq N.1 * ‖sl2Wedge x y‖ ^ 2 ≤
        (D * A * Boundary.size y + D * B * Boundary.size x) ^ 2 := by
      rw [Complex.sq_norm]
      have hsq_x : Boundary.sq x = Boundary.size x ^ 2 := (Boundary.size_sq x).symm
      have hsq_y : Boundary.sq y = Boundary.size y ^ 2 := (Boundary.size_sq y).symm
      have hcross_le : 2 * (D * A) * (D * B) * ‖Boundary.dot y x‖ ≤
          2 * (D * A) * (D * B) * (Boundary.size y * Boundary.size x) :=
        mul_le_mul_of_nonneg_left hcauchy (by positivity)
      rw [hsq_x, hsq_y] at hceil
      have hexp : (D * A * Boundary.size y + D * B * Boundary.size x) ^ 2 =
          (D * A) ^ 2 * Boundary.size y ^ 2 + (D * B) ^ 2 * Boundary.size x ^ 2 +
            2 * (D * A) * (D * B) * (Boundary.size y * Boundary.size x) := by ring
      linarith only [hceil, hcross_le, hexp]
    have hxy_nn : 0 ≤ D * A * Boundary.size y + D * B * Boundary.size x := by
      have := Boundary.spos x; have := Boundary.spos y; positivity
    have hF_bound2 : sl2FrobSq N.1 * ‖sl2Wedge x y‖ ^ 2 ≤
        D ^ 2 * (A * Real.sqrt (L ^ 2 + M ^ 2) + B * Real.sqrt 2) ^ 2 := by
      have hsq := pow_le_pow_left₀ hxy_nn hxy_sum_le 2
      rw [mul_pow] at hsq
      exact hF_bound.trans hsq
    have hTD2 : T ^ 2 * D ^ 2 ≤ 4 * ‖sl2Wedge x y‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hDpos.le) hcell' 2
      rw [mul_pow, mul_pow] at hsq
      linarith only [hsq]
    have hF_nn : 0 ≤ sl2FrobSq N.1 := by unfold sl2FrobSq; positivity
    have hmul_D2 : T ^ 2 * sl2FrobSq N.1 * D ^ 2 ≤ axisCeilingNum lam * D ^ 2 := by
      have h1 : T ^ 2 * sl2FrobSq N.1 * D ^ 2 = sl2FrobSq N.1 * (T ^ 2 * D ^ 2) := by ring
      have h2 : sl2FrobSq N.1 * (T ^ 2 * D ^ 2) ≤ sl2FrobSq N.1 * (4 * ‖sl2Wedge x y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hTD2 hF_nn
      have h3 : axisCeilingNum lam =
          4 * (A * Real.sqrt (L ^ 2 + M ^ 2) + B * Real.sqrt 2) ^ 2 := rfl
      rw [h1, h3]
      linarith only [h2, hF_bound2]
    exact le_of_mul_le_mul_right hmul_D2 (sq_pos_of_pos hDpos)
  cases cellLeft
  · -- Right cell: `x = p0`, `y = Dg q0`
    simp only [Bool.false_eq_true, ite_false] at hcell hN1 hN2 hN3 hN4
    refine hfinish p0 (sl2Act Dg q0) (hcap_q _ hN1 hN2) (hcap_p _ hN3 hN4) ?_ hcell
    have hsx : Boundary.size p0 = Real.sqrt 2 := by
      rw [hp0]; simp only [Boundary.size, Boundary.sq, map_one]; norm_num
    have hsy : Boundary.size (sl2Act Dg q0) ≤ Real.sqrt (L ^ 2 + M ^ 2) := by
      rw [hDgq]
      apply Real.sqrt_le_sqrt
      simp only [Boundary.sq, ← Complex.sq_norm, norm_mul, norm_inv]
      have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith only [hz_le, norm_nonneg z]
      nlinarith only [hz2, sq_nonneg L]
    rw [hsx]
    have h1 : D * A * Boundary.size (sl2Act Dg q0) ≤ D * A * Real.sqrt (L ^ 2 + M ^ 2) :=
      mul_le_mul_of_nonneg_left hsy (mul_nonneg hDpos.le hA_nn)
    linarith only [h1]
  · -- Left cell: `x = Dg p0`, `y = q0`
    simp only [ite_true] at hcell hN1 hN2 hN3 hN4
    refine hfinish (sl2Act Dg p0) q0 (hcap_q _ hN1 hN2) (hcap_p _ hN3 hN4) ?_ hcell
    have hsx : Boundary.size (sl2Act Dg p0) = Real.sqrt (L ^ 2 + M ^ 2) := by
      rw [hDgp]
      simp only [Boundary.size, Boundary.sq, ← Complex.sq_norm, norm_inv, L, M]
    have hsy : Boundary.size q0 ≤ Real.sqrt 2 := by
      rw [hq0]
      apply Real.sqrt_le_sqrt
      simp only [Boundary.sq, ← Complex.sq_norm, norm_one, one_pow]
      nlinarith only [hz_le, norm_nonneg z]
    rw [hsx]
    have h1 : D * A * Boundary.size q0 ≤ D * A * Real.sqrt 2 :=
      mul_le_mul_of_nonneg_left hsy (mul_nonneg hDpos.le hA_nn)
    have h2 : D * (A * Real.sqrt 2 + B * Real.sqrt (L ^ 2 + M ^ 2)) ≤
        D * (A * Real.sqrt (L ^ 2 + M ^ 2) + B * Real.sqrt 2) :=
      mul_le_mul_of_nonneg_left hswap_bound hDpos.le
    linarith only [h1, h2]

/-! ### Core second-step lemma for any bad triple in `SL(2, ℂ)` -/

/-- Rescaling and balancing a loxodromic bad triple `(g, p, q)` with `‖tr g‖ * D ≤ 2 * ‖ω(gp, q)‖`
bounds any valid mate `h` of cell `(g, 1)` by `axisCeilingNum lam`. -/
lemma mate_axisDisp_le_of_left_cell {g h : SL2C} {p q : ℂ × ℂ} {lam : ℂ}
    (hL : 1 < ‖lam‖) (hroot : lam ^ 2 - Matrix.trace g.1 * lam + 1 = 0)
    (htr_lt : ‖Matrix.trace g.1‖ < 2)
    (hDpos : 0 < ‖sl2Wedge p q‖)
    (hgp : ‖sl2Wedge (sl2Act g p) q‖ ≤ ‖sl2Wedge p q‖)
    (hgq : ‖sl2Wedge p (sl2Act g q)‖ ≤ ‖sl2Wedge p q‖)
    (hcell : ‖Matrix.trace g.1‖ * ‖sl2Wedge p q‖ ≤ 2 * ‖sl2Wedge (sl2Act g p) q‖)
    (h1 : ‖sl2Wedge (sl2Act (h * g) p) q‖ ≤ ‖sl2Wedge p q‖)
    (h2 : ‖sl2Wedge (sl2Act (h * g) p) (sl2Act g q)‖ ≤ ‖sl2Wedge p q‖)
    (h3 : ‖sl2Wedge p (sl2Act h q)‖ ≤ ‖sl2Wedge p q‖)
    (h4 : ‖sl2Wedge (sl2Act g p) (sl2Act h q)‖ ≤ ‖sl2Wedge p q‖) :
    ‖Matrix.trace g.1‖ ^ 2 * axisDisp g lam h ≤ axisCeilingNum lam := by
  have hlam : lam ≠ 0 := norm_pos_iff.mp (by linarith)
  have hne : lam ≠ lam⁻¹ := by
    intro heq
    have hnorm : ‖lam‖ = ‖lam‖⁻¹ := by rw [← norm_inv, ← heq]
    have hlt : ‖lam‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL
    linarith
  have htr_eq : Matrix.trace g.1 = lam + lam⁻¹ := by
    apply mul_left_cancel₀ hlam
    linear_combination -hroot - mul_inv_cancel₀ hlam
  obtain ⟨P, hP⟩ := sl2_diagonalize g lam hlam hne hroot
  set Dg : SL2C := diagSL2 lam hlam
  have hPgP : P * g * P⁻¹ = Dg := Subtype.ext hP
  set H : SL2C := P * h * P⁻¹
  set p₁ : ℂ × ℂ := sl2Act P p
  set q₁ : ℂ × ℂ := sl2Act P q
  -- Transport all determinant identities through `P`.
  have hw_eq : ∀ x y : SL2C,
      sl2Wedge (sl2Act (P * x * P⁻¹) p₁) (sl2Act (P * y * P⁻¹) q₁) =
        sl2Wedge (sl2Act x p) (sl2Act y q) := by
    intro x y
    have hx : P * x * P⁻¹ * P = P * x := by group
    have hy : P * y * P⁻¹ * P = P * y := by group
    calc sl2Wedge (sl2Act (P * x * P⁻¹) (sl2Act P p)) (sl2Act (P * y * P⁻¹) (sl2Act P q))
        = sl2Wedge (sl2Act (P * x * P⁻¹ * P) p) (sl2Act (P * y * P⁻¹ * P) q) := by
          rw [← sl2Act_mul (P * x * P⁻¹) P p, ← sl2Act_mul (P * y * P⁻¹) P q]
      _ = sl2Wedge (sl2Act P (sl2Act x p)) (sl2Act P (sl2Act y q)) := by
          rw [hx, hy, sl2Act_mul P x p, sl2Act_mul P y q]
      _ = sl2Wedge (sl2Act x p) (sl2Act y q) := sl2Wedge_inv P _ _
  have hD1 : sl2Wedge p₁ q₁ = sl2Wedge p q := by
    simpa [p₁, q₁] using sl2Wedge_inv P p q
  have hgp1 : sl2Wedge (sl2Act Dg p₁) q₁ = sl2Wedge (sl2Act g p) q := by
    simpa [hPgP] using hw_eq g 1
  have hgq1 : sl2Wedge p₁ (sl2Act Dg q₁) = sl2Wedge p (sl2Act g q) := by
    simpa [hPgP] using hw_eq 1 g
  have hh1 : sl2Wedge (sl2Act (H * Dg) p₁) q₁ = sl2Wedge (sl2Act (h * g) p) q := by
    have : H * Dg = P * (h * g) * P⁻¹ := by dsimp only [H]; rw [← hPgP]; group
    simpa [this] using hw_eq (h * g) 1
  have hh2 : sl2Wedge (sl2Act (H * Dg) p₁) (sl2Act Dg q₁) =
      sl2Wedge (sl2Act (h * g) p) (sl2Act g q) := by
    have : H * Dg = P * (h * g) * P⁻¹ := by dsimp only [H]; rw [← hPgP]; group
    simpa [this, hPgP] using hw_eq (h * g) g
  have hh3 : sl2Wedge p₁ (sl2Act H q₁) = sl2Wedge p (sl2Act h q) := by
    simpa [H] using hw_eq 1 h
  have hh4 : sl2Wedge (sl2Act Dg p₁) (sl2Act H q₁) = sl2Wedge (sl2Act g p) (sl2Act h q) := by
    simpa [H, hPgP] using hw_eq g h
  -- Both coordinates of `p₁` and `q₁` are nonzero (otherwise `Dg` expands `‖ω‖` by `‖lam‖ > 1`).
  have hD1_ne : sl2Wedge p₁ q₁ ≠ 0 := by rw [hD1]; exact norm_pos_iff.mp hDpos
  have hp1_ne : p₁.1 ≠ 0 := by
    intro hp0
    have he : sl2Wedge p₁ (sl2Act Dg q₁) = lam * sl2Wedge p₁ q₁ := by
      simp [Dg, diagSL2, sl2Act, sl2Wedge, hp0]; ring
    have hle : ‖lam * sl2Wedge p₁ q₁‖ ≤ ‖sl2Wedge p₁ q₁‖ := by
      rw [← he, hgq1, hD1]; exact hgq
    rw [norm_mul] at hle
    exact (mul_lt_mul_of_pos_right hL (norm_pos_iff.mpr hD1_ne)).not_ge (by simpa using hle)
  have hp2_ne : p₁.2 ≠ 0 := by
    intro hp0
    have he : sl2Wedge (sl2Act Dg p₁) q₁ = lam * sl2Wedge p₁ q₁ := by
      simp [Dg, diagSL2, sl2Act, sl2Wedge, hp0]; ring
    have hle : ‖lam * sl2Wedge p₁ q₁‖ ≤ ‖sl2Wedge p₁ q₁‖ := by
      rw [← he, hgp1, hD1]; exact hgp
    rw [norm_mul] at hle
    exact (mul_lt_mul_of_pos_right hL (norm_pos_iff.mpr hD1_ne)).not_ge (by simpa using hle)
  have hq1_ne : q₁.1 ≠ 0 := by
    intro hq0
    have he : sl2Wedge (sl2Act Dg p₁) q₁ = lam * sl2Wedge p₁ q₁ := by
      simp [Dg, diagSL2, sl2Act, sl2Wedge, hq0]; ring
    have hle : ‖lam * sl2Wedge p₁ q₁‖ ≤ ‖sl2Wedge p₁ q₁‖ := by
      rw [← he, hgp1, hD1]; exact hgp
    rw [norm_mul] at hle
    exact (mul_lt_mul_of_pos_right hL (norm_pos_iff.mpr hD1_ne)).not_ge (by simpa using hle)
  have hq2_ne : q₁.2 ≠ 0 := by
    intro hq0
    have he : sl2Wedge p₁ (sl2Act Dg q₁) = lam * sl2Wedge p₁ q₁ := by
      simp [Dg, diagSL2, sl2Act, sl2Wedge, hq0]; ring
    have hle : ‖lam * sl2Wedge p₁ q₁‖ ≤ ‖sl2Wedge p₁ q₁‖ := by
      rw [← he, hgq1, hD1]; exact hgq
    rw [norm_mul] at hle
    exact (mul_lt_mul_of_pos_right hL (norm_pos_iff.mpr hD1_ne)).not_ge (by simpa using hle)
  -- Helper: conjugating `H` by any diagonal matrix `diag(c, c⁻¹)` (`c ≠ 0`) has Frobenius norm
  -- squared equal to `sl2FrobSq (scaleMat2 ‖c‖ H.1) ≥ axisDisp g lam h`.
  have haxis_le_conj : ∀ (c : ℂ) (hc : c ≠ 0),
      axisDisp g lam h ≤ sl2FrobSq (diagSL2 c hc * H * (diagSL2 c hc)⁻¹).1 := by
    intro c hc
    have hax := (UPMech.SL2.axisDisp_eq_diag g h P lam hlam hne hP).2 ‖c‖ (norm_pos_iff.mpr hc)
    refine hax.trans (le_of_eq ?_)
    have hDinv : (diagSL2 c hc)⁻¹.1 = !![c⁻¹, 0; 0, c] := by
      rw [sl2_inv_coe]; ext i j; fin_cases i <;> fin_cases j <;> simp [diagSL2]
    have hcent : (diagSL2 c hc * H * (diagSL2 c hc)⁻¹).1 =
        !![H.1 0 0, c ^ 2 * H.1 0 1; (c ^ 2)⁻¹ * H.1 1 0, H.1 1 1] := by
      ext i j
      change ((diagSL2 c hc).1 * H.1 * (diagSL2 c hc)⁻¹.1) i j = _
      rw [hDinv]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, diagSL2, pow_two] <;>
        field_simp [hc]
    rw [hcent]
    unfold sl2FrobSq scaleMat2
    simp only [H, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      norm_mul, norm_pow, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg ‖c‖),
      Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖c‖))]
  -- Normalize `p₁ = p₁.1 • (1, t)`, `q₁ = q₁.2 • (u, 1)` with `t = p₁.2 / p₁.1`, `u = q₁.1 / q₁.2`.
  set t : ℂ := p₁.2 / p₁.1
  set u : ℂ := q₁.1 / q₁.2
  have ht_ne : t ≠ 0 := div_ne_zero hp2_ne hp1_ne
  have hu_ne : u ≠ 0 := div_ne_zero hq1_ne hq2_ne
  -- Case split on `‖t * u‖ ≤ 1` vs `1 < ‖t * u‖`.
  by_cases htu : ‖t * u‖ ≤ 1
  · -- Conjugate by `diag(c, c⁻¹)` with `c² = t`, sending `(1, t) ↦ c • (1, 1)` and `(u, 1) ↦ c⁻¹ • (t u, 1)`.
    obtain ⟨c, hc2⟩ := exists_csqrt t
    have hc : c ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num)] at hc2; exact ht_ne hc2.symm
    set Dc : SL2C := diagSL2 c hc
    set N : SL2C := Dc * H * Dc⁻¹
    have hDcDg : Dc * Dg * Dc⁻¹ = Dg := by
      apply Subtype.ext
      have hDinv : Dc⁻¹.1 = !![c⁻¹, 0; 0, c] := by
        rw [sl2_inv_coe]; ext i j; fin_cases i <;> fin_cases j <;> simp [Dc, diagSL2]
      ext i j
      change (Dc.1 * Dg.1 * Dc⁻¹.1) i j = Dg.1 i j
      rw [hDinv]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Dc, Dg, diagSL2] <;>
        field_simp [hc]
    -- `sl2Act Dc p₁ = (p₁.1 * c) • (1, 1)` and `sl2Act Dc q₁ = (q₁.2 * c⁻¹) • (t * u, 1)`.
    set α : ℂ := p₁.1 * c
    set β : ℂ := q₁.2 * c⁻¹
    have hαβ : α * β = p₁.1 * q₁.2 := by
      dsimp only [α, β]; field_simp [hc]
    have hαβ_ne : α * β ≠ 0 := by rw [hαβ]; exact mul_ne_zero hp1_ne hq2_ne
    have hDcp : sl2Act Dc p₁ = (α * (1 : ℂ), α * (1 : ℂ)) := by
      apply Prod.ext <;> simp only [Dc, diagSL2, sl2Act, α, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul,
        add_zero, zero_add, mul_one]
      · ring
      · have hp2 : p₁.2 = p₁.1 * c ^ 2 := by
          rw [hc2]; dsimp only [t]; exact (mul_div_cancel₀ _ hp1_ne).symm
        rw [hp2]; field_simp [hc]
    have hDcq : sl2Act Dc q₁ = (β * (t * u), β * (1 : ℂ)) := by
      apply Prod.ext <;> simp only [Dc, diagSL2, sl2Act, β, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul,
        add_zero, zero_add, mul_one]
      · have hq1 : q₁.1 = q₁.2 * u := (mul_div_cancel₀ _ hq2_ne).symm
        rw [hq1, ← hc2]; field_simp [hc]
      · ring
    have hw_scale : ∀ X Y : SL2C,
        sl2Wedge (sl2Act (Dc * X * Dc⁻¹) (1, 1)) (sl2Act (Dc * Y * Dc⁻¹) (t * u, 1)) =
          (α * β)⁻¹ * sl2Wedge (sl2Act X p₁) (sl2Act Y q₁) := by
      intro X Y
      have h1 : sl2Wedge (sl2Act X p₁) (sl2Act Y q₁) =
          sl2Wedge (sl2Act (Dc * X * Dc⁻¹) (sl2Act Dc p₁))
            (sl2Act (Dc * Y * Dc⁻¹) (sl2Act Dc q₁)) := by
        have hx : Dc * X * Dc⁻¹ * Dc = Dc * X := by group
        have hy : Dc * Y * Dc⁻¹ * Dc = Dc * Y := by group
        calc sl2Wedge (sl2Act X p₁) (sl2Act Y q₁)
            = sl2Wedge (sl2Act Dc (sl2Act X p₁)) (sl2Act Dc (sl2Act Y q₁)) := (sl2Wedge_inv Dc _ _).symm
          _ = sl2Wedge (sl2Act (Dc * X * Dc⁻¹ * Dc) p₁) (sl2Act (Dc * Y * Dc⁻¹ * Dc) q₁) := by
              rw [hx, hy, sl2Act_mul Dc X p₁, sl2Act_mul Dc Y q₁]
          _ = sl2Wedge (sl2Act (Dc * X * Dc⁻¹) (sl2Act Dc p₁))
                (sl2Act (Dc * Y * Dc⁻¹) (sl2Act Dc q₁)) := by
              rw [sl2Act_mul (Dc * X * Dc⁻¹) Dc p₁, sl2Act_mul (Dc * Y * Dc⁻¹) Dc q₁]
      rw [h1, hDcp, hDcq, sl2Act_smul _ α (1, 1), sl2Act_smul _ β (t * u, 1), sl2Wedge_smul,
        ← mul_assoc, inv_mul_cancel₀ hαβ_ne, one_mul]
    have hnorm_sc : ∀ X Y : SL2C,
        ‖sl2Wedge (sl2Act (Dc * X * Dc⁻¹) (1, 1)) (sl2Act (Dc * Y * Dc⁻¹) (t * u, 1))‖ =
          ‖α * β‖⁻¹ * ‖sl2Wedge (sl2Act X p₁) (sl2Act Y q₁)‖ := by
      intro X Y; rw [hw_scale, norm_mul, norm_inv]
    have hD_sc : ‖sl2Wedge (1, 1) (t * u, 1)‖ = ‖α * β‖⁻¹ * ‖sl2Wedge p q‖ := by
      simpa [hD1] using hnorm_sc 1 1
    have hD_sc_pos : 0 < ‖sl2Wedge (1, 1) (t * u, 1)‖ := by
      rw [hD_sc]; exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hαβ_ne)) hDpos
    have hsc_le : ∀ X Y : SL2C, ‖sl2Wedge (sl2Act X p₁) (sl2Act Y q₁)‖ ≤ ‖sl2Wedge p q‖ →
        ‖sl2Wedge (sl2Act (Dc * X * Dc⁻¹) (1, 1)) (sl2Act (Dc * Y * Dc⁻¹) (t * u, 1))‖ ≤
          ‖sl2Wedge (1, 1) (t * u, 1)‖ := by
      intro X Y hle
      rw [hnorm_sc, hD_sc]
      exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (norm_nonneg _))
    have hNDg : Dc * (H * Dg) * Dc⁻¹ = N * Dg :=
      calc Dc * (H * Dg) * Dc⁻¹ = (Dc * H * Dc⁻¹) * (Dc * Dg * Dc⁻¹) := by group
        _ = N * Dg := by rw [hDcDg]
    have hfrob := diag_frob_le_axisCeilingNum (lam := lam) (z := t * u) hL
      (by rwa [← htr_eq]) htu rfl rfl hD_sc_pos
      (by simpa [hDcDg] using hsc_le Dg 1 (by simpa [sl2Act_one, hgp1] using hgp))
      N true
      (by
        simp only [ite_true]
        have hgp_sc : ‖sl2Wedge (sl2Act Dg (1, 1)) (t * u, 1)‖ =
            ‖α * β‖⁻¹ * ‖sl2Wedge (sl2Act g p) q‖ := by
          simpa [hDcDg, hgp1] using hnorm_sc Dg 1
        rw [hgp_sc, hD_sc, ← htr_eq]
        have := mul_le_mul_of_nonneg_left hcell (inv_nonneg.mpr (norm_nonneg (α * β)))
        linarith)
      (by simpa [sl2Act_mul, hNDg] using hsc_le (H * Dg) 1 (by simpa [sl2Act_one, hh1] using h1))
      (by simpa [sl2Act_mul, hNDg, hDcDg] using hsc_le (H * Dg) Dg (by rw [hh2]; exact h2))
      (by simpa [N] using hsc_le 1 H (by simpa [sl2Act_one, hh3] using h3))
      (by simpa [N, hDcDg] using hsc_le Dg H (by rw [hh4]; exact h4))
    rw [htr_eq]
    exact (mul_le_mul_of_nonneg_left (haxis_le_conj c hc) (sq_nonneg _)).trans hfrob
  · -- Case `1 < ‖t * u‖`: swap `p₁ ↔ q₁` and use `z' = (t * u)⁻¹` with `‖z'‖ ≤ 1`, right cell!
    push Not at htu
    have htu_inv : ‖(t * u)⁻¹‖ ≤ 1 := by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ htu.le
    obtain ⟨c, hc2⟩ := exists_csqrt u⁻¹
    have hc : c ≠ 0 := by
      intro h0; rw [h0, zero_pow (by norm_num)] at hc2; exact inv_ne_zero hu_ne hc2.symm
    set Dc : SL2C := diagSL2 c hc
    set N : SL2C := Dc * H * Dc⁻¹
    have hDcDg : Dc * Dg * Dc⁻¹ = Dg := by
      apply Subtype.ext
      have hDinv : Dc⁻¹.1 = !![c⁻¹, 0; 0, c] := by
        rw [sl2_inv_coe]; ext i j; fin_cases i <;> fin_cases j <;> simp [Dc, diagSL2]
      ext i j
      change (Dc.1 * Dg.1 * Dc⁻¹.1) i j = Dg.1 i j
      rw [hDinv]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Dc, Dg, diagSL2] <;>
        field_simp [hc]
    -- `sl2Act Dc q₁ = (q₁.1 * c) • (1, 1)` and `sl2Act Dc p₁ = (p₁.2 * c⁻¹) • ((t * u)⁻¹, 1)`.
    set α : ℂ := q₁.1 * c
    set β : ℂ := p₁.2 * c⁻¹
    have hαβ : α * β = q₁.1 * p₁.2 := by
      dsimp only [α, β]; field_simp [hc]
    have hαβ_ne : α * β ≠ 0 := by rw [hαβ]; exact mul_ne_zero hq1_ne hp2_ne
    have hDcq : sl2Act Dc q₁ = (α * (1 : ℂ), α * (1 : ℂ)) := by
      apply Prod.ext <;> simp only [Dc, diagSL2, sl2Act, α, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul,
        add_zero, zero_add, mul_one]
      · ring
      · have hq2 : q₁.2 = q₁.1 * c ^ 2 := by
          rw [hc2]; dsimp only [u]; field_simp [hq1_ne, hq2_ne]
        rw [hq2]; field_simp [hc]
    have hDcp : sl2Act Dc p₁ = (β * (t * u)⁻¹, β * (1 : ℂ)) := by
      apply Prod.ext <;> simp only [Dc, diagSL2, sl2Act, β, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul,
        add_zero, zero_add, mul_one]
      · have hp1 : p₁.1 = p₁.2 * t⁻¹ := by dsimp only [t]; field_simp [hp1_ne, hp2_ne]
        rw [hp1, mul_inv, ← hc2]; field_simp [hc]
      · ring
    have hw_scale : ∀ X Y : SL2C,
        sl2Wedge (sl2Act (Dc * Y * Dc⁻¹) (1, 1)) (sl2Act (Dc * X * Dc⁻¹) ((t * u)⁻¹, 1)) =
          -(α * β)⁻¹ * sl2Wedge (sl2Act X p₁) (sl2Act Y q₁) := by
      intro X Y
      have h1 : sl2Wedge (sl2Act Y q₁) (sl2Act X p₁) =
          sl2Wedge (sl2Act (Dc * Y * Dc⁻¹) (sl2Act Dc q₁))
            (sl2Act (Dc * X * Dc⁻¹) (sl2Act Dc p₁)) := by
        have hx : Dc * X * Dc⁻¹ * Dc = Dc * X := by group
        have hy : Dc * Y * Dc⁻¹ * Dc = Dc * Y := by group
        calc sl2Wedge (sl2Act Y q₁) (sl2Act X p₁)
            = sl2Wedge (sl2Act Dc (sl2Act Y q₁)) (sl2Act Dc (sl2Act X p₁)) := (sl2Wedge_inv Dc _ _).symm
          _ = sl2Wedge (sl2Act (Dc * Y * Dc⁻¹ * Dc) q₁) (sl2Act (Dc * X * Dc⁻¹ * Dc) p₁) := by
              rw [hy, hx, sl2Act_mul Dc Y q₁, sl2Act_mul Dc X p₁]
          _ = sl2Wedge (sl2Act (Dc * Y * Dc⁻¹) (sl2Act Dc q₁))
                (sl2Act (Dc * X * Dc⁻¹) (sl2Act Dc p₁)) := by
              rw [sl2Act_mul (Dc * Y * Dc⁻¹) Dc q₁, sl2Act_mul (Dc * X * Dc⁻¹) Dc p₁]
      rw [sl2Wedge_swap (sl2Act Y q₁) (sl2Act X p₁),
        h1, hDcq, hDcp, sl2Act_smul _ α (1, 1), sl2Act_smul _ β ((t * u)⁻¹, 1), sl2Wedge_smul]
      rw [mul_neg, neg_mul, neg_neg, ← mul_assoc, inv_mul_cancel₀ hαβ_ne, one_mul]
    have hnorm_sc : ∀ X Y : SL2C,
        ‖sl2Wedge (sl2Act (Dc * Y * Dc⁻¹) (1, 1)) (sl2Act (Dc * X * Dc⁻¹) ((t * u)⁻¹, 1))‖ =
          ‖α * β‖⁻¹ * ‖sl2Wedge (sl2Act X p₁) (sl2Act Y q₁)‖ := by
      intro X Y; rw [hw_scale, norm_mul, norm_neg, norm_inv]
    have hD_sc : ‖sl2Wedge (1, 1) ((t * u)⁻¹, 1)‖ = ‖α * β‖⁻¹ * ‖sl2Wedge p q‖ := by
      simpa [hD1] using hnorm_sc 1 1
    have hD_sc_pos : 0 < ‖sl2Wedge (1, 1) ((t * u)⁻¹, 1)‖ := by
      rw [hD_sc]; exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hαβ_ne)) hDpos
    have hsc_le : ∀ X Y : SL2C, ‖sl2Wedge (sl2Act X p₁) (sl2Act Y q₁)‖ ≤ ‖sl2Wedge p q‖ →
        ‖sl2Wedge (sl2Act (Dc * Y * Dc⁻¹) (1, 1)) (sl2Act (Dc * X * Dc⁻¹) ((t * u)⁻¹, 1))‖ ≤
          ‖sl2Wedge (1, 1) ((t * u)⁻¹, 1)‖ := by
      intro X Y hle
      rw [hnorm_sc, hD_sc]
      exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (norm_nonneg _))
    have hNDg : Dc * (H * Dg) * Dc⁻¹ = N * Dg :=
      calc Dc * (H * Dg) * Dc⁻¹ = (Dc * H * Dc⁻¹) * (Dc * Dg * Dc⁻¹) := by group
        _ = N * Dg := by rw [hDcDg]
    have hfrob := diag_frob_le_axisCeilingNum (lam := lam) (z := (t * u)⁻¹) hL
      (by rwa [← htr_eq]) htu_inv rfl rfl hD_sc_pos
      (by simpa [hDcDg] using hsc_le 1 Dg (by simpa [sl2Act_one, hgq1] using hgq))
      N false
      (by
        simp only [Bool.false_eq_true, ite_false]
        have hgp_sc : ‖sl2Wedge (1, 1) (sl2Act Dg ((t * u)⁻¹, 1))‖ =
            ‖α * β‖⁻¹ * ‖sl2Wedge (sl2Act g p) q‖ := by
          simpa [hDcDg, hgp1] using hnorm_sc Dg 1
        rw [hgp_sc, hD_sc, ← htr_eq]
        have := mul_le_mul_of_nonneg_left hcell (inv_nonneg.mpr (norm_nonneg (α * β)))
        linarith)
      (by simpa [N] using hsc_le 1 H (by simpa [sl2Act_one, hh3] using h3))
      (by simpa [N, hDcDg] using hsc_le Dg H (by rw [hh4]; exact h4))
      (by simpa [sl2Act_mul, hNDg] using hsc_le (H * Dg) 1 (by simpa [sl2Act_one, hh1] using h1))
      (by simpa [sl2Act_mul, hNDg, hDcDg] using hsc_le (H * Dg) Dg (by rw [hh2]; exact h2))
    rw [htr_eq]
    exact (mul_le_mul_of_nonneg_left (haxis_le_conj c hc) (sq_nonneg _)).trans hfrob

/-- One-sided second-step mate obstruction for cell `(g, 1)` when `‖ω(p, g q)‖ ≤ ‖ω(g p, q)‖`. -/
lemma second_step_left_cell_bound {Γ : Subgroup SL2C} [DecidableEq Γ] {g : Γ} {p q : ℂ × ℂ}
    (hbad : IsBadTriple (sl2Pairing Γ) g p q)
    (hge : ‖sl2Wedge p (sl2Act g.1 q)‖ ≤ ‖sl2Wedge (sl2Act g.1 p) q‖)
    {h : Γ} (_hh : h ≠ 1)
    (ht : ∀ t ∈ ({1, g} : Finset Γ),
      ‖sl2Wedge (sl2Act (h * g).1 p) (sl2Act t.1 q)‖ ≤ ‖sl2Wedge p q‖)
    (hs : ∀ s ∈ ({1, g} : Finset Γ),
      ‖sl2Wedge (sl2Act s.1 p) (sl2Act h.1 q)‖ ≤ ‖sl2Wedge p q‖) :
    ‖Matrix.trace h.1.1‖ * ‖Matrix.trace g.1.1‖ < 4 ∧
    ∀ lam : ℂ, 1 < ‖lam‖ → lam ^ 2 - Matrix.trace g.1.1 * lam + 1 = 0 →
      ‖Matrix.trace g.1.1‖ ^ 2 * axisDisp g.1 lam h.1 ≤ axisCeilingNum lam ∧
      (2 + ‖Matrix.trace g.1.1‖ * Real.sqrt (4 - ‖Matrix.trace g.1.1‖ ^ 2) <
          ‖Matrix.trace g.1.1 ^ 2 - 2‖ → h.1 ≠ g.1 ∧ h.1 ≠ g.1⁻¹) := by
  have hDpos : 0 < ‖sl2Wedge p q‖ := norm_pos_iff.mpr hbad.2.1
  have hDne : sl2Wedge p q ≠ 0 := hbad.2.1
  have htr_lt : ‖Matrix.trace g.1.1‖ < 2 :=
    sl2_sharp (sl2_cross g.1 p q) hbad.2.2.1 hbad.2.2.2.1 hbad.2.2.2.2
  set a₁ : ℂ := sl2Wedge (sl2Act g.1 p) q / sl2Wedge p q
  set a₂ : ℂ := sl2Wedge p (sl2Act g.1 q) / sl2Wedge p q
  have ha_sum : a₁ + a₂ = Matrix.trace g.1.1 := by
    dsimp only [a₁, a₂]
    rw [← add_div, sl2_cross, mul_div_cancel_right₀ _ hDne]
  have ha_ne : a₁ ≠ a₂ := fun heq ↦ hbad.2.2.1 (by
    change sl2Wedge (sl2Act g.1 p) q = sl2Wedge p (sl2Act g.1 q)
    have := congrArg (· * sl2Wedge p q) heq
    simpa [a₁, a₂, div_mul_cancel₀ _ hDne] using this)
  have ha1_le : ‖a₁‖ ≤ 1 := by
    dsimp only [a₁]; rw [norm_div, div_le_one hDpos]; exact hbad.2.2.2.1
  have ha2_le : ‖a₂‖ ≤ 1 := by
    dsimp only [a₂]; rw [norm_div, div_le_one hDpos]; exact hbad.2.2.2.2
  have ha_max : max ‖a₁‖ ‖a₂‖ = ‖a₁‖ := by
    apply max_eq_left
    dsimp only [a₁, a₂]
    rw [norm_div, norm_div]
    exact div_le_div_of_nonneg_right hge hDpos.le
  have htr_strict : ‖Matrix.trace g.1.1‖ < 2 * ‖a₁‖ := by
    simpa [ha_max] using norm_trace_lt_two_mul_max ha_sum ha_ne
  have h1 : ‖sl2Wedge (sl2Act (h.1 * g.1) p) q‖ ≤ ‖sl2Wedge p q‖ := by
    simpa [Subgroup.coe_mul] using ht 1 (mem_insert_self _ _)
  have h2 : ‖sl2Wedge (sl2Act (h.1 * g.1) p) (sl2Act g.1 q)‖ ≤ ‖sl2Wedge p q‖ :=
    ht g (mem_insert_of_mem (mem_singleton_self _))
  have h3 : ‖sl2Wedge p (sl2Act h.1 q)‖ ≤ ‖sl2Wedge p q‖ := by
    simpa using hs 1 (mem_insert_self _ _)
  have h4 : ‖sl2Wedge (sl2Act g.1 p) (sl2Act h.1 q)‖ ≤ ‖sl2Wedge p q‖ :=
    hs g (mem_insert_of_mem (mem_singleton_self _))
  -- 1. Strict trace product bound `‖tr h‖ * ‖tr g‖ < 4`.
  have htr_prod : ‖Matrix.trace h.1.1‖ * ‖Matrix.trace g.1.1‖ < 4 := by
    have hcross_h := sl2_cross h.1 (sl2Act g.1 p) q
    rw [← sl2Act_mul] at hcross_h
    have hle_sum : ‖Matrix.trace h.1.1‖ * ‖sl2Wedge (sl2Act g.1 p) q‖ ≤ 2 * ‖sl2Wedge p q‖ := by
      calc ‖Matrix.trace h.1.1‖ * ‖sl2Wedge (sl2Act g.1 p) q‖
          = ‖Matrix.trace h.1.1 * sl2Wedge (sl2Act g.1 p) q‖ := (norm_mul _ _).symm
        _ = ‖sl2Wedge (sl2Act (h.1 * g.1) p) q + sl2Wedge (sl2Act g.1 p) (sl2Act h.1 q)‖ := by
          rw [hcross_h]
        _ ≤ ‖sl2Wedge (sl2Act (h.1 * g.1) p) q‖ + ‖sl2Wedge (sl2Act g.1 p) (sl2Act h.1 q)‖ :=
          norm_add_le _ _
        _ ≤ 2 * ‖sl2Wedge p q‖ := by linarith
    have htr_h_a1 : ‖Matrix.trace h.1.1‖ * ‖a₁‖ ≤ 2 := by
      have : ‖Matrix.trace h.1.1‖ * ‖a₁‖ * ‖sl2Wedge p q‖ ≤ 2 * ‖sl2Wedge p q‖ := by
        have ha1_eq : ‖a₁‖ * ‖sl2Wedge p q‖ = ‖sl2Wedge (sl2Act g.1 p) q‖ := by
          dsimp only [a₁]; rw [norm_div, div_mul_cancel₀ _ hDpos.ne']
        rw [mul_assoc, ha1_eq]; exact hle_sum
      exact le_of_mul_le_mul_right this hDpos
    by_cases hzh : ‖Matrix.trace h.1.1‖ = 0
    · rw [hzh, zero_mul]; norm_num
    · have hpos_h : 0 < ‖Matrix.trace h.1.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzh)
      calc ‖Matrix.trace h.1.1‖ * ‖Matrix.trace g.1.1‖
          < ‖Matrix.trace h.1.1‖ * (2 * ‖a₁‖) := mul_lt_mul_of_pos_left htr_strict hpos_h
        _ = 2 * (‖Matrix.trace h.1.1‖ * ‖a₁‖) := by ring
        _ ≤ 4 := by linarith
  refine ⟨htr_prod, fun lam hL hroot ↦ ⟨?_, ?_⟩⟩
  · -- 2. Closed-form axis-displacement bound.
    have hcell : ‖Matrix.trace g.1.1‖ * ‖sl2Wedge p q‖ ≤ 2 * ‖sl2Wedge (sl2Act g.1 p) q‖ := by
      have ha1_eq : ‖a₁‖ * ‖sl2Wedge p q‖ = ‖sl2Wedge (sl2Act g.1 p) q‖ := by
        dsimp only [a₁]; rw [norm_div, div_mul_cancel₀ _ hDpos.ne']
      have := mul_le_mul_of_nonneg_right htr_strict.le hDpos.le
      linarith
    exact mate_axisDisp_le_of_left_cell hL hroot htr_lt hDpos hbad.2.2.2.1 hbad.2.2.2.2
      hcell h1 h2 h3 h4
  · -- 3. Trace margin rules out `h = g` and `h = g⁻¹`.
    intro hmarg
    have hnot_sq : ¬ ‖sl2Wedge (sl2Act (g.1 * g.1) p) q‖ ≤ ‖sl2Wedge p q‖ := by
      intro hsq_le
      have hta : ‖Matrix.trace g.1.1 * a₁ - 1‖ ≤ 1 := by
        have hdiv : Matrix.trace g.1.1 * a₁ - 1 =
            sl2Wedge (sl2Act (g.1 * g.1) p) q / sl2Wedge p q := by
          rw [sl2Wedge_sq_left]
          dsimp only [a₁]
          field_simp [hDne]
        rw [hdiv, norm_div, div_le_one hDpos]
        exact hsq_le
      exact hmarg.not_ge (trace_sq_sub_two_le_of_mul_sub_one_le ha_sum ha1_le ha2_le hta)
    refine ⟨fun heq ↦ hnot_sq (by simpa [heq] using h1), fun heq ↦ hnot_sq ?_⟩
    have hshift : sl2Wedge (sl2Act (g.1 * g.1) p) q = sl2Wedge (sl2Act g.1 p) (sl2Act g.1⁻¹ q) := by
      rw [← sl2Wedge_inv g.1⁻¹ (sl2Act (g.1 * g.1) p) q, ← sl2Act_mul]
      have : g.1⁻¹ * (g.1 * g.1) = g.1 := by group
      rw [this]
    rw [hshift, ← heq]
    exact h4

/-- Unified second-step cell selection: every bad triple `(g, p, q)` of `sl2Pairing Γ` has a cell
`(x, y) ∈ {1, g} × {1, g}` whose every valid mate `h ≠ 1` obeys the trace and axis-displacement
obstruction bounds. -/
lemma second_step_cell_bound {Γ : Subgroup SL2C} [DecidableEq Γ] {g : Γ} {p q : ℂ × ℂ}
    (hbad : IsBadTriple (sl2Pairing Γ) g p q) :
    ∃ x ∈ ({1, g} : Finset Γ), ∃ y ∈ ({1, g} : Finset Γ),
      ∀ h : Γ, h ≠ 1 →
        (∀ t ∈ ({1, g} : Finset Γ),
          ‖sl2Wedge (sl2Act (h * x).1 p) (sl2Act t.1 q)‖ ≤ ‖sl2Wedge p q‖) →
        (∀ s ∈ ({1, g} : Finset Γ),
          ‖sl2Wedge (sl2Act s.1 p) (sl2Act (h * y).1 q)‖ ≤ ‖sl2Wedge p q‖) →
        ‖Matrix.trace h.1.1‖ * ‖Matrix.trace g.1.1‖ < 4 ∧
        ∀ lam : ℂ, 1 < ‖lam‖ → lam ^ 2 - Matrix.trace g.1.1 * lam + 1 = 0 →
          ‖Matrix.trace g.1.1‖ ^ 2 * axisDisp g.1 lam h.1 ≤ axisCeilingNum lam ∧
          (2 + ‖Matrix.trace g.1.1‖ * Real.sqrt (4 - ‖Matrix.trace g.1.1‖ ^ 2) <
              ‖Matrix.trace g.1.1 ^ 2 - 2‖ → h.1 ≠ g.1 ∧ h.1 ≠ g.1⁻¹) := by
  by_cases hge : ‖sl2Wedge p (sl2Act g.1 q)‖ ≤ ‖sl2Wedge (sl2Act g.1 p) q‖
  · refine ⟨g, mem_insert_of_mem (mem_singleton_self _), 1, mem_insert_self _ _,
      fun h hh ht hs ↦ ?_⟩
    exact second_step_left_cell_bound hbad hge hh ht (by simpa using hs)
  · push Not at hge
    -- Swap `(p, q) ↦ (q, p)` to reduce cell `(1, g)` to cell `(g, 1)`.
    have hbad' : IsBadTriple (sl2Pairing Γ) g q p := by
      refine ⟨hbad.1, ?_, ?_, ?_, ?_⟩
      · change sl2Wedge q p ≠ 0
        rw [sl2Wedge_swap]; exact neg_ne_zero.mpr hbad.2.1
      · change sl2Wedge (sl2Act g.1 q) p ≠ sl2Wedge q (sl2Act g.1 p)
        rw [sl2Wedge_swap p, sl2Wedge_swap (sl2Act g.1 p)]
        intro heq; exact hbad.2.2.1 (neg_inj.mp heq.symm)
      · change ‖sl2Wedge (sl2Act g.1 q) p‖ ≤ ‖sl2Wedge q p‖
        rw [sl2Wedge_swap p, sl2Wedge_swap p, norm_neg, norm_neg]; exact hbad.2.2.2.2
      · change ‖sl2Wedge q (sl2Act g.1 p)‖ ≤ ‖sl2Wedge q p‖
        rw [sl2Wedge_swap (sl2Act g.1 p), sl2Wedge_swap p, norm_neg, norm_neg]; exact hbad.2.2.2.1
    have hge' : ‖sl2Wedge q (sl2Act g.1 p)‖ ≤ ‖sl2Wedge (sl2Act g.1 q) p‖ := by
      rw [sl2Wedge_swap (sl2Act g.1 p), sl2Wedge_swap p, norm_neg, norm_neg]
      exact hge.le
    refine ⟨1, mem_insert_self _ _, g, mem_insert_of_mem (mem_singleton_self _),
      fun h hh ht hs ↦ ?_⟩
    refine second_step_left_cell_bound hbad' hge' hh ?_ ?_
    · intro s hsm
      rw [sl2Wedge_swap, sl2Wedge_swap p, norm_neg, norm_neg]
      exact hs s hsm
    · intro t htm
      rw [sl2Wedge_swap, sl2Wedge_swap p, norm_neg, norm_neg]
      simpa using ht t htm

/-! ### Theorems 8 and 9: Second-step obstruction and analytic depth-1 criterion -/

/-- **Theorem 8 (Second-step trace-and-axis obstruction)**: if `Γ ≤ SL(2, ℂ)` has no element of
order `2` and fails `UniqueProds`, then there exist nontrivial `g, h ∈ Γ` with `‖tr(g)‖ < 2`,
`‖tr(h)‖ * ‖tr(g)‖ < 4`, and for any expanding eigenvalue `λ` of `g` (`1 < ‖λ‖`),
`‖tr(g)‖² * axisDisp g λ h ≤ axisCeilingNum λ` (and `h ∉ {g, g⁻¹}` whenever the trace margin
holds). -/
theorem sl2C_second_step_obstruction (Γ : Subgroup SL2C) (h2 : NoOrderTwo Γ)
    (hnu : ¬ UniqueProds Γ) :
    ∃ g ∈ Γ, ∃ h ∈ Γ, g ≠ 1 ∧ h ≠ 1 ∧
      ‖Matrix.trace g.1‖ < 2 ∧
      ‖Matrix.trace h.1‖ * ‖Matrix.trace g.1‖ < 4 ∧
      ∀ lam : ℂ, 1 < ‖lam‖ → lam ^ 2 - Matrix.trace g.1 * lam + 1 = 0 →
        ‖Matrix.trace g.1‖ ^ 2 * axisDisp g lam h ≤ axisCeilingNum lam ∧
        (2 + ‖Matrix.trace g.1‖ * Real.sqrt (4 - ‖Matrix.trace g.1‖ ^ 2) <
            ‖Matrix.trace g.1 ^ 2 - 2‖ → h ≠ g ∧ h ≠ g⁻¹) := by
  let _ : DecidableEq Γ := Classical.decEq Γ
  have hnot1 : ¬ IsDepthPeakFree (sl2Pairing Γ) 1 := fun h1 ↦
    hnu (UPMech.Game.uniqueProds_of_peakFree (sl2Pairing Γ) h2
      (UPMech.Hierarchy.peakFree_of_depthPeakFree _ 1 h1))
  unfold IsDepthPeakFree at hnot1
  push Not at hnot1
  obtain ⟨g, p, q, hbad, hnc⟩ := hnot1
  obtain ⟨x, hx, y, hy, hbound⟩ := second_step_cell_bound hbad
  -- Since `PeakClosedDepth · 1 {1, g} {1, g}` fails, the cell `(x, y)` must admit some valid mate.
  have hex_h : ∃ h : Γ, h ≠ 1 ∧
      (∀ t ∈ ({1, g} : Finset Γ),
        ‖sl2Wedge (sl2Act (h * x).1 p) (sl2Act t.1 q)‖ ≤ ‖sl2Wedge p q‖) ∧
      (∀ s ∈ ({1, g} : Finset Γ),
        ‖sl2Wedge (sl2Act s.1 p) (sl2Act (h * y).1 q)‖ ≤ ‖sl2Wedge p q‖) := by
    by_contra hno
    push Not at hno
    apply hnc
    refine PeakClosedDepth.branch x y hx hy fun h hh ht hs ↦ ?_
    obtain ⟨s, hs_mem, hs_gt⟩ := hno h hh ht
    exact (hs_gt.not_ge (hs s hs_mem)).elim
  obtain ⟨h, hh, ht, hs⟩ := hex_h
  obtain ⟨htr_prod, hlam_all⟩ := hbound h hh ht hs
  have htr_g : ‖Matrix.trace g.1.1‖ < 2 :=
    sl2_sharp (sl2_cross g.1 p q) hbad.2.2.1 hbad.2.2.2.1 hbad.2.2.2.2
  refine ⟨g.1, g.2, h.1, h.2, fun h1 ↦ hbad.1 (Subtype.ext h1),
    fun h1 ↦ hh (Subtype.ext h1), htr_g, htr_prod, hlam_all⟩

/-- **Theorem 9 (Analytic Depth-1 UP Criterion)**: `AxisGap Γ` implies depth-1 peak-freeness and
hence `UniqueProds Γ`, with zero box covering. -/
theorem sl2C_depthOne_of_axisGap (Γ : Subgroup SL2C) (h2 : NoOrderTwo Γ)
    (hgap : AxisGap Γ) :
    IsDepthPeakFree (sl2Pairing Γ) 1 ∧ UniqueProds Γ := by
  let _ : DecidableEq Γ := Classical.decEq Γ
  have h1 : IsDepthPeakFree (sl2Pairing Γ) 1 := by
    intro g p q hbad
    have htr_g : ‖Matrix.trace g.1.1‖ < 2 :=
      sl2_sharp (sl2_cross g.1 p q) hbad.2.2.1 hbad.2.2.2.1 hbad.2.2.2.2
    have hg_ne : g.1 ≠ 1 := fun h1' ↦ hbad.1 (Subtype.ext h1')
    obtain ⟨lam, hL, hroot, hno_mate⟩ := hgap g.1 g.2 hg_ne htr_g
    obtain ⟨x, hx, y, hy, hbound⟩ := second_step_cell_bound hbad
    refine PeakClosedDepth.branch x y hx hy fun h hh ht hs ↦ ?_
    obtain ⟨htr_prod, hlam_all⟩ := hbound h hh ht hs
    obtain ⟨haxis_le, hmarg⟩ := hlam_all lam hL hroot
    have hh_ne : h.1 ≠ 1 := fun h1' ↦ hh (Subtype.ext h1')
    have haxis_gt := hno_mate h.1 h.2 hh_ne htr_prod hmarg
    exact (haxis_gt.not_ge haxis_le).elim
  exact ⟨h1, UPMech.Game.uniqueProds_of_peakFree (sl2Pairing Γ) h2
    (UPMech.Hierarchy.peakFree_of_depthPeakFree _ 1 h1)⟩

/-! ### Theorem 10: Explicit separation of Depth 1 from Depth 0 below `‖tr‖ = 2` -/

private lemma sqrt_761_100_bounds :
    (275 : ℝ) / 100 < Real.sqrt (761 / 100) ∧ Real.sqrt (761 / 100) < 276 / 100 := by
  constructor
  · rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 275 / 100 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 276 / 100 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma exampleLam_im_pos : 0 < exampleLam.im := by
  simp only [exampleLam]
  linarith [Real.sqrt_nonneg (761 / 100)]

private lemma exampleLam_norm_eq : ‖exampleLam‖ = exampleLam.im := by
  have hre : exampleLam.re = 0 := rfl
  have hsq : ‖exampleLam‖ ^ 2 = exampleLam.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre]; ring
  nlinarith [norm_nonneg exampleLam, exampleLam_im_pos]

private lemma exampleLam_norm_gt : (232 : ℝ) / 100 < ‖exampleLam‖ := by
  rw [exampleLam_norm_eq]
  simp only [exampleLam]
  linarith [sqrt_761_100_bounds.1]

private lemma exampleLam_add_inv : exampleLam + exampleLam⁻¹ = ⟨0, 19 / 10⟩ := by
  set y : ℝ := (19 / 10 + Real.sqrt (761 / 100)) / 2
  have hy_pos : 0 < y := by dsimp only [y]; linarith [Real.sqrt_nonneg (761 / 100)]
  have hy_sq : y ^ 2 - (19 / 10 : ℝ) * y - 1 = 0 := by
    dsimp only [y]
    have hs : Real.sqrt (761 / 100) ^ 2 = 761 / 100 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hprod : exampleLam * (⟨0, -y⁻¹⟩ : ℂ) = 1 := by
    apply Complex.ext
    · simp only [exampleLam, y, mul_re, one_re, zero_mul, zero_sub, mul_neg, neg_neg]
      exact mul_inv_cancel₀ hy_pos.ne'
    · simp [exampleLam, mul_im]
  have hinv : exampleLam⁻¹ = ⟨0, -y⁻¹⟩ := by
    apply mul_left_cancel₀ exampleLam_ne_zero
    rw [mul_inv_cancel₀ exampleLam_ne_zero, hprod]
  rw [hinv]
  apply Complex.ext
  · simp [exampleLam]
  · change y + (-y⁻¹) = 19 / 10
    have : y - y⁻¹ = 19 / 10 := by
      field_simp [hy_pos.ne']
      linarith
    linarith

private lemma axisGapGen_zpow_coe (n : ℤ) :
    (axisGapGen ^ n).1 = !![exampleLam ^ n, 0; 0, exampleLam ^ (-n)] := by
  have hnat : ∀ m : ℕ, (axisGapGen ^ m).1 = !![exampleLam ^ m, 0; 0, (exampleLam⁻¹) ^ m] := by
    intro m
    induction m with
    | zero =>
      ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ m ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, axisGapGen, pow_succ]
  cases n with
  | ofNat m =>
    simpa [zpow_neg, zpow_natCast, inv_pow] using hnat m
  | negSucc m =>
    rw [zpow_negSucc, sl2_inv_coe, hnat (m + 1)]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [zpow_negSucc, inv_pow]
    · simp
    · simp
    · change exampleLam ^ (m + 1) = exampleLam ^ (-Int.negSucc m)
      rw [Int.neg_negSucc, zpow_natCast]

private lemma axisGapGen_trace_zpow (n : ℤ) :
    Matrix.trace (axisGapGen ^ n).1 = exampleLam ^ n + exampleLam ^ (-n) := by
  rw [sl2_trace, axisGapGen_zpow_coe]
  simp

private lemma axisGapGen_trace_large {n : ℤ} (hn : 2 ≤ n.natAbs) :
    (5 : ℝ) < ‖Matrix.trace (axisGapGen ^ n).1‖ := by
  rw [axisGapGen_trace_zpow]
  set k : ℕ := n.natAbs
  have hk2 : 2 ≤ k := hn
  have hnorm_eq : ‖exampleLam ^ n + exampleLam ^ (-n)‖ =
      ‖exampleLam ^ k + (exampleLam ^ k)⁻¹‖ := by
    cases n with
    | ofNat m =>
      have : k = m := rfl
      simp [this, zpow_neg, zpow_natCast]
    | negSucc m =>
      have : k = m + 1 := rfl
      rw [add_comm]
      have h1 : exampleLam ^ (-Int.negSucc m) = exampleLam ^ (m + 1) := by
        rw [Int.neg_negSucc, zpow_natCast]
      have h2 : exampleLam ^ Int.negSucc m = (exampleLam ^ (m + 1))⁻¹ := zpow_negSucc _ _
      rw [this, h1, h2]
  rw [hnorm_eq]
  have hL : (232 : ℝ) / 100 < ‖exampleLam‖ := exampleLam_norm_gt
  have hLk_ge : ((232 : ℝ) / 100) ^ 2 ≤ ‖exampleLam‖ ^ k := by
    calc ((232 : ℝ) / 100) ^ 2 ≤ ‖exampleLam‖ ^ 2 := by nlinarith
      _ ≤ ‖exampleLam‖ ^ k := pow_le_pow_right₀ (by linarith) hk2
  have hLk_inv : (‖exampleLam‖ ^ k)⁻¹ ≤ 1 / 5 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  have hsub := norm_sub_norm_le (exampleLam ^ k) (-(exampleLam ^ k)⁻¹)
  rw [sub_neg_eq_add, norm_neg, norm_inv, norm_pow] at hsub
  nlinarith

/-- **Theorem 10 (Strict separation of Depth 1 from Depth 0 below `‖tr‖ = 2`)**: the explicit
loxodromic cyclic subgroup `axisGapExample ≤ SL(2, ℂ)` (`‖tr‖ = 1.9 < 2`) satisfies `AxisGap` and
`IsDepthPeakFree · 1` while failing `IsDepthPeakFree · 0`. -/
theorem axisGapExample_strictly_below_two :
    NoOrderTwo axisGapExample ∧ AxisGap axisGapExample ∧
      IsDepthPeakFree (sl2Pairing axisGapExample) 1 ∧
      ¬ IsDepthPeakFree (sl2Pairing axisGapExample) 0 := by
  have hmem_zpow : ∀ g ∈ axisGapExample, ∃ n : ℤ, axisGapGen ^ n = g := by
    intro g hg
    exact Subgroup.mem_closure_singleton.mp hg
  have hzpow_eq_one : ∀ n : ℤ, axisGapGen ^ n = 1 → n = 0 := by
    intro n hn
    have h00 : (axisGapGen ^ n).1 0 0 = (1 : SL2C).1 0 0 := congrArg (fun M : SL2C ↦ M.1 0 0) hn
    rw [axisGapGen_zpow_coe] at h00
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply_eq] at h00
    have hnorm := congrArg norm h00
    rw [norm_zpow, norm_one] at hnorm
    have hL1 : (1 : ℝ) < ‖exampleLam‖ := by linarith [exampleLam_norm_gt]
    by_contra hne0
    cases n with
    | ofNat m =>
      have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hne0 (by rw [h0]; rfl)
      have hgt : (1 : ℝ) < ‖exampleLam‖ ^ m := one_lt_pow₀ hL1 hm.ne'
      change ‖exampleLam‖ ^ m = 1 at hnorm
      linarith
    | negSucc m =>
      have hgt : (1 : ℝ) < ‖exampleLam‖ ^ (m + 1) := one_lt_pow₀ hL1 (Nat.succ_ne_zero m)
      have hlt : (‖exampleLam‖ ^ (m + 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      simp only [zpow_negSucc] at hnorm
      linarith
  have hno2 : NoOrderTwo axisGapExample := by
    intro ⟨g, hg⟩ hsq
    obtain ⟨n, rfl⟩ := hmem_zpow g hg
    have h2 : axisGapGen ^ (n + n) = 1 := by
      rw [zpow_add]
      exact congrArg Subtype.val hsq
    have hn0 : n = 0 := by
      have := hzpow_eq_one (n + n) h2; omega
    subst hn0
    exact Subtype.ext (zpow_zero _)
  have htr1 : Matrix.trace axisGapGen.1 = ⟨0, 19 / 10⟩ := by
    rw [sl2_trace]
    simpa [axisGapGen] using exampleLam_add_inv
  have htr1_norm : ‖Matrix.trace axisGapGen.1‖ = 19 / 10 := by
    rw [htr1]
    have hsq : ‖(⟨0, 19 / 10⟩ : ℂ)‖ ^ 2 = (19 / 10 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
    nlinarith [norm_nonneg (⟨0, 19 / 10⟩ : ℂ)]
  have htr_inv : Matrix.trace (axisGapGen⁻¹).1 = ⟨0, 19 / 10⟩ := by
    have h := axisGapGen_trace_zpow (-1)
    simp only [zpow_neg_one, neg_neg, zpow_one] at h
    rw [h, add_comm, exampleLam_add_inv]
  have htr_inv_norm : ‖Matrix.trace (axisGapGen⁻¹).1‖ = 19 / 10 := by
    rw [htr_inv, ← htr1]; exact htr1_norm
  have hgap : AxisGap axisGapExample := by
    intro g hg hne hlt
    obtain ⟨n, rfl⟩ := hmem_zpow g hg
    have hn0 : n ≠ 0 := fun h0 ↦ hne (by rw [h0, zpow_zero])
    have hn_abs : n.natAbs < 2 := by
      by_contra hge
      push Not at hge
      linarith [axisGapGen_trace_large hge]
    have hcases : n = 1 ∨ n = -1 := by
      cases n with
      | ofNat m =>
        have : m = 1 := by
          have h1 : m < 2 := hn_abs
          have h2 : m ≠ 0 := fun h0 ↦ hn0 (by rw [h0]; rfl)
          omega
        left; rw [this]; rfl
      | negSucc m =>
        have : m = 0 := by
          have h1 : m + 1 < 2 := hn_abs
          omega
        right; rw [this]; rfl
    -- Both `axisGapGen` and `axisGapGen⁻¹` have trace `1.9 i` and eigenvalue `exampleLam`.
    have htr_eq : Matrix.trace (axisGapGen ^ n).1 = ⟨0, 19 / 10⟩ := by
      rcases hcases with rfl | rfl
      · simpa using htr1
      · simpa using htr_inv
    have htr_n : ‖Matrix.trace (axisGapGen ^ n).1‖ = 19 / 10 := by
      rcases hcases with rfl | rfl
      · simpa using htr1_norm
      · simpa using htr_inv_norm
    refine ⟨exampleLam, by linarith [exampleLam_norm_gt], ?_, ?_⟩
    · rw [htr_eq, ← exampleLam_add_inv]
      linear_combination -mul_inv_cancel₀ exampleLam_ne_zero
    · intro h hh hhne hprod hmarg
      -- Trace margin holds strictly (`2 + 1.9 * √0.39 < 5.61`), so `h ≠ g` and `h ≠ g⁻¹`.
      have hmarg_holds :
          2 + ‖Matrix.trace (axisGapGen ^ n).1‖ *
              Real.sqrt (4 - ‖Matrix.trace (axisGapGen ^ n).1‖ ^ 2) <
            ‖Matrix.trace (axisGapGen ^ n).1 ^ 2 - 2‖ := by
        rw [htr_n, htr_eq]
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
        rw [hnorm_sq]
        linarith
      obtain ⟨hneq_g, hneq_gi⟩ := hmarg hmarg_holds
      obtain ⟨k, rfl⟩ := hmem_zpow h hh
      have hk0 : k ≠ 0 := fun h0 ↦ hhne (by rw [h0, zpow_zero])
      have hk_ge2 : 2 ≤ k.natAbs := by
        by_contra hlt2
        push Not at hlt2
        have hk1 : k = 1 ∨ k = -1 := by
          cases k with
          | ofNat m =>
            have : m = 1 := by
              have h1 : m < 2 := hlt2
              have h2 : m ≠ 0 := fun h0 ↦ hk0 (by rw [h0]; rfl)
              omega
            left; rw [this]; rfl
          | negSucc m =>
            have : m = 0 := by
              have h1 : m + 1 < 2 := hlt2
              omega
            right; rw [this]; rfl
        rcases hcases with rfl | rfl <;> rcases hk1 with rfl | rfl
        · exact hneq_g rfl
        · exact hneq_gi (by simp)
        · exact hneq_gi (by simp)
        · exact hneq_g rfl
      have htr_h : (5 : ℝ) < ‖Matrix.trace (axisGapGen ^ k).1‖ := axisGapGen_trace_large hk_ge2
      rw [htr_n] at hprod
      linarith
  have hdepth1 : IsDepthPeakFree (sl2Pairing axisGapExample) 1 :=
    (UPMech.AxisGap.sl2C_depthOne_of_axisGap axisGapExample hno2 hgap).1
  have hnot0 : ¬ IsDepthPeakFree (sl2Pairing axisGapExample) 0 := by
    rw [UPMech.SL2.sl2C_depthZero_iff_trace_ge_two axisGapExample hno2]
    push Not
    refine ⟨axisGapGen, Subgroup.subset_closure (Set.mem_singleton _), ?_, ?_⟩
    · intro h1
      have := hzpow_eq_one 1 (by simpa using h1)
      omega
    · rw [htr1_norm]; norm_num
  exact ⟨hno2, hgap, hdepth1, hnot0⟩

end UPMech.AxisGap
end
