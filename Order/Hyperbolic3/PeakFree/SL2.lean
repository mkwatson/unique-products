/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.PeakFree.Hierarchy

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# `SL(2, ℂ)` specialization: depth-0 trace threshold and pure-trace axis displacement

This file proves Theorems 6 and 7 of `UPMech`:

* `UPMech.SL2.sl2C_depthZero_iff_trace_ge_two` (Theorem 6): for any subgroup `Γ ≤ SL(2, ℂ)` with
  no element of order `2`, `IsDepthPeakFree (sl2Pairing Γ) 0` holds if and only if every
  nontrivial element of `Γ` satisfies `2 ≤ ‖tr(g)‖`.
* `UPMech.SL2.axisDisp_eq_diag` (Theorem 7): pure-trace identity and diagonal-scaling lower bound
  for `axisDisp g lam h`.
-/

@[expose] public section

noncomputable section

namespace UPMech.SL2

open Complex Matrix Finset UPMech UPMech.Game

/-! ### Basic `SL(2, ℂ)` matrix and determinant identities -/

/-- Determinant identity `g₀₀ g₁₁ - g₀₁ g₁₀ = 1` for `g : SL2C`. -/
lemma sl2_det (g : SL2C) : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
  have hd : g.1.det = 1 := Matrix.SpecialLinearGroup.det_coe g
  rwa [Matrix.det_fin_two] at hd

/-- Trace formula `tr(g) = g₀₀ + g₁₁` for `g : SL2C`. -/
lemma sl2_trace (g : SL2C) : Matrix.trace g.1 = g.1 0 0 + g.1 1 1 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

/-- Explicit `2 × 2` entries of `g⁻¹` in `SL(2, ℂ)`. -/
lemma sl2_inv_coe (g : SL2C) : g⁻¹.1 = !![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0] := by
  rw [Matrix.SpecialLinearGroup.coe_inv]
  exact Matrix.adjugate_fin_two g.1

/-- `sl2Act 1 v = v`. -/
@[simp]
lemma sl2Act_one (v : ℂ × ℂ) : sl2Act 1 v = v := by
  apply Prod.ext <;> simp [sl2Act]

/-- `sl2Act (g * h) v = sl2Act g (sl2Act h v)`. -/
lemma sl2Act_mul (g h : SL2C) (v : ℂ × ℂ) : sl2Act (g * h) v = sl2Act g (sl2Act h v) := by
  apply Prod.ext <;> simp [sl2Act, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `sl2Act` is `ℂ`-linear in its vector argument (scaling). -/
lemma sl2Act_smul (g : SL2C) (c : ℂ) (v : ℂ × ℂ) :
    sl2Act g (c * v.1, c * v.2) = (c * (sl2Act g v).1, c * (sl2Act g v).2) := by
  apply Prod.ext <;> simp only [sl2Act] <;> ring

/-- Antisymmetry of `sl2Wedge`. -/
lemma sl2Wedge_swap (u v : ℂ × ℂ) : sl2Wedge v u = -sl2Wedge u v := by
  simp only [sl2Wedge]; ring

/-- Bilinear scaling of `sl2Wedge`. -/
lemma sl2Wedge_smul (c d : ℂ) (u v : ℂ × ℂ) :
    sl2Wedge (c * u.1, c * u.2) (d * v.1, d * v.2) = c * d * sl2Wedge u v := by
  simp only [sl2Wedge]; ring

/-- `SL(2, ℂ)`-invariance of `sl2Wedge`. -/
lemma sl2Wedge_inv (g : SL2C) (u v : ℂ × ℂ) :
    sl2Wedge (sl2Act g u) (sl2Act g v) = sl2Wedge u v := by
  have hdet := sl2_det g
  simp only [sl2Wedge, sl2Act]
  linear_combination (u.1 * v.2 - u.2 * v.1) * hdet

/-- Cross-sum trace identity `ω(g p, q) + ω(p, g q) = tr(g) * ω(p, q)`. -/
lemma sl2_cross (g : SL2C) (p q : ℂ × ℂ) :
    sl2Wedge (sl2Act g p) q + sl2Wedge p (sl2Act g q) = Matrix.trace g.1 * sl2Wedge p q := by
  rw [sl2_trace]
  simp only [sl2Wedge, sl2Act]
  ring

/-- Conjugation invariance of the trace in `SL(2, ℂ)`. -/
lemma sl2_trace_conj (P g : SL2C) : Matrix.trace (P * g * P⁻¹).1 = Matrix.trace g.1 := by
  change Matrix.trace (P.1 * g.1 * P⁻¹.1) = Matrix.trace g.1
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
    inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

/-- Sharp parallelogram bound: two distinct complex numbers `u ≠ v` with `‖u‖, ‖v‖ ≤ ‖p‖` and
`u + v = t * p` force `‖t‖ < 2`. -/
lemma sl2_sharp {u v p t : ℂ} (hsum : u + v = t * p) (hne : u ≠ v)
    (hu : ‖u‖ ≤ ‖p‖) (hv : ‖v‖ ≤ ‖p‖) : ‖t‖ < 2 := by
  have hs := congrArg Complex.normSq hsum
  rw [Complex.normSq_add, Complex.normSq_mul] at hs
  have hd : 0 < Complex.normSq (u - v) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  rw [Complex.normSq_sub] at hd
  have h1 : Complex.normSq u ≤ Complex.normSq p := by
    rw [← Complex.sq_norm, ← Complex.sq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) hu 2
  have h2 : Complex.normSq v ≤ Complex.normSq p := by
    rw [← Complex.sq_norm, ← Complex.sq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) hv 2
  have hnt : Complex.normSq t < 4 := by
    by_contra hge
    push Not at hge
    have hmul := mul_le_mul_of_nonneg_right hge (Complex.normSq_nonneg p)
    linarith
  rw [← Complex.sq_norm] at hnt
  nlinarith [norm_nonneg t]

/-- Every complex number has a square root (elementary polar construction). -/
lemma exists_csqrt (z : ℂ) : ∃ s : ℂ, s ^ 2 = z := by
  let r := ‖z‖
  have hr : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hge : |z.re| ≤ r := Complex.abs_re_le_norm z
  have hge1 : 0 ≤ (r + z.re) / 2 := by linarith [(abs_le.mp hge).1]
  have hge2 : 0 ≤ (r - z.re) / 2 := by linarith [(abs_le.mp hge).2]
  let u := Real.sqrt ((r + z.re) / 2)
  let v := Real.sqrt ((r - z.re) / 2)
  have hu2 : u ^ 2 = (r + z.re) / 2 := Real.sq_sqrt hge1
  have hv2 : v ^ 2 = (r - z.re) / 2 := Real.sq_sqrt hge2
  have huv2 : (u * v) ^ 2 = (z.im / 2) ^ 2 := by rw [mul_pow, hu2, hv2]; nlinarith
  have hnn : 0 ≤ u * v := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  by_cases him : 0 ≤ z.im
  · refine ⟨⟨u, v⟩, Complex.ext ?_ ?_⟩
    · simp only [_root_.sq, mul_re]; linarith
    · simp only [_root_.sq, mul_im]; nlinarith
  · refine ⟨⟨u, -v⟩, Complex.ext ?_ ?_⟩
    · simp only [_root_.sq, mul_re]; linarith
    · simp only [_root_.sq, mul_im]; nlinarith

/-- Explicit diagonalization of any `g ∈ SL(2, ℂ)` with distinct eigenvalues `lam ≠ lam⁻¹`. -/
lemma sl2_diagonalize (g : SL2C) (lam : ℂ) (hlam : lam ≠ 0) (hne : lam ≠ lam⁻¹)
    (hroot : lam ^ 2 - Matrix.trace g.1 * lam + 1 = 0) :
    ∃ P : SL2C, (P * g * P⁻¹).1 = !![lam, 0; 0, lam⁻¹] := by
  set μ : ℂ := lam⁻¹
  have hdet := sl2_det g
  have htr : Matrix.trace g.1 = g.1 0 0 + g.1 1 1 := sl2_trace g
  rw [htr] at hroot
  have hmul : lam * μ = 1 := mul_inv_cancel₀ hlam
  have hsum : lam + μ = g.1 0 0 + g.1 1 1 := by
    apply mul_left_cancel₀ hlam
    linear_combination hroot + hmul
  have hrootμ : μ ^ 2 - (g.1 0 0 + g.1 1 1) * μ + 1 = 0 := by
    linear_combination μ * hsum - hmul
  have heig : ∃ e₁ e₂ : ℂ × ℂ,
      sl2Act g e₁ = (lam * e₁.1, lam * e₁.2) ∧
      sl2Act g e₂ = (μ * e₂.1, μ * e₂.2) ∧
      sl2Wedge e₁ e₂ ≠ 0 := by
    by_cases h01 : g.1 0 1 ≠ 0
    · refine ⟨(g.1 0 1, lam - g.1 0 0), (g.1 0 1, μ - g.1 0 0), ?_, ?_, ?_⟩
      · apply Prod.ext <;> dsimp only [sl2Act]
        · ring
        · linear_combination -hdet - hroot
      · apply Prod.ext <;> dsimp only [sl2Act]
        · ring
        · linear_combination -hdet - hrootμ
      · dsimp only [sl2Wedge]
        have : g.1 0 1 * (μ - g.1 0 0) - (lam - g.1 0 0) * g.1 0 1 = g.1 0 1 * (μ - lam) := by
          ring
        rw [this]
        exact mul_ne_zero h01 (sub_ne_zero.mpr hne.symm)
    · push Not at h01
      by_cases h10 : g.1 1 0 ≠ 0
      · have hdiag_det : g.1 0 0 * g.1 1 1 = 1 := by
          rw [h01, zero_mul, sub_zero] at hdet; exact hdet
        refine ⟨(lam - g.1 1 1, g.1 1 0), (μ - g.1 1 1, g.1 1 0), ?_, ?_, ?_⟩
        · apply Prod.ext <;> dsimp only [sl2Act]
          · rw [h01]; linear_combination -hdiag_det - hroot
          · ring
        · apply Prod.ext <;> dsimp only [sl2Act]
          · rw [h01]; linear_combination -hdiag_det - hrootμ
          · ring
        · dsimp only [sl2Wedge]
          have : (lam - g.1 1 1) * g.1 1 0 - g.1 1 0 * (μ - g.1 1 1) = (lam - μ) * g.1 1 0 := by
            ring
          rw [this]
          exact mul_ne_zero (sub_ne_zero.mpr hne) h10
      · push Not at h10
        have hdiag_det : g.1 0 0 * g.1 1 1 = 1 := by
          rw [h01, zero_mul, sub_zero] at hdet; exact hdet
        have hfac : (g.1 0 0 - lam) * (g.1 0 0 - μ) = 0 := by
          linear_combination g.1 0 0 * (hsum.symm) + hmul - hdiag_det
        rcases mul_eq_zero.mp hfac with h1 | h2
        · have hg00 : g.1 0 0 = lam := sub_eq_zero.mp h1
          have hg11 : g.1 1 1 = μ := by linear_combination -hsum - hg00
          refine ⟨(1, 0), (0, 1), ?_, ?_, ?_⟩
          · apply Prod.ext <;> simp [sl2Act, hg00, h10]
          · apply Prod.ext <;> simp [sl2Act, h01, hg11]
          · simp [sl2Wedge]
        · have hg00 : g.1 0 0 = μ := sub_eq_zero.mp h2
          have hg11 : g.1 1 1 = lam := by linear_combination -hsum - hg00
          refine ⟨(0, 1), (1, 0), ?_, ?_, ?_⟩
          · apply Prod.ext <;> simp [sl2Act, h01, hg11]
          · apply Prod.ext <;> simp [sl2Act, hg00, h10]
          · simp [sl2Wedge]
  obtain ⟨e₁, e₂, he₁, he₂, hdw⟩ := heig
  set d : ℂ := sl2Wedge e₁ e₂
  let Q : SL2C := ⟨!![e₁.1, e₂.1 / d; e₁.2, e₂.2 / d], by
    rw [Matrix.det_fin_two]
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have : e₁.1 * (e₂.2 / d) - e₂.1 / d * e₁.2 = d / d := by
      dsimp only [d, sl2Wedge]; ring
    rw [this, div_self hdw]⟩
  refine ⟨Q⁻¹, ?_⟩
  rw [inv_inv]
  have hQmul : g.1 * Q.1 = Q.1 * !![lam, 0; 0, μ] := by
    have he₁1 : g.1 0 0 * e₁.1 + g.1 0 1 * e₁.2 = lam * e₁.1 := congrArg Prod.fst he₁
    have he₁2 : g.1 1 0 * e₁.1 + g.1 1 1 * e₁.2 = lam * e₁.2 := congrArg Prod.snd he₁
    have he₂1 : g.1 0 0 * e₂.1 + g.1 0 1 * e₂.2 = μ * e₂.1 := congrArg Prod.fst he₂
    have he₂2 : g.1 1 0 * e₂.1 + g.1 1 1 * e₂.2 = μ * e₂.2 := congrArg Prod.snd he₂
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination he₁1
    · linear_combination he₂1 / d
    · linear_combination he₁2
    · linear_combination he₂2 / d
  calc
    (Q⁻¹ * g * Q).1 = Q⁻¹.1 * (g.1 * Q.1) := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    _ = Q⁻¹.1 * (Q.1 * !![lam, 0; 0, μ]) := by rw [hQmul]
    _ = (Q⁻¹ * Q).1 * !![lam, 0; 0, μ] := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    _ = !![lam, 0; 0, μ] := by
      rw [inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

/-- Every `g ∈ SL(2, ℂ)` with `‖tr(g)‖ < 2` admits distinct eigenvalues `lam ≠ lam⁻¹` and a
diagonalizer `P ∈ SL(2, ℂ)` with `P * g * P⁻¹ = diag(lam, lam⁻¹)`. -/
lemma sl2_exists_diag_of_trace_lt_two (g : SL2C) (htr : ‖Matrix.trace g.1‖ < 2) :
    ∃ lam : ℂ, ∃ P : SL2C, lam ≠ 0 ∧ lam ≠ lam⁻¹ ∧
      lam ^ 2 - Matrix.trace g.1 * lam + 1 = 0 ∧
      (P * g * P⁻¹).1 = !![lam, 0; 0, lam⁻¹] := by
  set t : ℂ := Matrix.trace g.1
  obtain ⟨s, hs⟩ := exists_csqrt (t ^ 2 - 4)
  have hsne : s ≠ 0 := by
    intro hs0
    rw [hs0, zero_pow (by norm_num)] at hs
    have ht2 : t ^ 2 = 4 := by linear_combination -hs
    have hn : ‖t‖ ^ 2 = 4 := by
      have := congrArg norm ht2
      rw [norm_pow] at this
      simpa using this
    nlinarith [norm_nonneg t]
  let lam : ℂ := (t + s) / 2
  have hroot : lam ^ 2 - t * lam + 1 = 0 := by
    dsimp only [lam]; linear_combination hs / 4
  have hlam : lam ≠ 0 := by
    intro h0
    rw [h0] at hroot
    norm_num at hroot
  have hne : lam ≠ lam⁻¹ := by
    intro heq
    have hsq : lam ^ 2 = 1 := by
      calc lam ^ 2 = lam * lam := sq lam
        _ = lam * lam⁻¹ := by rw [← heq]
        _ = 1 := mul_inv_cancel₀ hlam
    have hmul : lam * (t - 2 * lam) = 0 := by linear_combination -hroot - hsq
    have h2 : t = 2 * lam := by
      rcases mul_eq_zero.mp hmul with h | h
      · exact (hlam h).elim
      · linear_combination h
    have hs0 : s = 0 := by
      dsimp only [lam] at h2
      linear_combination -h2
    exact hsne hs0
  obtain ⟨P, hP⟩ := sl2_diagonalize g lam hlam hne hroot
  exact ⟨lam, P, hlam, hne, hroot, hP⟩

/-! ### Theorem 6: Depth-0 trace characterization in `SL(2, ℂ)` -/

/-- For any `g ∈ SL(2, ℂ)` with `‖tr(g)‖ < 2`, there exist vectors `p, q : ℂ × ℂ` forming a strict
bad triple for `g`: `ω(p, q) ≠ 0`, `ω(g p, q) ≠ ω(p, g q)`, and both cross-ratios have modulus
strictly less than `1`. -/
lemma exists_strict_bad_vectors (g : SL2C) (htr : ‖Matrix.trace g.1‖ < 2) :
    ∃ p q : ℂ × ℂ, sl2Wedge p q ≠ 0 ∧
      sl2Wedge (sl2Act g p) q ≠ sl2Wedge p (sl2Act g q) ∧
      ‖sl2Wedge (sl2Act g p) q‖ < ‖sl2Wedge p q‖ ∧
      ‖sl2Wedge p (sl2Act g q)‖ < ‖sl2Wedge p q‖ := by
  obtain ⟨lam, P, hlam, hne, hroot, hP⟩ := sl2_exists_diag_of_trace_lt_two g htr
  set t : ℂ := Matrix.trace g.1
  set μ : ℂ := lam⁻¹
  have hsum : lam + μ = t := by
    apply mul_left_cancel₀ hlam
    linear_combination hroot + mul_inv_cancel₀ hlam
  -- Choose `δ > 0` small enough that `a₁ = t/2 + δ`, `a₂ = t/2 - δ` satisfy `‖a₁‖, ‖a₂‖ < 1`
  -- and `a₁ ≠ μ`.
  set r : ℝ := (1 - ‖t / 2‖) / 2
  have hrpos : 0 < r := by
    have ht2 : ‖t / 2‖ < 1 := by
      rw [norm_div, Complex.norm_ofNat]; linarith
    dsimp only [r]; linarith
  let δ : ℝ := if t / 2 + (r : ℂ) = μ then r / 2 else r
  have hδpos : 0 < δ := by
    dsimp only [δ]; split_ifs <;> linarith
  have hr_eq : r = (1 - ‖t / 2‖) / 2 := rfl
  have hδlt : δ < 1 - ‖t / 2‖ := by
    dsimp only [δ]; split_ifs <;> linarith [hr_eq, hrpos]
  have ha1_ne_μ : t / 2 + (δ : ℂ) ≠ μ := by
    dsimp only [δ]
    split_ifs with heq
    · intro h2
      have hsub : ((r / 2 : ℝ) : ℂ) = (r : ℂ) := by linear_combination h2 - heq
      have hre := congrArg Complex.re hsub
      simp at hre
      linarith
    · exact heq
  set a₁ : ℂ := t / 2 + (δ : ℂ)
  set a₂ : ℂ := t / 2 - (δ : ℂ)
  have ha1_lt : ‖a₁‖ < 1 := by
    calc ‖a₁‖ ≤ ‖t / 2‖ + ‖(δ : ℂ)‖ := norm_add_le _ _
      _ = ‖t / 2‖ + δ := by rw [Complex.norm_real, Real.norm_of_nonneg hδpos.le]
      _ < 1 := by linarith
  have ha2_lt : ‖a₂‖ < 1 := by
    calc ‖a₂‖ ≤ ‖t / 2‖ + ‖(δ : ℂ)‖ := norm_sub_le _ _
      _ = ‖t / 2‖ + δ := by rw [Complex.norm_real, Real.norm_of_nonneg hδpos.le]
      _ < 1 := by linarith
  have ha_ne : a₁ ≠ a₂ := by
    intro heq
    have h0 : (δ : ℂ) = 0 := by linear_combination (heq : t / 2 + (δ : ℂ) = t / 2 - (δ : ℂ)) / 2
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  set z : ℂ := (lam - a₁) / (μ - a₁)
  have hμa : μ - a₁ ≠ 0 := sub_ne_zero.mpr ha1_ne_μ.symm
  let p' : ℂ × ℂ := (1, z)
  let q' : ℂ × ℂ := (1, 1)
  have hw0 : sl2Wedge p' q' = (μ - lam) / (μ - a₁) := by
    simp only [p', q', sl2Wedge, z]
    field_simp [hμa]
    ring
  have hw0_ne : sl2Wedge p' q' ≠ 0 := by
    rw [hw0]
    exact div_ne_zero (sub_ne_zero.mpr hne.symm) hμa
  let Dg : SL2C := P * g * P⁻¹
  have hDg_p : sl2Act Dg p' = (lam, μ * z) := by
    apply Prod.ext <;> simp [Dg, sl2Act, p', hP]
  have hDg_q : sl2Act Dg q' = (lam, μ) := by
    apply Prod.ext <;> simp [Dg, sl2Act, q', hP]
  have hw1 : sl2Wedge (sl2Act Dg p') q' = a₁ * sl2Wedge p' q' := by
    rw [hDg_p, hw0]
    simp only [q', sl2Wedge, z]
    field_simp [hμa]
    ring
  have hw2 : sl2Wedge p' (sl2Act Dg q') = a₂ * sl2Wedge p' q' := by
    rw [hDg_q, hw0]
    simp only [p', sl2Wedge, z]
    field_simp [hμa]
    have ha12 : a₁ + a₂ = lam + μ := by
      dsimp only [a₁, a₂]; linear_combination -hsum
    linear_combination (lam - μ) * ha12
  -- Pull back `(p', q')` by `P⁻¹`.
  refine ⟨sl2Act P⁻¹ p', sl2Act P⁻¹ q', ?_, ?_, ?_, ?_⟩
  · rwa [sl2Wedge_inv]
  · have h1 : sl2Wedge (sl2Act g (sl2Act P⁻¹ p')) (sl2Act P⁻¹ q') =
        sl2Wedge (sl2Act Dg p') q' := by
      rw [← sl2Wedge_inv P, ← sl2Act_mul, ← sl2Act_mul, ← sl2Act_mul, mul_inv_cancel, sl2Act_one]
    have h2 : sl2Wedge (sl2Act P⁻¹ p') (sl2Act g (sl2Act P⁻¹ q')) =
        sl2Wedge p' (sl2Act Dg q') := by
      rw [← sl2Wedge_inv P, ← sl2Act_mul, ← sl2Act_mul, ← sl2Act_mul, mul_inv_cancel, sl2Act_one]
    rw [h1, h2, hw1, hw2]
    intro heq
    exact ha_ne (mul_right_cancel₀ hw0_ne heq)
  · have h1 : sl2Wedge (sl2Act g (sl2Act P⁻¹ p')) (sl2Act P⁻¹ q') =
        a₁ * sl2Wedge p' q' := by
      rw [← sl2Wedge_inv P, ← sl2Act_mul, ← sl2Act_mul, ← sl2Act_mul, mul_inv_cancel, sl2Act_one]
      exact hw1
    rw [h1, sl2Wedge_inv, norm_mul]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hw0_ne) ha1_lt
  · have h2 : sl2Wedge (sl2Act P⁻¹ p') (sl2Act g (sl2Act P⁻¹ q')) =
        a₂ * sl2Wedge p' q' := by
      rw [← sl2Wedge_inv P, ← sl2Act_mul, ← sl2Act_mul, ← sl2Act_mul, mul_inv_cancel, sl2Act_one]
      exact hw2
    rw [h2, sl2Wedge_inv, norm_mul]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hw0_ne) ha2_lt

/-- **Theorem 6 (Depth-0 trace characterization)**: for any subgroup `Γ ≤ SL(2, ℂ)` with no
element of order `2`, `IsDepthPeakFree (sl2Pairing Γ) 0` holds if and only if every nontrivial
element of `Γ` has `‖tr(g)‖ ≥ 2`. -/
theorem sl2C_depthZero_iff_trace_ge_two (Γ : Subgroup SL2C) (_h2 : NoOrderTwo Γ) :
    IsDepthPeakFree (sl2Pairing Γ) 0 ↔
      ∀ g ∈ Γ, g ≠ 1 → (2 : ℝ) ≤ ‖Matrix.trace g.1‖ := by
  rw [isDepthPeakFree_zero_iff_no_badTriple]
  constructor
  · intro hno g hg hne
    by_contra hlt
    push Not at hlt
    obtain ⟨p, q, hnz, hcross, hl, hr⟩ := exists_strict_bad_vectors g hlt
    exact hno ⟨g, hg⟩ p q ⟨fun heq ↦ hne (congrArg Subtype.val heq), hnz, hcross, hl.le, hr.le⟩
  · intro hge ⟨g, hg⟩ p q hbad
    have hne : g ≠ 1 := fun h1 ↦ hbad.1 (Subtype.ext h1)
    have hlt : ‖Matrix.trace g.1‖ < 2 :=
      sl2_sharp (sl2_cross g p q) hbad.2.2.1 hbad.2.2.2.1 hbad.2.2.2.2
    exact (hge g hg hne).not_gt hlt

/-! ### Theorem 7: Pure-trace axis-displacement identity and scaling lower bound -/

/-- **Theorem 7 (Pure-trace axis-displacement identity and diagonal-scaling lower bound)**:
if `P * g * P⁻¹ = diag(λ, λ⁻¹)` (`λ ≠ λ⁻¹`) and `M = P * h * P⁻¹`, then `axisDisp g λ h` equals
`‖M 0 0‖² + ‖M 1 1‖² + 2 ‖M 0 1 * M 1 0‖` and lower-bounds `‖D_α M D_α⁻¹‖_F²` for every `α > 0`. -/
theorem axisDisp_eq_diag (g h P : SL2C) (lam : ℂ) (hlam : lam ≠ 0) (hne : lam ≠ lam⁻¹)
    (hdiag : (P * g * P⁻¹).1 = !![lam, 0; 0, lam⁻¹]) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := (P * h * P⁻¹).1
    axisDisp g lam h = ‖M 0 0‖ ^ 2 + ‖M 1 1‖ ^ 2 + 2 * ‖M 0 1 * M 1 0‖ ∧
      ∀ α : ℝ, 0 < α → axisDisp g lam h ≤ sl2FrobSq (scaleMat2 α M) := by
  intro M
  set D : SL2C := P * g * P⁻¹
  set H : SL2C := P * h * P⁻¹
  have hM : H.1 = M := rfl
  have hdetM : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := sl2_det H
  have htr_g : Matrix.trace g.1 = lam + lam⁻¹ := by
    rw [← sl2_trace_conj P g, sl2_trace]
    change D.1 0 0 + D.1 1 1 = lam + lam⁻¹
    rw [hdiag]
    simp
  have htr_h : Matrix.trace h.1 = M 0 0 + M 1 1 := by
    rw [← sl2_trace_conj P h, sl2_trace]
  have htr_gh : Matrix.trace (g * h).1 = lam * M 0 0 + lam⁻¹ * M 1 1 := by
    have hconj : P * (g * h) * P⁻¹ = D * H := by dsimp only [D, H]; group
    rw [← sl2_trace_conj P (g * h), hconj, sl2_trace]
    change (D.1 * H.1) 0 0 + (D.1 * H.1) 1 1 = lam * M 0 0 + lam⁻¹ * M 1 1
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, hdiag, hM]
    simp
  have htr_comm : Matrix.trace (g * h * g⁻¹ * h⁻¹).1 - 2 =
      -(lam - lam⁻¹) ^ 2 * (M 0 1 * M 1 0) := by
    have hconj : P * (g * h * g⁻¹ * h⁻¹) * P⁻¹ = D * H * D⁻¹ * H⁻¹ := by dsimp only [D, H]; group
    rw [← sl2_trace_conj P (g * h * g⁻¹ * h⁻¹), hconj, sl2_trace]
    have hDinv : D⁻¹.1 = !![lam⁻¹, 0; 0, lam] := by
      rw [sl2_inv_coe, hdiag]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have hHinv : H⁻¹.1 = !![M 1 1, -M 0 1; -M 1 0, M 0 0] := sl2_inv_coe H
    change (D.1 * H.1 * D⁻¹.1 * H⁻¹.1) 0 0 + (D.1 * H.1 * D⁻¹.1 * H⁻¹.1) 1 1 - 2 = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hdiag, hM, hDinv, hHinv,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hlm : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam
    linear_combination 2 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) * hlm + 2 * hdetM
  have hden_eq : Matrix.trace g.1 ^ 2 - 4 = (lam - lam⁻¹) ^ 2 := by
    rw [htr_g]
    linear_combination 4 * mul_inv_cancel₀ hlam
  have h1 : Matrix.trace (g * h).1 - lam⁻¹ * Matrix.trace h.1 = (lam - lam⁻¹) * M 0 0 := by
    rw [htr_gh, htr_h]; ring
  have h2 : lam * Matrix.trace h.1 - Matrix.trace (g * h).1 = (lam - lam⁻¹) * M 1 1 := by
    rw [htr_gh, htr_h]; ring
  have hΔ : ‖lam - lam⁻¹‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hΔ2 : ‖lam - lam⁻¹‖ ^ 2 ≠ 0 := pow_ne_zero 2 hΔ
  have haxis : axisDisp g lam h = ‖M 0 0‖ ^ 2 + ‖M 1 1‖ ^ 2 + 2 * ‖M 0 1 * M 1 0‖ := by
    unfold axisDisp
    rw [h1, h2, htr_comm, hden_eq, norm_mul, norm_mul, norm_mul, norm_neg, norm_pow,
      mul_pow, mul_pow]
    have hnum : ‖lam - lam⁻¹‖ ^ 2 * ‖M 0 0‖ ^ 2 + ‖lam - lam⁻¹‖ ^ 2 * ‖M 1 1‖ ^ 2 +
        2 * (‖lam - lam⁻¹‖ ^ 2 * ‖M 0 1 * M 1 0‖) =
        ‖lam - lam⁻¹‖ ^ 2 * (‖M 0 0‖ ^ 2 + ‖M 1 1‖ ^ 2 + 2 * ‖M 0 1 * M 1 0‖) := by ring
    rw [hnum, mul_div_cancel_left₀ _ hΔ2]
  refine ⟨haxis, fun α hα ↦ ?_⟩
  rw [haxis]
  unfold sl2FrobSq scaleMat2
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg α),
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg α))]
  have ha2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα.ne'
  have hprod : (α ^ 2 * ‖M 0 1‖) * ((α ^ 2)⁻¹ * ‖M 1 0‖) = ‖M 0 1‖ * ‖M 1 0‖ := by
    field_simp [ha2]
  have hamgm : 2 * (‖M 0 1‖ * ‖M 1 0‖) ≤ (α ^ 2 * ‖M 0 1‖) ^ 2 + ((α ^ 2)⁻¹ * ‖M 1 0‖) ^ 2 := by
    nlinarith [sq_nonneg (α ^ 2 * ‖M 0 1‖ - (α ^ 2)⁻¹ * ‖M 1 0‖), hprod]
  linarith

end UPMech.SL2
end
