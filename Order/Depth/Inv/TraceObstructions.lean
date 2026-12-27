/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Depth.Inv.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# General pure-trace depth obstructions in `SL(2, ℂ)`: Theorems 13 and 14

This file proves the two general trace obstructions in `SL(2, ℂ)`:

* Theorem 13 (`not_depthPeakFree_of_pow_trace_lt_two`): if `g ∈ Γ \ {1}` satisfies
  `‖tr(g^j)‖ < 2` for all `1 ≤ j ≤ k + 1`, then `¬ IsDepthPeakFree (sl2Pairing Γ) k` and
  `(k : ℕ∞) < sl2PairingDepth Γ`.
* Theorem 14 (`not_depthOne_of_two_elem_trace`): if `g, h ∈ Γ \ {1}` satisfy `‖tr g‖ < 2`,
  `‖tr(g * h)‖ < 2`, `‖tr(g⁻¹ * h)‖ < 2`, and `∃ s, s^2 = tr([g, h]) - 2 ∧ ‖tr h + s‖ < 2`,
  then `¬ IsDepthPeakFree (sl2Pairing Γ) 1` and `(1 : ℕ∞) < sl2PairingDepth Γ`.
-/

@[expose] public section

noncomputable section

namespace DepthInv.TraceObstructions

open Complex Matrix Finset UPMech UPMech.Game UPMech.SL2 DepthInv DepthInv.Basic

/-! ### Shared diagonalization and perturbation helpers -/

/-- Matrix entries of integer powers of a diagonal matrix `D = diag(lam, lam⁻¹)` in `SL(2, ℂ)`. -/
lemma diag_zpow_coe {D : SL2C} {lam : ℂ} (hD : D.1 = !![lam, 0; 0, lam⁻¹]) (n : ℤ) :
    (D ^ n).1 = !![lam ^ n, 0; 0, lam ^ (-n)] := by
  have hnat : ∀ m : ℕ, (D ^ m).1 = !![lam ^ m, 0; 0, (lam⁻¹) ^ m] := by
    intro m
    induction m with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ m ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, hD]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
  cases n with
  | ofNat m => simpa [zpow_neg, zpow_natCast, inv_pow] using hnat m
  | negSucc m =>
    rw [zpow_negSucc, sl2_inv_coe, hnat (m + 1)]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [zpow_negSucc, inv_pow]
    · simp
    · simp
    · change lam ^ (m + 1) = lam ^ (-Int.negSucc m)
      rw [Int.neg_negSucc, zpow_natCast]

/-- Trace of `g ^ n` in terms of its eigenvalues `lam, lam⁻¹`. -/
lemma sl2_trace_zpow_of_diag {g P : SL2C} {lam : ℂ}
    (hP : (P * g * P⁻¹).1 = !![lam, 0; 0, lam⁻¹]) (n : ℤ) :
    Matrix.trace (g ^ n).1 = lam ^ n + lam ^ (-n) := by
  have hconj : P * g ^ n * P⁻¹ = (P * g * P⁻¹) ^ n := by
    rw [conj_zpow]
  rw [← sl2_trace_conj P (g ^ n), hconj, sl2_trace, diag_zpow_coe hP]
  simp

/-- Trace of `g⁻¹` equals trace of `g` in `SL(2, ℂ)`. -/
lemma sl2_trace_inv (g : SL2C) : Matrix.trace (g⁻¹).1 = Matrix.trace g.1 := by
  rw [sl2_trace, sl2_trace, sl2_inv_coe]
  simp [add_comm]

/-- Pulling back `sl2Wedge (sl2Act x p) (sl2Act y q)` through conjugation by `P`. -/
lemma sl2Wedge_conj_pullback (P x y : SL2C) (p' q' : ℂ × ℂ) :
    sl2Wedge (sl2Act x (sl2Act P⁻¹ p')) (sl2Act y (sl2Act P⁻¹ q')) =
      sl2Wedge p' (sl2Act (P * (x⁻¹ * y) * P⁻¹) q') := by
  calc
    sl2Wedge (sl2Act x (sl2Act P⁻¹ p')) (sl2Act y (sl2Act P⁻¹ q'))
        = sl2Wedge (sl2Act P (sl2Act x (sl2Act P⁻¹ p')))
            (sl2Act P (sl2Act y (sl2Act P⁻¹ q'))) := (sl2Wedge_inv P _ _).symm
    _ = sl2Wedge (sl2Act (P * x * P⁻¹) p') (sl2Act (P * y * P⁻¹) q') := by
      simp only [← sl2Act_mul, mul_assoc]
    _ = sl2Wedge (sl2Act (P * x * P⁻¹)⁻¹ (sl2Act (P * x * P⁻¹) p'))
          (sl2Act (P * x * P⁻¹)⁻¹ (sl2Act (P * y * P⁻¹) q')) :=
      (sl2Wedge_inv (P * x * P⁻¹)⁻¹ _ _).symm
    _ = sl2Wedge p' (sl2Act (P * (x⁻¹ * y) * P⁻¹) q') := by
      rw [← sl2Act_mul, inv_mul_cancel, sl2Act_one, ← sl2Act_mul]
      congr 2
      group

/-! ### Theorem 13: Single-element multi-step trace obstruction -/

/-- Constant-mate refutation of `PeakClosedDepth` whenever all powers `g^n` (`|n| ≤ m`) stay
within `‖ω(p, q)‖`. -/
private lemma not_peakClosedDepth_of_pow_bound {Γ : Subgroup SL2C} [DecidableEq Γ]
    {g₀ : Γ} (hg₀ : g₀ ≠ 1) {p q : ℂ × ℂ} {m : ℕ}
    (hbound : ∀ n : ℤ, n.natAbs ≤ m → ‖sl2Wedge p (sl2Act (g₀.1 ^ n) q)‖ ≤ ‖sl2Wedge p q‖) :
    ∀ {k r : ℕ} {S T : Finset Γ},
      r + k ≤ m →
      (∀ s ∈ S, ∃ i : ℕ, i ≤ r ∧ s = g₀ ^ i) →
      (∀ t ∈ T, ∃ j : ℕ, j ≤ r ∧ t = g₀ ^ j) →
      ¬ PeakClosedDepth (sl2Pairing Γ) p q k S T := by
  intro k r S T hr hS hT hclosed
  induction hclosed generalizing r with
  | prune x y hx hy hgt =>
    obtain ⟨i, hi, rfl⟩ := hS x hx
    obtain ⟨j, hj, rfl⟩ := hT y hy
    have hpow : (g₀ ^ i)⁻¹ * g₀ ^ j = g₀ ^ ((j : ℤ) - (i : ℤ)) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add]
      congr 1; omega
    have hval : sl2Wedge (sl2Act (g₀ ^ i).1 p) (sl2Act (g₀ ^ j).1 q) =
        sl2Wedge p (sl2Act (g₀.1 ^ ((j : ℤ) - (i : ℤ))) q) := by
      have h1 := ω_shift (sl2Pairing Γ) (g₀ ^ i) (g₀ ^ j) p q
      change sl2Wedge (sl2Act (g₀ ^ i).1 p) (sl2Act (g₀ ^ j).1 q) =
        sl2Wedge p (sl2Act ((g₀ ^ i)⁻¹ * g₀ ^ j).1 q) at h1
      rw [h1, hpow]
      simp
    have hle : ((j : ℤ) - (i : ℤ)).natAbs ≤ m := by omega
    have hnorm := hbound ((j : ℤ) - (i : ℤ)) hle
    change ‖sl2Wedge p q‖ < ‖sl2Wedge (sl2Act (g₀ ^ i).1 p) (sl2Act (g₀ ^ j).1 q)‖ at hgt
    rw [hval] at hgt
    exact hgt.not_ge hnorm
  | @branch n S T x y hx hy _ ih =>
    obtain ⟨ix, hix, rfl⟩ := hS x hx
    obtain ⟨iy, hiy, rfl⟩ := hT y hy
    have hS' : ∀ s ∈ insert (g₀ * g₀ ^ ix) S, ∃ i : ℕ, i ≤ r + 1 ∧ s = g₀ ^ i := by
      intro s hs
      rcases mem_insert.mp hs with rfl | hs'
      · exact ⟨ix + 1, by omega, by rw [pow_succ']⟩
      · obtain ⟨i, hi, rfl⟩ := hS s hs'
        exact ⟨i, by omega, rfl⟩
    have hT' : ∀ t ∈ insert (g₀ * g₀ ^ iy) T, ∃ j : ℕ, j ≤ r + 1 ∧ t = g₀ ^ j := by
      intro t ht
      rcases mem_insert.mp ht with rfl | ht'
      · exact ⟨iy + 1, by omega, by rw [pow_succ']⟩
      · obtain ⟨j, hj, rfl⟩ := hT t ht'
        exact ⟨j, by omega, rfl⟩
    have hcell : ∀ a b : Γ, (∃ i ≤ r + 1, a = g₀ ^ i) → (∃ j ≤ r + 1, b = g₀ ^ j) →
        ‖sl2Wedge (sl2Act a.1 p) (sl2Act b.1 q)‖ ≤ ‖sl2Wedge p q‖ := by
      rintro a b ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
      have hpow : (g₀ ^ i)⁻¹ * g₀ ^ j = g₀ ^ ((j : ℤ) - (i : ℤ)) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add]
        congr 1; omega
      have h1 := ω_shift (sl2Pairing Γ) (g₀ ^ i) (g₀ ^ j) p q
      change sl2Wedge (sl2Act (g₀ ^ i).1 p) (sl2Act (g₀ ^ j).1 q) =
        sl2Wedge p (sl2Act ((g₀ ^ i)⁻¹ * g₀ ^ j).1 q) at h1
      rw [h1, hpow]
      simp only [Subgroup.coe_zpow]
      exact hbound ((j : ℤ) - (i : ℤ)) (by omega)
    exact ih g₀ hg₀
      (fun t ht ↦ hcell (g₀ * g₀ ^ ix) t ⟨ix + 1, by omega, by rw [pow_succ']⟩
        (hT' t (mem_insert_of_mem ht)))
      (fun s hs ↦ hcell s (g₀ * g₀ ^ iy) (hS' s (mem_insert_of_mem hs))
        ⟨iy + 1, by omega, by rw [pow_succ']⟩)
      (by omega) hS' hT'

/-- **Theorem 13 (General single-element multi-step trace obstruction)**: if `Γ ≤ SL(2, ℂ)`
contains a nontrivial element `g` whose first `k + 1` powers all satisfy `‖tr(g^j)‖ < 2`, then
`Γ` fails depth-`k` peak-freeness for `sl2Pairing Γ` and `(k : ℕ∞) < sl2PairingDepth Γ`. -/
theorem not_depthPeakFree_of_pow_trace_lt_two (Γ : Subgroup SL2C) (k : ℕ)
    {g : SL2C} (hmem : g ∈ Γ) (hg : g ≠ 1)
    (htr : ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → ‖Matrix.trace (g ^ j).1‖ < 2) :
    ¬ IsDepthPeakFree (sl2Pairing Γ) k ∧ (k : ℕ∞) < sl2PairingDepth Γ := by
  have hnot : ¬ IsDepthPeakFree (sl2Pairing Γ) k := by
    let _ : DecidableEq Γ := Classical.decEq Γ
    intro hpf
    obtain ⟨lam, P, hlam, hne, _, hP⟩ :=
      sl2_exists_diag_of_trace_lt_two g (by simpa using htr 1 le_rfl (by omega))
    set D : SL2C := P * g * P⁻¹
    have htr_zpow : ∀ n : ℤ, 1 ≤ n.natAbs → n.natAbs ≤ k + 1 →
        ‖Matrix.trace (g ^ n).1‖ < 2 := by
      intro n hn1 hnk
      have hsame : Matrix.trace (g ^ n).1 = Matrix.trace (g ^ n.natAbs).1 := by
        cases n with
        | ofNat m => simp [zpow_natCast]
        | negSucc m =>
          rw [zpow_negSucc, sl2_trace_inv]
          rfl
      rw [hsame]
      exact htr n.natAbs hn1 hnk
    -- Choose a small real `δ ∈ (0, 1/2)` beating all `2 * (k + 1)` nonzero exponents in
    -- `[-(k + 1), k + 1]`.
    let exps : Finset ℤ := (Finset.Icc (-(k + 1 : ℤ)) (k + 1 : ℤ)).erase 0
    have hexps_mem : ∀ n : ℤ, n ∈ exps ↔ 1 ≤ n.natAbs ∧ n.natAbs ≤ k + 1 := by
      intro n
      simp only [exps, mem_erase, mem_Icc]
      omega
    have hexps_ne : exps.Nonempty := ⟨1, (hexps_mem 1).mpr ⟨by norm_num, by omega⟩⟩
    let gap (n : ℤ) : ℝ := (2 - ‖Matrix.trace (g ^ n).1‖) / (2 * (1 + ‖lam ^ n‖))
    have hgap_pos : ∀ n ∈ exps, 0 < gap n := by
      intro n hn
      obtain ⟨h1, h2⟩ := (hexps_mem n).mp hn
      have hlt := htr_zpow n h1 h2
      have hden : 0 < 2 * (1 + ‖lam ^ n‖) := by positivity
      exact div_pos (by linarith) hden
    obtain ⟨n₀, hn₀, hmin⟩ := Finset.exists_min_image exps gap hexps_ne
    let δ : ℝ := min (1 / 2) (gap n₀)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (hgap_pos n₀ hn₀)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le_gap : ∀ n ∈ exps, δ ≤ gap n := fun n hn ↦ (min_le_right _ _).trans (hmin n hn)
    let p' : ℂ × ℂ := (1, 1)
    let q' : ℂ × ℂ := (-1 + (δ : ℂ), 1)
    let p : ℂ × ℂ := sl2Act P⁻¹ p'
    let q : ℂ × ℂ := sl2Act P⁻¹ q'
    have hw_zpow : ∀ n : ℤ,
        sl2Wedge p (sl2Act (g ^ n) q) = Matrix.trace (g ^ n).1 - (δ : ℂ) * lam ^ n := by
      intro n
      have h1 := sl2Wedge_conj_pullback P 1 (g ^ n) p' q'
      rw [sl2Act_one, inv_one, one_mul, ← conj_zpow] at h1
      rw [h1, show P * g * P⁻¹ = D from rfl, sl2_trace_zpow_of_diag hP n]
      simp only [sl2Act, sl2Wedge, p', q', diag_zpow_coe hP n, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hw0 : sl2Wedge p q = ((2 - δ : ℝ) : ℂ) := by
      have h := hw_zpow 0
      simp only [zpow_zero, sl2Act_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one,
        Fintype.card_fin, Nat.cast_ofNat, mul_one] at h
      rw [h]
      push_cast
      ring
    have hnorm0 : ‖sl2Wedge p q‖ = 2 - δ := by
      rw [hw0, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hbound : ∀ n : ℤ, n.natAbs ≤ k + 1 →
        ‖sl2Wedge p (sl2Act (g ^ n) q)‖ ≤ ‖sl2Wedge p q‖ := by
      intro n hn
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hmem_e : n ∈ exps := (hexps_mem n).mpr ⟨Int.natAbs_pos.mpr hn0, hn⟩
        rw [hw_zpow, hnorm0]
        have htri : ‖Matrix.trace (g ^ n).1 - (δ : ℂ) * lam ^ n‖ ≤
            ‖Matrix.trace (g ^ n).1‖ + δ * ‖lam ^ n‖ := by
          calc ‖Matrix.trace (g ^ n).1 - (δ : ℂ) * lam ^ n‖
              ≤ ‖Matrix.trace (g ^ n).1‖ + ‖(δ : ℂ) * lam ^ n‖ := norm_sub_le _ _
            _ = ‖Matrix.trace (g ^ n).1‖ + δ * ‖lam ^ n‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
        have hden : 0 < 2 * (1 + ‖lam ^ n‖) := by positivity
        have hδg : δ * (2 * (1 + ‖lam ^ n‖)) ≤ 2 - ‖Matrix.trace (g ^ n).1‖ := by
          exact (le_div_iff₀ hden).mp (hδ_le_gap n hmem_e)
        have hlt := htr_zpow n (Int.natAbs_pos.mpr hn0) hn
        nlinarith [norm_nonneg (lam ^ n)]
    let g₀ : Γ := ⟨g, hmem⟩
    have hg₀ : g₀ ≠ 1 := fun h1 ↦ hg (congrArg Subtype.val h1)
    have hbad : IsBadTriple (sl2Pairing Γ) g₀ p q := by
      refine ⟨hg₀, ?_, ?_, ?_, ?_⟩
      · change sl2Wedge p q ≠ 0
        rw [hw0]
        exact Complex.ofReal_ne_zero.mpr (by linarith)
      · change sl2Wedge (sl2Act g p) q ≠ sl2Wedge p (sl2Act g q)
        have hshift : sl2Wedge (sl2Act g p) q = sl2Wedge p (sl2Act (g ^ (-1 : ℤ)) q) := by
          have := ω_shift_one (sl2Pairing Γ) g₀ p q
          change sl2Wedge (sl2Act g p) q = sl2Wedge p (sl2Act g⁻¹ q) at this
          simpa using this
        have hg1 : sl2Wedge p (sl2Act g q) = sl2Wedge p (sl2Act (g ^ (1 : ℤ)) q) := by simp
        rw [hshift, hg1, hw_zpow (-1), hw_zpow 1]
        simp only [zpow_neg_one, zpow_one, sl2_trace_inv]
        intro heq
        have hmul : (δ : ℂ) * (lam - lam⁻¹) = 0 := by linear_combination heq
        rcases mul_eq_zero.mp hmul with hδ0 | hlam0
        · exact (Complex.ofReal_ne_zero.mpr hδ_pos.ne') hδ0
        · exact hne (sub_eq_zero.mp hlam0)
      · change ‖sl2Wedge (sl2Act g p) q‖ ≤ ‖sl2Wedge p q‖
        have hshift : sl2Wedge (sl2Act g p) q = sl2Wedge p (sl2Act (g ^ (-1 : ℤ)) q) := by
          have := ω_shift_one (sl2Pairing Γ) g₀ p q
          change sl2Wedge (sl2Act g p) q = sl2Wedge p (sl2Act g⁻¹ q) at this
          simpa using this
        rw [hshift]
        exact hbound (-1) (by omega)
      · change ‖sl2Wedge p (sl2Act g q)‖ ≤ ‖sl2Wedge p q‖
        simpa using hbound 1 (by omega)
    have hclosed := hpf g₀ p q hbad
    refine not_peakClosedDepth_of_pow_bound hg₀ hbound (k := k) (r := 1) (by omega) ?_ ?_ hclosed
    · intro s hs
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨1, by omega, by simp⟩
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨1, by omega, by simp⟩
  refine ⟨hnot, ?_⟩
  rw [lt_iff_not_ge, sl2PairingDepth_le_coe_iff]
  exact fun ⟨_, h⟩ ↦ hnot h

/-! ### Theorem 14: Pure-trace two-element depth-1 obstruction -/

/-- For `p' = (1, t)` and `q₀' = (-t⁻¹, 1)` (`t ≠ 0`), `sl2Wedge p' (sl2Act M q₀')` equals
`tr(M) - (M 0 1 * t + M 1 0 / t)`. -/
private lemma sl2Wedge_balanced (M : SL2C) {t : ℂ} (ht : t ≠ 0) :
    sl2Wedge (1, t) (sl2Act M (-t⁻¹, 1)) =
      Matrix.trace M.1 - (M.1 0 1 * t + M.1 1 0 / t) := by
  rw [sl2_trace]
  simp only [sl2Wedge, sl2Act]
  field_simp [ht]
  ring

/-- Commutator trace identity `tr([g, h]) - 2 = -(lam - lam⁻¹)^2 * (H 0 1 * H 1 0)` in a
diagonalizing basis of `g`. -/
private lemma sl2_trace_comm_diag {g h P : SL2C} {lam : ℂ} (hlam : lam ≠ 0)
    (hP : (P * g * P⁻¹).1 = !![lam, 0; 0, lam⁻¹]) :
    Matrix.trace (g * h * g⁻¹ * h⁻¹).1 - 2 =
      -(lam - lam⁻¹) ^ 2 * ((P * h * P⁻¹).1 0 1 * (P * h * P⁻¹).1 1 0) := by
  set D : SL2C := P * g * P⁻¹
  set H : SL2C := P * h * P⁻¹
  have hdetH : H.1 0 0 * H.1 1 1 - H.1 0 1 * H.1 1 0 = 1 := sl2_det H
  have hconj : P * (g * h * g⁻¹ * h⁻¹) * P⁻¹ = D * H * D⁻¹ * H⁻¹ := by
    dsimp only [D, H]; group
  rw [← sl2_trace_conj P (g * h * g⁻¹ * h⁻¹), hconj, sl2_trace]
  have hDinv : D⁻¹.1 = !![lam⁻¹, 0; 0, lam] := by
    rw [sl2_inv_coe, hP]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hHinv : H⁻¹.1 = !![H.1 1 1, -H.1 0 1; -H.1 1 0, H.1 0 0] := sl2_inv_coe H
  change (D.1 * H.1 * D⁻¹.1 * H⁻¹.1) 0 0 + (D.1 * H.1 * D⁻¹.1 * H⁻¹.1) 1 1 - 2 = _
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hP, hDinv, hHinv,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hlm : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam
  linear_combination 2 * (H.1 0 0 * H.1 1 1 - H.1 0 1 * H.1 1 0) * hlm + 2 * hdetH

/-- Off-diagonal entries of the six depth-1 matrices `H⁻¹, H⁻¹ D, H D, D⁻¹ H D, D⁻¹ H, D⁻¹ H⁻¹`
when `D = diag(lam, lam⁻¹)`. -/
private lemma balanced_six_formulas {D H : SL2C} {lam t : ℂ} (ht : t ≠ 0)
    (hD : D.1 = !![lam, 0; 0, lam⁻¹]) :
    let b := H.1 0 1
    let c := H.1 1 0
    sl2Wedge (1, t) (sl2Act H⁻¹ (-t⁻¹, 1)) =
        Matrix.trace H.1 + (b * t + c / t) ∧
    sl2Wedge (1, t) (sl2Act (H⁻¹ * D) (-t⁻¹, 1)) =
        Matrix.trace (D⁻¹ * H).1 + (b * lam⁻¹ * t + c * lam / t) ∧
    sl2Wedge (1, t) (sl2Act (H * D) (-t⁻¹, 1)) =
        Matrix.trace (D * H).1 - (b * lam⁻¹ * t + c * lam / t) ∧
    sl2Wedge (1, t) (sl2Act (D⁻¹ * H * D) (-t⁻¹, 1)) =
        Matrix.trace H.1 - (b * lam⁻¹ ^ 2 * t + c * lam ^ 2 / t) ∧
    sl2Wedge (1, t) (sl2Act (D⁻¹ * H) (-t⁻¹, 1)) =
        Matrix.trace (D⁻¹ * H).1 - (b * lam⁻¹ * t + c * lam / t) ∧
    sl2Wedge (1, t) (sl2Act (D⁻¹ * H⁻¹) (-t⁻¹, 1)) =
        Matrix.trace (D * H).1 + (b * lam⁻¹ * t + c * lam / t) := by
  have hDinv : D⁻¹.1 = !![lam⁻¹, 0; 0, lam] := by
    rw [sl2_inv_coe, hD]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hHinv : H⁻¹.1 = !![H.1 1 1, -H.1 0 1; -H.1 1 0, H.1 0 0] := sl2_inv_coe H
  have htr_invH : Matrix.trace H⁻¹.1 = Matrix.trace H.1 := sl2_trace_inv H
  have htr_HiD : Matrix.trace (H⁻¹ * D).1 = Matrix.trace (D⁻¹ * H).1 := by
    rw [← sl2_trace_inv (H⁻¹ * D), _root_.mul_inv_rev, inv_inv]
  have htr_HD : Matrix.trace (H * D).1 = Matrix.trace (D * H).1 := by
    change Matrix.trace (H.1 * D.1) = Matrix.trace (D.1 * H.1)
    exact Matrix.trace_mul_comm H.1 D.1
  have htr_DiHD : Matrix.trace (D⁻¹ * H * D).1 = Matrix.trace H.1 := by
    simpa using sl2_trace_conj D⁻¹ H
  have htr_DiHi : Matrix.trace (D⁻¹ * H⁻¹).1 = Matrix.trace (D * H).1 := by
    have h1 : (D⁻¹ * H⁻¹)⁻¹ = H * D := by group
    rw [← sl2_trace_inv (D⁻¹ * H⁻¹), h1, htr_HD]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sl2Wedge_balanced H⁻¹ ht, htr_invH, hHinv]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · rw [sl2Wedge_balanced (H⁻¹ * D) ht, htr_HiD]
    change Matrix.trace (D⁻¹ * H).1 -
      ((H⁻¹.1 * D.1) 0 1 * t + (H⁻¹.1 * D.1) 1 0 / t) = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hHinv, hD,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · rw [sl2Wedge_balanced (H * D) ht, htr_HD]
    change Matrix.trace (D * H).1 -
      ((H.1 * D.1) 0 1 * t + (H.1 * D.1) 1 0 / t) = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hD,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · rw [sl2Wedge_balanced (D⁻¹ * H * D) ht, htr_DiHD]
    change Matrix.trace H.1 -
      ((D⁻¹.1 * H.1 * D.1) 0 1 * t + (D⁻¹.1 * H.1 * D.1) 1 0 / t) = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hDinv, hD,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · rw [sl2Wedge_balanced (D⁻¹ * H) ht]
    change Matrix.trace (D⁻¹ * H).1 -
      ((D⁻¹.1 * H.1) 0 1 * t + (D⁻¹.1 * H.1) 1 0 / t) = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hDinv,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · rw [sl2Wedge_balanced (D⁻¹ * H⁻¹) ht, htr_DiHi]
    change Matrix.trace (D * H).1 -
      ((D⁻¹.1 * H⁻¹.1) 0 1 * t + (D⁻¹.1 * H⁻¹.1) 1 0 / t) = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hDinv, hHinv,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- Existence of a nonzero `t : ℂ` making all six depth-1 balanced wedge values strictly less than
`2` in modulus, covering both generic (`b ≠ 0, c ≠ 0`) and triangular (`b = 0` or `c = 0`) cases. -/
private lemma exists_balanced_t {g h P : SL2C} {lam s : ℂ}
    (hlam : lam ≠ 0) (hne : lam ≠ lam⁻¹)
    (hP : (P * g * P⁻¹).1 = !![lam, 0; 0, lam⁻¹])
    (htgh : ‖Matrix.trace (g * h).1‖ < 2)
    (htgih : ‖Matrix.trace (g⁻¹ * h).1‖ < 2)
    (hs2 : s ^ 2 = Matrix.trace (g * h * g⁻¹ * h⁻¹).1 - 2)
    (hs_lt : ‖Matrix.trace h.1 + s‖ < 2) :
    let D : SL2C := P * g * P⁻¹
    let H : SL2C := P * h * P⁻¹
    ∃ t : ℂ, t ≠ 0 ∧
      ‖sl2Wedge (1, t) (sl2Act H⁻¹ (-t⁻¹, 1))‖ < 2 ∧
      ‖sl2Wedge (1, t) (sl2Act (H⁻¹ * D) (-t⁻¹, 1))‖ < 2 ∧
      ‖sl2Wedge (1, t) (sl2Act (H * D) (-t⁻¹, 1))‖ < 2 ∧
      ‖sl2Wedge (1, t) (sl2Act (D⁻¹ * H * D) (-t⁻¹, 1))‖ < 2 ∧
      ‖sl2Wedge (1, t) (sl2Act (D⁻¹ * H) (-t⁻¹, 1))‖ < 2 ∧
      ‖sl2Wedge (1, t) (sl2Act (D⁻¹ * H⁻¹) (-t⁻¹, 1))‖ < 2 := by
  intro D H
  set b : ℂ := H.1 0 1
  set c : ℂ := H.1 1 0
  have htr_H : Matrix.trace H.1 = Matrix.trace h.1 := sl2_trace_conj P h
  have htr_DH : Matrix.trace (D * H).1 = Matrix.trace (g * h).1 := by
    have : D * H = P * (g * h) * P⁻¹ := by dsimp only [D, H]; group
    rw [this]; exact sl2_trace_conj P (g * h)
  have htr_DiH : Matrix.trace (D⁻¹ * H).1 = Matrix.trace (g⁻¹ * h).1 := by
    have : D⁻¹ * H = P * (g⁻¹ * h) * P⁻¹ := by dsimp only [D, H]; group
    rw [this]; exact sl2_trace_conj P (g⁻¹ * h)
  have hcomm : s ^ 2 = -(lam - lam⁻¹) ^ 2 * (b * c) :=
    hs2.trans (sl2_trace_comm_diag hlam hP)
  have hΔ : lam - lam⁻¹ ≠ 0 := sub_ne_zero.mpr hne
  by_cases hbc : b ≠ 0 ∧ c ≠ 0
  · obtain ⟨hb, hc⟩ := hbc
    have hs_ne : s ≠ 0 := by
      intro hs0
      rw [hs0, zero_pow (by norm_num)] at hcomm
      have hprod : -(lam - lam⁻¹) ^ 2 * (b * c) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hΔ)) (mul_ne_zero hb hc)
      exact hprod hcomm.symm
    let t : ℂ := s * lam / (b * (lam - lam⁻¹))
    have ht : t ≠ 0 :=
      div_ne_zero (mul_ne_zero hs_ne hlam) (mul_ne_zero hb hΔ)
    have h1 : b * lam⁻¹ * t = s / (lam - lam⁻¹) := by
      dsimp only [t]
      calc b * lam⁻¹ * (s * lam / (b * (lam - lam⁻¹)))
          = (b * (lam⁻¹ * lam)) * s / (b * (lam - lam⁻¹)) := by ring
        _ = b * s / (b * (lam - lam⁻¹)) := by rw [inv_mul_cancel₀ hlam, mul_one]
        _ = s / (lam - lam⁻¹) := mul_div_mul_left s (lam - lam⁻¹) hb
    have h2 : c * lam / t = -(s / (lam - lam⁻¹)) := by
      have hbc_eq : b * c * (lam - lam⁻¹) ^ 2 = -(s ^ 2) := by linear_combination hcomm
      dsimp only [t]
      calc c * lam / (s * lam / (b * (lam - lam⁻¹)))
          = (b * c * (lam - lam⁻¹) * lam) / (s * lam) := by
              rw [div_div_eq_mul_div]; ring
        _ = (b * c * (lam - lam⁻¹)) / s := mul_div_mul_right _ s hlam
        _ = (b * c * (lam - lam⁻¹) ^ 2) / (s * (lam - lam⁻¹)) := by
              rw [sq, ← mul_assoc]; exact (mul_div_mul_right _ s hΔ).symm
        _ = -(s ^ 2) / (s * (lam - lam⁻¹)) := by rw [hbc_eq]
        _ = -(s / (lam - lam⁻¹)) := by
              rw [neg_div, sq, mul_div_mul_left s (lam - lam⁻¹) hs_ne]
    have hcancel : b * lam⁻¹ * t + c * lam / t = 0 := by
      rw [h1, h2, add_neg_cancel]
    have hplus' : b * t + c / t = s := by
      have hbt : b * t = lam * (b * lam⁻¹ * t) := by
        calc b * t = b * (lam * lam⁻¹) * t := by rw [mul_inv_cancel₀ hlam, mul_one]
          _ = lam * (b * lam⁻¹ * t) := by ring
      have hct : c / t = lam⁻¹ * (c * lam / t) := by
        calc c / t = (lam⁻¹ * lam) * c / t := by rw [inv_mul_cancel₀ hlam, one_mul]
          _ = lam⁻¹ * (c * lam / t) := by ring
      rw [hbt, hct, h1, h2]
      calc lam * (s / (lam - lam⁻¹)) + lam⁻¹ * -(s / (lam - lam⁻¹))
          = (lam - lam⁻¹) * (s / (lam - lam⁻¹)) := by ring
        _ = s := mul_div_cancel₀ s hΔ
    have hminus' : b * lam⁻¹ ^ 2 * t + c * lam ^ 2 / t = -s := by
      have hbt : b * lam⁻¹ ^ 2 * t = lam⁻¹ * (b * lam⁻¹ * t) := by ring
      have hct : c * lam ^ 2 / t = lam * (c * lam / t) := by ring
      rw [hbt, hct, h1, h2]
      calc lam⁻¹ * (s / (lam - lam⁻¹)) + lam * -(s / (lam - lam⁻¹))
          = -((lam - lam⁻¹) * (s / (lam - lam⁻¹))) := by ring
        _ = -s := by rw [mul_div_cancel₀ s hΔ]
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := balanced_six_formulas (D := D) (H := H) ht hP
    refine ⟨t, ht, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e1, htr_H, hplus']; exact hs_lt
    · rw [e2, htr_DiH, hcancel, add_zero]; exact htgih
    · rw [e3, htr_DH, hcancel, sub_zero]; exact htgh
    · rw [e4, htr_H, hminus', sub_neg_eq_add]; exact hs_lt
    · rw [e5, htr_DiH, hcancel, sub_zero]; exact htgih
    · rw [e6, htr_DH, hcancel, add_zero]; exact htgh
  · -- Triangular case: `b = 0` or `c = 0`, hence `s = 0` and `‖tr h‖ < 2`.
    have hbc0 : b = 0 ∨ c = 0 := not_and_or.mp hbc |> fun h ↦ h.imp not_not.mp not_not.mp
    have hs0 : s = 0 := by
      rcases hbc0 with hb0 | hc0
      · have h0 : s ^ 2 = 0 := by simpa [hb0] using hcomm
        exact mul_self_eq_zero.mp (by simpa [sq] using h0)
      · have h0 : s ^ 2 = 0 := by simpa [hc0] using hcomm
        exact mul_self_eq_zero.mp (by simpa [sq] using h0)
    have hth : ‖Matrix.trace h.1‖ < 2 := by simpa [hs0] using hs_lt
    set ε : ℝ := min (2 - ‖Matrix.trace h.1‖)
      (min (2 - ‖Matrix.trace (g * h).1‖) (2 - ‖Matrix.trace (g⁻¹ * h).1‖))
    have hε : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hε_h : ε ≤ 2 - ‖Matrix.trace h.1‖ := min_le_left _ _
    have hε_gh : ε ≤ 2 - ‖Matrix.trace (g * h).1‖ := (min_le_right _ _).trans (min_le_left _ _)
    have hε_gih : ε ≤ 2 - ‖Matrix.trace (g⁻¹ * h).1‖ := (min_le_right _ _).trans (min_le_right _ _)
    rcases hbc0 with hb0 | hc0
    · -- `b = 0`: take `t` real and large so `‖c * lam^j / t‖ < ε` for `j = 0, 1, 2`.
      let M : ℝ := 1 + ‖c‖ + ‖c * lam‖ + ‖c * lam ^ 2‖
      have hM_pos : 0 < M := by positivity
      let tR : ℝ := 2 * M / ε
      have htR_pos : 0 < tR := div_pos (by positivity) hε
      let t : ℂ := (tR : ℂ)
      have ht : t ≠ 0 := Complex.ofReal_ne_zero.mpr htR_pos.ne'
      have hsmall : ∀ z : ℂ, ‖z‖ ≤ M → ‖z / t‖ < ε := by
        intro z hz
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg htR_pos.le, div_lt_iff₀ htR_pos]
        have : ε * tR = 2 * M := by dsimp only [tR]; field_simp [hε.ne']
        linarith
      have h0 : ‖c / t‖ < ε := hsmall c (by
        dsimp only [M]; linarith [norm_nonneg (c * lam), norm_nonneg (c * lam ^ 2)])
      have h1 : ‖c * lam / t‖ < ε := hsmall (c * lam) (by
        dsimp only [M]; linarith [norm_nonneg c, norm_nonneg (c * lam ^ 2)])
      have h2 : ‖c * lam ^ 2 / t‖ < ε := hsmall (c * lam ^ 2) (by
        dsimp only [M]; linarith [norm_nonneg c, norm_nonneg (c * lam)])
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := balanced_six_formulas (D := D) (H := H) ht hP
      refine ⟨t, ht, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [e1, htr_H, show H.1 0 1 = 0 from hb0, zero_mul, zero_add]
        exact (norm_add_le _ _).trans_lt (by linarith)
      · rw [e2, htr_DiH, show H.1 0 1 = 0 from hb0, zero_mul, zero_mul, zero_add]
        exact (norm_add_le _ _).trans_lt (by linarith)
      · rw [e3, htr_DH, show H.1 0 1 = 0 from hb0, zero_mul, zero_mul, zero_add]
        exact (norm_sub_le _ _).trans_lt (by linarith)
      · rw [e4, htr_H, show H.1 0 1 = 0 from hb0, zero_mul, zero_mul, zero_add]
        exact (norm_sub_le _ _).trans_lt (by linarith)
      · rw [e5, htr_DiH, show H.1 0 1 = 0 from hb0, zero_mul, zero_mul, zero_add]
        exact (norm_sub_le _ _).trans_lt (by linarith)
      · rw [e6, htr_DH, show H.1 0 1 = 0 from hb0, zero_mul, zero_mul, zero_add]
        exact (norm_add_le _ _).trans_lt (by linarith)
    · -- `c = 0`: take `t` real and small so `‖b * lam^(-j) * t‖ < ε` for `j = 0, 1, 2`.
      let M : ℝ := 1 + ‖b‖ + ‖b * lam⁻¹‖ + ‖b * lam⁻¹ ^ 2‖
      have hM_pos : 0 < M := by positivity
      let tR : ℝ := ε / (2 * M)
      have htR_pos : 0 < tR := div_pos hε (by positivity)
      let t : ℂ := (tR : ℂ)
      have ht : t ≠ 0 := Complex.ofReal_ne_zero.mpr htR_pos.ne'
      have hsmall : ∀ z : ℂ, ‖z‖ ≤ M → ‖z * t‖ < ε := by
        intro z hz
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg htR_pos.le]
        have : M * tR = ε / 2 := by dsimp only [tR]; field_simp [hM_pos.ne']
        nlinarith
      have h0 : ‖b * t‖ < ε := hsmall b (by
        dsimp only [M]; linarith [norm_nonneg (b * lam⁻¹), norm_nonneg (b * lam⁻¹ ^ 2)])
      have h1 : ‖b * lam⁻¹ * t‖ < ε := hsmall (b * lam⁻¹) (by
        dsimp only [M]; linarith [norm_nonneg b, norm_nonneg (b * lam⁻¹ ^ 2)])
      have h2 : ‖b * lam⁻¹ ^ 2 * t‖ < ε := hsmall (b * lam⁻¹ ^ 2) (by
        dsimp only [M]; linarith [norm_nonneg b, norm_nonneg (b * lam⁻¹)])
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := balanced_six_formulas (D := D) (H := H) ht hP
      refine ⟨t, ht, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [e1, htr_H, show H.1 1 0 = 0 from hc0, zero_div, add_zero]
        exact (norm_add_le _ _).trans_lt (by linarith)
      · rw [e2, htr_DiH, show H.1 1 0 = 0 from hc0, zero_mul, zero_div, add_zero]
        exact (norm_add_le _ _).trans_lt (by linarith)
      · rw [e3, htr_DH, show H.1 1 0 = 0 from hc0, zero_mul, zero_div, add_zero]
        exact (norm_sub_le _ _).trans_lt (by linarith)
      · rw [e4, htr_H, show H.1 1 0 = 0 from hc0, zero_mul, zero_div, add_zero]
        exact (norm_sub_le _ _).trans_lt (by linarith)
      · rw [e5, htr_DiH, show H.1 1 0 = 0 from hc0, zero_mul, zero_div, add_zero]
        exact (norm_sub_le _ _).trans_lt (by linarith)
      · rw [e6, htr_DH, show H.1 1 0 = 0 from hc0, zero_mul, zero_div, add_zero]
        exact (norm_add_le _ _).trans_lt (by linarith)

/-- Linear perturbation identity for `q'_δ = (-(1 - δ) / t, 1)`. -/
private lemma sl2Wedge_perturbed (M : SL2C) {t : ℂ} (ht : t ≠ 0) (δ : ℝ) :
    sl2Wedge (1, t) (sl2Act M (-((1 - (δ : ℂ)) * t⁻¹), 1)) =
      sl2Wedge (1, t) (sl2Act M (-t⁻¹, 1)) +
        (δ : ℂ) * (M.1 1 0 / t - M.1 0 0) := by
  simp only [sl2Wedge, sl2Act]
  field_simp [ht]
  ring

/-- **Theorem 14 (Pure-trace two-element depth-1 obstruction)**: if `Γ ≤ SL(2, ℂ)` contains
nontrivial elements `g, h ∈ Γ` with `‖tr g‖ < 2`, `‖tr (g * h)‖ < 2`, `‖tr (g⁻¹ * h)‖ < 2`, and
some square root `s : ℂ` of `tr([g, h]) - 2` satisfying `‖tr h + s‖ < 2`, then `Γ` fails depth-1
peak-freeness for `sl2Pairing Γ` and `1 < sl2PairingDepth Γ`. -/
theorem not_depthOne_of_two_elem_trace (Γ : Subgroup SL2C)
    {g h : SL2C} (hg_mem : g ∈ Γ) (hh_mem : h ∈ Γ) (hg : g ≠ 1) (hh : h ≠ 1)
    (htg : ‖Matrix.trace g.1‖ < 2)
    (htgh : ‖Matrix.trace (g * h).1‖ < 2)
    (htgih : ‖Matrix.trace (g⁻¹ * h).1‖ < 2)
    (hs : ∃ s : ℂ, s ^ 2 = Matrix.trace (g * h * g⁻¹ * h⁻¹).1 - 2 ∧
      ‖Matrix.trace h.1 + s‖ < 2) :
    ¬ IsDepthPeakFree (sl2Pairing Γ) 1 ∧ (1 : ℕ∞) < sl2PairingDepth Γ := by
  have hnot : ¬ IsDepthPeakFree (sl2Pairing Γ) 1 := by
    let _ : DecidableEq Γ := Classical.decEq Γ
    intro hpf
    obtain ⟨s, hs2, hs_lt⟩ := hs
    obtain ⟨lam, P, hlam, hne, _, hP⟩ := sl2_exists_diag_of_trace_lt_two g htg
    let D : SL2C := P * g * P⁻¹
    let H : SL2C := P * h * P⁻¹
    obtain ⟨t, ht, h1, h2, h3, h4, h5, h6⟩ :=
      exists_balanced_t hlam hne hP htgh htgih hs2 hs_lt
    change ‖sl2Wedge (1, t) (sl2Act H⁻¹ (-t⁻¹, 1))‖ < 2 at h1
    change ‖sl2Wedge (1, t) (sl2Act (H⁻¹ * D) (-t⁻¹, 1))‖ < 2 at h2
    change ‖sl2Wedge (1, t) (sl2Act (H * D) (-t⁻¹, 1))‖ < 2 at h3
    change ‖sl2Wedge (1, t) (sl2Act (D⁻¹ * H * D) (-t⁻¹, 1))‖ < 2 at h4
    change ‖sl2Wedge (1, t) (sl2Act (D⁻¹ * H) (-t⁻¹, 1))‖ < 2 at h5
    change ‖sl2Wedge (1, t) (sl2Act (D⁻¹ * H⁻¹) (-t⁻¹, 1))‖ < 2 at h6
    -- Also bound `D` and `D⁻¹` at `δ = 0`.
    have hD0 : ‖sl2Wedge (1, t) (sl2Act D (-t⁻¹, 1))‖ < 2 := by
      rw [sl2Wedge_balanced D ht, hP]
      have htrD : Matrix.trace (!![lam, 0; 0, lam⁻¹] : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.trace g.1 := by
        rw [← hP]; exact sl2_trace_conj P g
      simp only [htrD, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, zero_div, add_zero, sub_zero]
      exact htg
    have hDi0 : ‖sl2Wedge (1, t) (sl2Act D⁻¹ (-t⁻¹, 1))‖ < 2 := by
      have hDinv : D⁻¹.1 = !![lam⁻¹, 0; 0, lam] := by
        rw [sl2_inv_coe, hP]; ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [sl2Wedge_balanced D⁻¹ ht, hDinv]
      have htrDi : Matrix.trace (!![lam⁻¹, 0; 0, lam] : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.trace g.1 := by
        rw [← hDinv, sl2_trace_inv]; exact sl2_trace_conj P g
      simp only [htrDi, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, zero_div, add_zero, sub_zero]
      exact htg
    -- Choose a small `δ ∈ (0, 1/2)` preserving `< 2 - δ` for all 8 matrices simultaneously.
    let mats : List SL2C := [D, D⁻¹, H⁻¹, H⁻¹ * D, H * D, D⁻¹ * H * D, D⁻¹ * H, D⁻¹ * H⁻¹]
    have hmats_lt : ∀ M ∈ mats, ‖sl2Wedge (1, t) (sl2Act M (-t⁻¹, 1))‖ < 2 := by
      intro M hM
      simp only [mats, List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hD0
      · exact hDi0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
    let gap (M : SL2C) : ℝ :=
      (2 - ‖sl2Wedge (1, t) (sl2Act M (-t⁻¹, 1))‖) / (2 * (1 + ‖M.1 1 0 / t - M.1 0 0‖))
    have hgap_pos : ∀ M ∈ mats, 0 < gap M := by
      intro M hM
      exact div_pos (by linarith [hmats_lt M hM]) (by positivity)
    let δ : ℝ :=
      min (1 / 2)
        (min (gap D)
          (min (gap D⁻¹)
            (min (gap H⁻¹)
              (min (gap (H⁻¹ * D))
                (min (gap (H * D))
                  (min (gap (D⁻¹ * H * D))
                    (min (gap (D⁻¹ * H)) (gap (D⁻¹ * H⁻¹)))))))))
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      refine lt_min (by norm_num) (lt_min (hgap_pos D (by simp [mats]))
        (lt_min (hgap_pos D⁻¹ (by simp [mats]))
          (lt_min (hgap_pos H⁻¹ (by simp [mats]))
            (lt_min (hgap_pos (H⁻¹ * D) (by simp [mats]))
              (lt_min (hgap_pos (H * D) (by simp [mats]))
                (lt_min (hgap_pos (D⁻¹ * H * D) (by simp [mats]))
                  (lt_min (hgap_pos (D⁻¹ * H) (by simp [mats]))
                    (hgap_pos (D⁻¹ * H⁻¹) (by simp [mats])))))))))
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le_gap : ∀ M ∈ mats, δ ≤ gap M := by
      intro M hM
      simp only [mats, List.mem_cons, List.not_mem_nil, or_false] at hM
      dsimp only [δ]
      rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_left _ _)))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
            (min_le_left _ _))))))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _)))))))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_right _ _)))))))
    let p' : ℂ × ℂ := (1, t)
    let q' : ℂ × ℂ := (-((1 - (δ : ℂ)) * t⁻¹), 1)
    let p : ℂ × ℂ := sl2Act P⁻¹ p'
    let q : ℂ × ℂ := sl2Act P⁻¹ q'
    have hw0 : sl2Wedge p q = ((2 - δ : ℝ) : ℂ) := by
      rw [sl2Wedge_inv]
      simp only [p', q', sl2Wedge]
      field_simp [ht]
      push_cast
      ring
    have hnorm0 : ‖sl2Wedge p q‖ = 2 - δ := by
      rw [hw0, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hboundM : ∀ M ∈ mats, ‖sl2Wedge p' (sl2Act M q')‖ ≤ ‖sl2Wedge p q‖ := by
      intro M hM
      rw [hnorm0]
      dsimp only [p', q']
      rw [sl2Wedge_perturbed M ht δ]
      have htri : ‖sl2Wedge (1, t) (sl2Act M (-t⁻¹, 1)) +
          (δ : ℂ) * (M.1 1 0 / t - M.1 0 0)‖ ≤
          ‖sl2Wedge (1, t) (sl2Act M (-t⁻¹, 1))‖ + δ * ‖M.1 1 0 / t - M.1 0 0‖ := by
        calc _ ≤ ‖sl2Wedge (1, t) (sl2Act M (-t⁻¹, 1))‖ +
                ‖(δ : ℂ) * (M.1 1 0 / t - M.1 0 0)‖ := norm_add_le _ _
          _ = _ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      have hden : 0 < 2 * (1 + ‖M.1 1 0 / t - M.1 0 0‖) := by positivity
      have hδg : δ * (2 * (1 + ‖M.1 1 0 / t - M.1 0 0‖)) ≤
          2 - ‖sl2Wedge (1, t) (sl2Act M (-t⁻¹, 1))‖ :=
        (le_div_iff₀ hden).mp (hδ_le_gap M hM)
      have hlt := hmats_lt M hM
      nlinarith [norm_nonneg (M.1 1 0 / t - M.1 0 0)]
    have hbound_xy : ∀ x y : Γ, P * (x.1⁻¹ * y.1) * P⁻¹ = 1 ∨ P * (x.1⁻¹ * y.1) * P⁻¹ ∈ mats →
        ‖sl2Wedge (sl2Act x.1 p) (sl2Act y.1 q)‖ ≤ ‖sl2Wedge p q‖ := by
      intro x y hxy
      rw [sl2Wedge_conj_pullback P x.1 y.1 p' q']
      rcases hxy with h1' | hM
      · rw [h1', sl2Act_one, ← sl2Wedge_inv P⁻¹ p' q']
      · exact hboundM _ hM
    let g₀ : Γ := ⟨g, hg_mem⟩
    let h₀ : Γ := ⟨h, hh_mem⟩
    have hg₀ : g₀ ≠ 1 := fun h1' ↦ hg (congrArg Subtype.val h1')
    have hh₀ : h₀ ≠ 1 := fun h1' ↦ hh (congrArg Subtype.val h1')
    have hbad : IsBadTriple (sl2Pairing Γ) g₀ p q := by
      refine ⟨hg₀, ?_, ?_, ?_, ?_⟩
      · change sl2Wedge p q ≠ 0
        rw [hw0]; exact Complex.ofReal_ne_zero.mpr (by linarith)
      · change sl2Wedge (sl2Act g p) q ≠ sl2Wedge p (sl2Act g q)
        have hl : sl2Wedge (sl2Act g p) q = sl2Wedge p' (sl2Act D⁻¹ q') := by
          have := sl2Wedge_conj_pullback P g 1 p' q'
          rw [sl2Act_one, mul_one] at this
          rw [this]
          congr 2; dsimp only [D]; group
        have hr : sl2Wedge p (sl2Act g q) = sl2Wedge p' (sl2Act D q') := by
          have := sl2Wedge_conj_pullback P 1 g p' q'
          rw [sl2Act_one, inv_one, one_mul] at this
          exact this
        rw [hl, hr]
        dsimp only [p', q']
        rw [sl2Wedge_perturbed D⁻¹ ht δ, sl2Wedge_perturbed D ht δ]
        have hDinv : D⁻¹.1 = !![lam⁻¹, 0; 0, lam] := by
          rw [sl2_inv_coe, hP]; ext i j; fin_cases i <;> fin_cases j <;> simp
        have heq0 : sl2Wedge (1, t) (sl2Act D⁻¹ (-t⁻¹, 1)) =
            sl2Wedge (1, t) (sl2Act D (-t⁻¹, 1)) := by
          rw [sl2Wedge_balanced D⁻¹ ht, sl2Wedge_balanced D ht, sl2_trace_inv, hDinv, hP]
          simp
        rw [heq0, hDinv, hP]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, zero_div, zero_sub]
        intro heq
        have hmul : (δ : ℂ) * (lam - lam⁻¹) = 0 := by linear_combination heq
        rcases mul_eq_zero.mp hmul with hδ0 | hlam0
        · exact (Complex.ofReal_ne_zero.mpr hδ_pos.ne') hδ0
        · exact hne (sub_eq_zero.mp hlam0)
      · change ‖sl2Wedge (sl2Act g₀.1 p) q‖ ≤ ‖sl2Wedge p q‖
        have h := hbound_xy g₀ 1 (Or.inr (by
          have : P * (g₀.1⁻¹ * (1 : Γ).1) * P⁻¹ = D⁻¹ := by
            simp only [OneMemClass.coe_one]; dsimp only [D, g₀]; group
          rw [this]; simp [mats]))
        simpa [sl2Act_one] using h
      · change ‖sl2Wedge p (sl2Act g₀.1 q)‖ ≤ ‖sl2Wedge p q‖
        have h := hbound_xy 1 g₀ (Or.inr (by
          have : P * ((1 : Γ).1⁻¹ * g₀.1) * P⁻¹ = D := by
            simp only [OneMemClass.coe_one]; dsimp only [D, g₀]; group
          rw [this]; simp [mats]))
        simpa [sl2Act_one] using h
    -- Helper: any depth-0 `PeakClosedDepth` fails whenever all cells lie in `{1} ∪ mats`.
    have hno0 : ∀ {S T : Finset Γ},
        (∀ x ∈ S, ∀ y ∈ T, P * (x.1⁻¹ * y.1) * P⁻¹ = 1 ∨ P * (x.1⁻¹ * y.1) * P⁻¹ ∈ mats) →
        ¬ PeakClosedDepth (sl2Pairing Γ) p q 0 S T := by
      intro S T hall hc
      cases hc with
      | prune x y hx hy hgt =>
        exact hgt.not_ge (hbound_xy x y (hall x hx y hy))
    have hbase : ∀ x ∈ ({1, g₀} : Finset Γ), ∀ y ∈ ({1, g₀} : Finset Γ),
        P * (x.1⁻¹ * y.1) * P⁻¹ = 1 ∨ P * (x.1⁻¹ * y.1) * P⁻¹ ∈ mats := by
      intro x hx y hy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · left; simp only [OneMemClass.coe_one, inv_one, mul_one, mul_inv_cancel]
      · right; have : P * ((1 : Γ).1⁻¹ * g₀.1) * P⁻¹ = D := by
          simp only [OneMemClass.coe_one]; dsimp only [D, g₀]; group
        rw [this]; simp [mats]
      · right; have : P * (g₀.1⁻¹ * (1 : Γ).1) * P⁻¹ = D⁻¹ := by
          simp only [OneMemClass.coe_one]; dsimp only [D, g₀]; group
        rw [this]; simp [mats]
      · left; simp only [inv_mul_cancel, mul_one, mul_inv_cancel]
    have hclosed := hpf g₀ p q hbad
    cases hclosed with
    | prune x y hx hy hgt =>
      exact hgt.not_ge (hbound_xy x y (hbase x hx y hy))
    | branch x y hx hy hsteps =>
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · -- Cell `(1, 1)`: mate `g₀` leaves `{1, g₀}` unchanged.
        have hstep := hsteps g₀ hg₀
          (fun t ht ↦ hbound_xy (g₀ * 1) t (hbase _ (by simp) t ht))
          (fun s hs ↦ hbound_xy s (g₀ * 1) (hbase s hs _ (by simp)))
        refine hno0 (fun a ha b hb ↦ hbase a ?_ b ?_) hstep
        · simpa using ha
        · simpa using hb
      · -- Cell `(1, g₀)`: mate `h₀` produces `{H⁻¹, H⁻¹ D, H D, D⁻¹ H D}`.
        have hok : ∀ a ∈ insert (h₀ * 1) ({1, g₀} : Finset Γ),
            ∀ b ∈ insert (h₀ * g₀) ({1, g₀} : Finset Γ),
            P * (a.1⁻¹ * b.1) * P⁻¹ = 1 ∨ P * (a.1⁻¹ * b.1) * P⁻¹ ∈ mats := by
          intro a ha b hb
          rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
          · right
            have : P * ((h₀ * 1).1⁻¹ * (h₀ * g₀).1) * P⁻¹ = D := by
              simp only [Subgroup.coe_mul, mul_one]; dsimp only [D, g₀]; group
            rw [this]; simp [mats]
          · simp only [mem_insert, mem_singleton] at hb'
            rcases hb' with rfl | rfl
            · right
              have : P * ((h₀ * 1).1⁻¹ * (1 : Γ).1) * P⁻¹ = H⁻¹ := by
                simp only [OneMemClass.coe_one, mul_one]; dsimp only [H, h₀]; group
              rw [this]; simp [mats]
            · right
              have : P * ((h₀ * 1).1⁻¹ * g₀.1) * P⁻¹ = H⁻¹ * D := by
                simp only [mul_one]; dsimp only [D, H, g₀, h₀]; group
              rw [this]; simp [mats]
          · simp only [mem_insert, mem_singleton] at ha'
            rcases ha' with rfl | rfl
            · right
              have : P * ((1 : Γ).1⁻¹ * (h₀ * g₀).1) * P⁻¹ = H * D := by
                simp only [Subgroup.coe_mul, OneMemClass.coe_one]; dsimp only [D, H, g₀, h₀]; group
              rw [this]; simp [mats]
            · right
              have : P * (g₀.1⁻¹ * (h₀ * g₀).1) * P⁻¹ = D⁻¹ * H * D := by
                simp only [Subgroup.coe_mul]; dsimp only [D, H, g₀, h₀]; group
              rw [this]; simp [mats]
          · exact hbase a ha' b hb'
        exact hno0 hok (hsteps h₀ hh₀
          (fun t ht ↦ hbound_xy (h₀ * 1) t (hok _ (mem_insert_self _ _) t (mem_insert_of_mem ht)))
          (fun s hs ↦ hbound_xy s (h₀ * g₀) (hok s (mem_insert_of_mem hs) _ (mem_insert_self _ _))))
      · -- Cell `(g₀, 1)`: mate `h₀⁻¹` produces `{D⁻¹ H, D⁻¹ H D, H⁻¹, D⁻¹ H⁻¹}`.
        have hhi : h₀⁻¹ ≠ 1 := inv_ne_one.mpr hh₀
        have hok : ∀ a ∈ insert (h₀⁻¹ * g₀) ({1, g₀} : Finset Γ),
            ∀ b ∈ insert (h₀⁻¹ * 1) ({1, g₀} : Finset Γ),
            P * (a.1⁻¹ * b.1) * P⁻¹ = 1 ∨ P * (a.1⁻¹ * b.1) * P⁻¹ ∈ mats := by
          intro a ha b hb
          rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
          · right
            have : P * ((h₀⁻¹ * g₀).1⁻¹ * (h₀⁻¹ * 1).1) * P⁻¹ = D⁻¹ := by
              simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_one]
              dsimp only [D, g₀]; group
            rw [this]; simp [mats]
          · simp only [mem_insert, mem_singleton] at hb'
            rcases hb' with rfl | rfl
            · right
              have : P * ((h₀⁻¹ * g₀).1⁻¹ * (1 : Γ).1) * P⁻¹ = D⁻¹ * H := by
                simp only [Subgroup.coe_mul, Subgroup.coe_inv, OneMemClass.coe_one]
                dsimp only [D, H, g₀, h₀]; group
              rw [this]; simp [mats]
            · right
              have : P * ((h₀⁻¹ * g₀).1⁻¹ * g₀.1) * P⁻¹ = D⁻¹ * H * D := by
                simp only [Subgroup.coe_mul, Subgroup.coe_inv]
                dsimp only [D, H, g₀, h₀]; group
              rw [this]; simp [mats]
          · simp only [mem_insert, mem_singleton] at ha'
            rcases ha' with rfl | rfl
            · right
              have : P * ((1 : Γ).1⁻¹ * (h₀⁻¹ * 1).1) * P⁻¹ = H⁻¹ := by
                simp only [Subgroup.coe_inv, OneMemClass.coe_one, mul_one]
                dsimp only [H, h₀]; group
              rw [this]; simp [mats]
            · right
              have : P * (g₀.1⁻¹ * (h₀⁻¹ * 1).1) * P⁻¹ = D⁻¹ * H⁻¹ := by
                simp only [Subgroup.coe_inv, mul_one]
                dsimp only [D, H, g₀, h₀]; group
              rw [this]; simp [mats]
          · exact hbase a ha' b hb'
        exact hno0 hok (hsteps h₀⁻¹ hhi
          (fun t ht ↦ hbound_xy (h₀⁻¹ * g₀) t
            (hok _ (mem_insert_self _ _) t (mem_insert_of_mem ht)))
          (fun s hs ↦ hbound_xy s (h₀⁻¹ * 1)
            (hok s (mem_insert_of_mem hs) _ (mem_insert_self _ _))))
      · -- Cell `(g₀, g₀)`: mate `g₀⁻¹` leaves `{1, g₀}` unchanged.
        have hgi : g₀⁻¹ ≠ 1 := inv_ne_one.mpr hg₀
        have hstep := hsteps g₀⁻¹ hgi
          (fun t ht ↦ hbound_xy (g₀⁻¹ * g₀) t (hbase _ (by simp) t ht))
          (fun s hs ↦ hbound_xy s (g₀⁻¹ * g₀) (hbase s hs _ (by simp)))
        refine hno0 (fun a ha b hb ↦ hbase a ?_ b ?_) hstep
        · simpa using ha
        · simpa using hb
  refine ⟨hnot, ?_⟩
  rw [lt_iff_not_ge, show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, sl2PairingDepth_le_coe_iff]
  exact fun ⟨_, h⟩ ↦ hnot h

end DepthInv.TraceObstructions
end
