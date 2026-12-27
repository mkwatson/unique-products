/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.Statement

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 1: Single-element trace-square obstruction to depth 1

This file proves `Depth1.TraceObstruction.not_depthOne_of_trace_sq_lt_two`: any subgroup
`Γ ≤ SL(2, ℂ)` containing a nontrivial element `g` with `‖tr(g)‖ < 2` and either `tr(g) = 0` or
`‖tr(g)² - 2‖ < 2` fails depth-1 peak-freeness (`¬ IsDepthPeakFree (sl2Pairing Γ) 1`).
-/

@[expose] public section

namespace Depth1.TraceObstruction

open Complex Matrix Finset UPMech UPMech.SL2

/-! ### Cayley–Hamilton identity for `SL(2, ℂ)` -/

private lemma sl2_sq_add_one (g : SL2C) :
    g.1 * g.1 + 1 = Matrix.trace g.1 • g.1 := by
  have hdet := sl2_det g
  have htr := sl2_trace g
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
      add_zero, htr]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

private lemma sl2Act_sq (g : SL2C) (v : ℂ × ℂ) :
    sl2Act (g * g) v =
      (Matrix.trace g.1 * (sl2Act g v).1 - v.1, Matrix.trace g.1 * (sl2Act g v).2 - v.2) := by
  have hch := sl2_sq_add_one g
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hch
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hch
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hch
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hch
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    ↓reduceIte, Fin.reduceEq, add_zero] at h00 h01 h10 h11
  apply Prod.ext
  · change (g.1 * g.1) 0 0 * v.1 + (g.1 * g.1) 0 1 * v.2 =
      Matrix.trace g.1 * (g.1 0 0 * v.1 + g.1 0 1 * v.2) - v.1
    linear_combination v.1 * h00 + v.2 * h01
  · change (g.1 * g.1) 1 0 * v.1 + (g.1 * g.1) 1 1 * v.2 =
      Matrix.trace g.1 * (g.1 1 0 * v.1 + g.1 1 1 * v.2) - v.2
    linear_combination v.1 * h10 + v.2 * h11

private lemma sl2Wedge_sq_left (g : SL2C) (p q : ℂ × ℂ) :
    sl2Wedge (sl2Act (g * g) p) q =
      Matrix.trace g.1 * sl2Wedge (sl2Act g p) q - sl2Wedge p q := by
  rw [sl2Act_sq]
  simp only [sl2Wedge]
  ring

private lemma sl2Wedge_sq_right (g : SL2C) (p q : ℂ × ℂ) :
    sl2Wedge p (sl2Act (g * g) q) =
      Matrix.trace g.1 * sl2Wedge p (sl2Act g q) - sl2Wedge p q := by
  rw [sl2Act_sq]
  simp only [sl2Wedge]
  ring

/-! ### Depth-0 non-pruning helper -/

private lemma not_peakClosedDepth_zero_of_le (Γ : Subgroup SL2C) [DecidableEq Γ]
    {p q : ℂ × ℂ} {S T : Finset Γ}
    (hle : ∀ x ∈ S, ∀ y ∈ T,
      ‖(sl2Pairing Γ).ω ((sl2Pairing Γ).act x p) ((sl2Pairing Γ).act y q)‖ ≤
        ‖(sl2Pairing Γ).ω p q‖) :
    ¬ PeakClosedDepth (sl2Pairing Γ) p q 0 S T := by
  intro h0
  cases h0 with
  | prune x y hx hy hgt =>
    exact hgt.not_ge (hle x hx y hy)

/-! ### Construction of the depth-1 counterexample vectors -/

private lemma exists_depthOne_bad_vectors (g : SL2C) (htr : ‖Matrix.trace g.1‖ < 2)
    (hsq : Matrix.trace g.1 = 0 ∨ ‖Matrix.trace g.1 ^ 2 - 2‖ < 2) :
    ∃ p q : ℂ × ℂ,
      sl2Wedge p q ≠ 0 ∧
      sl2Wedge (sl2Act g p) q ≠ sl2Wedge p (sl2Act g q) ∧
      ‖sl2Wedge (sl2Act g p) q‖ ≤ ‖sl2Wedge p q‖ ∧
      ‖sl2Wedge p (sl2Act g q)‖ ≤ ‖sl2Wedge p q‖ ∧
      ‖sl2Wedge (sl2Act (g * g) p) q‖ ≤ ‖sl2Wedge p q‖ ∧
      ‖sl2Wedge p (sl2Act (g * g) q)‖ ≤ ‖sl2Wedge p q‖ := by
  obtain ⟨lam, P, hlam, hne, hroot, hP⟩ := sl2_exists_diag_of_trace_lt_two g htr
  set t : ℂ := Matrix.trace g.1
  set μ : ℂ := lam⁻¹
  have hsum : lam + μ = t := by
    apply mul_left_cancel₀ hlam
    linear_combination hroot + mul_inv_cancel₀ hlam
  -- Choose `r > 0` small enough for both `‖t/2 ± r‖ < 1` and `‖(t² - 2)/2 ± t r‖ ≤ 1`.
  have hr_exists : ∃ r : ℝ, 0 < r ∧ r < 1 - ‖t / 2‖ ∧
      ‖(t ^ 2 - 2) / 2‖ + ‖t‖ * r ≤ 1 := by
    have ht2 : ‖t / 2‖ < 1 := by rw [norm_div, Complex.norm_ofNat]; linarith
    rcases hsq with ht0 | hsq_lt
    · refine ⟨(1 - ‖t / 2‖) / 2, by linarith, by linarith, ?_⟩
      rw [ht0]
      norm_num
    · have hhalf : ‖(t ^ 2 - 2) / 2‖ < 1 := by
        rw [norm_div, Complex.norm_ofNat]; linarith
      set r₁ : ℝ := (1 - ‖t / 2‖) / 2
      set r₂ : ℝ := (1 - ‖(t ^ 2 - 2) / 2‖) / 2
      have hr1 : 0 < r₁ := by dsimp only [r₁]; linarith
      have hr2 : 0 < r₂ := by dsimp only [r₂]; linarith
      refine ⟨min r₁ r₂, lt_min hr1 hr2,
        lt_of_le_of_lt (min_le_left _ _) (by dsimp only [r₁]; linarith), ?_⟩
      have hrle : min r₁ r₂ ≤ r₂ := min_le_right _ _
      have hrnn : 0 ≤ min r₁ r₂ := (lt_min hr1 hr2).le
      have hr2_def : 2 * r₂ = 1 - ‖(t ^ 2 - 2) / 2‖ := by dsimp only [r₂]; ring
      nlinarith [norm_nonneg t]
  obtain ⟨r, hrpos, hrlt, hr_sq⟩ := hr_exists
  let δ : ℝ := if t / 2 + (r : ℂ) = μ then r / 2 else r
  have hδpos : 0 < δ := by dsimp only [δ]; split_ifs <;> linarith
  have hδle : δ ≤ r := by dsimp only [δ]; split_ifs <;> linarith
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
  have ha1_le : ‖a₁‖ ≤ 1 := by
    calc ‖a₁‖ ≤ ‖t / 2‖ + ‖(δ : ℂ)‖ := norm_add_le _ _
      _ = ‖t / 2‖ + δ := by rw [Complex.norm_real, Real.norm_of_nonneg hδpos.le]
      _ ≤ 1 := by linarith
  have ha2_le : ‖a₂‖ ≤ 1 := by
    calc ‖a₂‖ ≤ ‖t / 2‖ + ‖(δ : ℂ)‖ := norm_sub_le _ _
      _ = ‖t / 2‖ + δ := by rw [Complex.norm_real, Real.norm_of_nonneg hδpos.le]
      _ ≤ 1 := by linarith
  have ha_ne : a₁ ≠ a₂ := by
    intro heq
    have h0 : (δ : ℂ) = 0 := by linear_combination (heq : t / 2 + (δ : ℂ) = t / 2 - (δ : ℂ)) / 2
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  have hta1_le : ‖t * a₁ - 1‖ ≤ 1 := by
    have hsplit : t * a₁ - 1 = (t ^ 2 - 2) / 2 + t * (δ : ℂ) := by dsimp only [a₁]; ring
    rw [hsplit]
    calc ‖(t ^ 2 - 2) / 2 + t * (δ : ℂ)‖
        ≤ ‖(t ^ 2 - 2) / 2‖ + ‖t * (δ : ℂ)‖ := norm_add_le _ _
      _ = ‖(t ^ 2 - 2) / 2‖ + ‖t‖ * δ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδpos.le]
      _ ≤ ‖(t ^ 2 - 2) / 2‖ + ‖t‖ * r := by nlinarith [norm_nonneg t]
      _ ≤ 1 := hr_sq
  have hta2_le : ‖t * a₂ - 1‖ ≤ 1 := by
    have hsplit : t * a₂ - 1 = (t ^ 2 - 2) / 2 - t * (δ : ℂ) := by dsimp only [a₂]; ring
    rw [hsplit]
    calc ‖(t ^ 2 - 2) / 2 - t * (δ : ℂ)‖
        ≤ ‖(t ^ 2 - 2) / 2‖ + ‖t * (δ : ℂ)‖ := norm_sub_le _ _
      _ = ‖(t ^ 2 - 2) / 2‖ + ‖t‖ * δ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδpos.le]
      _ ≤ ‖(t ^ 2 - 2) / 2‖ + ‖t‖ * r := by nlinarith [norm_nonneg t]
      _ ≤ 1 := hr_sq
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
  let p : ℂ × ℂ := sl2Act P⁻¹ p'
  let q : ℂ × ℂ := sl2Act P⁻¹ q'
  have hpq : sl2Wedge p q = sl2Wedge p' q' := sl2Wedge_inv P⁻¹ p' q'
  have hgpq : sl2Wedge (sl2Act g p) q = a₁ * sl2Wedge p q := by
    rw [hpq, ← sl2Wedge_inv P, ← sl2Act_mul, ← sl2Act_mul, ← sl2Act_mul, mul_inv_cancel, sl2Act_one]
    exact hw1
  have hpgq : sl2Wedge p (sl2Act g q) = a₂ * sl2Wedge p q := by
    rw [hpq, ← sl2Wedge_inv P, ← sl2Act_mul, ← sl2Act_mul, ← sl2Act_mul, mul_inv_cancel, sl2Act_one]
    exact hw2
  refine ⟨p, q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hpq]
  · rw [hgpq, hpgq]
    intro heq
    exact ha_ne (mul_right_cancel₀ (by rwa [hpq]) heq)
  · rw [hgpq, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ha1_le
  · rw [hpgq, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ha2_le
  · rw [sl2Wedge_sq_left, hgpq]
    have hfac : t * (a₁ * sl2Wedge p q) - sl2Wedge p q = (t * a₁ - 1) * sl2Wedge p q := by ring
    rw [hfac, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hta1_le
  · rw [sl2Wedge_sq_right, hpgq]
    have hfac : t * (a₂ * sl2Wedge p q) - sl2Wedge p q = (t * a₂ - 1) * sl2Wedge p q := by ring
    rw [hfac, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hta2_le

/-! ### Theorem 1 -/

/-- **Theorem 1 (Single-element trace-square obstruction to depth 1)**: if a subgroup
`Γ ≤ SL(2, ℂ)` contains a nontrivial element `g` with `‖tr(g)‖ < 2` and either `tr(g) = 0` or
`‖tr(g)² - 2‖ < 2`, then `Γ` fails depth-1 peak-freeness (`IsDepthPeakFree (sl2Pairing Γ) 1`). -/
theorem not_depthOne_of_trace_sq_lt_two (Γ : Subgroup SL2C)
    {g : SL2C} (hmem : g ∈ Γ) (hg : g ≠ 1) (htr : ‖Matrix.trace g.1‖ < 2)
    (hsq : Matrix.trace g.1 = 0 ∨ ‖Matrix.trace g.1 ^ 2 - 2‖ < 2) :
    ¬ IsDepthPeakFree (sl2Pairing Γ) 1 := by
  let _ := Classical.decEq Γ
  intro hd1
  obtain ⟨p, q, hnz, hcross, hl, hr, hsqL, hsqR⟩ := exists_depthOne_bad_vectors g htr hsq
  let g' : Γ := ⟨g, hmem⟩
  have hg' : g' ≠ 1 := fun h1 ↦ hg (congrArg Subtype.val h1)
  have hginv' : g'⁻¹ ≠ 1 := inv_ne_one.mpr hg'
  have hbad : IsBadTriple (sl2Pairing Γ) g' p q := ⟨hg', hnz, hcross, hl, hr⟩
  have hclosed : PeakClosedDepth (sl2Pairing Γ) p q 1 {1, g'} {1, g'} := hd1 g' p q hbad
  have hbase : ∀ x ∈ ({1, g'} : Finset Γ), ∀ y ∈ ({1, g'} : Finset Γ),
      ‖(sl2Pairing Γ).ω ((sl2Pairing Γ).act x p) ((sl2Pairing Γ).act y q)‖ ≤
        ‖(sl2Pairing Γ).ω p q‖ := by
    intro x hx y hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rw [(sl2Pairing Γ).act_one, (sl2Pairing Γ).act_one]
    · rw [(sl2Pairing Γ).act_one]; exact hr
    · rw [(sl2Pairing Γ).act_one]; exact hl
    · rw [(sl2Pairing Γ).ω_inv]
  cases hclosed with
  | prune x y hx hy hgt =>
    exact hgt.not_ge (hbase x hx y hy)
  | branch x y hx hy hsteps =>
    -- Every valid mate `h` on `(x, y)` closes all pairs in `(insert (h*x) S) × (insert (h*y) T)`.
    have hkill : ∀ h : Γ, h ≠ 1 →
        (∀ t ∈ ({1, g'} : Finset Γ),
          ‖(sl2Pairing Γ).ω ((sl2Pairing Γ).act (h * x) p) ((sl2Pairing Γ).act t q)‖ ≤
            ‖(sl2Pairing Γ).ω p q‖) →
        (∀ s ∈ ({1, g'} : Finset Γ),
          ‖(sl2Pairing Γ).ω ((sl2Pairing Γ).act s p) ((sl2Pairing Γ).act (h * y) q)‖ ≤
            ‖(sl2Pairing Γ).ω p q‖) →
        False := by
      intro h hh ht hs
      have h0 := hsteps h hh ht hs
      refine not_peakClosedDepth_zero_of_le Γ (fun a ha b hb ↦ ?_) h0
      rw [mem_insert] at ha hb
      rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
      · rw [(sl2Pairing Γ).act_mul, (sl2Pairing Γ).act_mul, (sl2Pairing Γ).ω_inv]
        exact hbase x hx y hy
      · exact ht b hb'
      · exact hs a ha'
      · exact hbase a ha' b hb'
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · -- Cell `(1, 1)`: mate `h = g'`.
      refine hkill g' hg' ?_ ?_
      · intro t ht; rw [mul_one]; exact hbase g' (by simp) t ht
      · intro s hs; rw [mul_one]; exact hbase s hs g' (by simp)
    · -- Cell `(1, g')`: mate `h = g'⁻¹`.
      refine hkill g'⁻¹ hginv' ?_ ?_
      · intro t ht
        rw [mul_one]
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        · rw [(sl2Pairing Γ).act_one, UPMech.Game.ω_shift_one, inv_inv]
          exact hr
        · rw [UPMech.Game.ω_shift, inv_inv]
          exact hsqR
      · intro s hs
        rw [inv_mul_cancel]
        exact hbase s hs 1 (by simp)
    · -- Cell `(g', 1)`: mate `h = g'`.
      refine hkill g' hg' ?_ ?_
      · intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        · rw [(sl2Pairing Γ).act_one]
          exact hsqL
        · rw [UPMech.Game.ω_shift]
          have hmul : (g' * g')⁻¹ * g' = g'⁻¹ := by group
          rw [hmul, ← UPMech.Game.ω_shift_one]
          exact hl
      · intro s hs
        rw [mul_one]
        exact hbase s hs g' (by simp)
    · -- Cell `(g', g')`: mate `h = g'⁻¹`.
      refine hkill g'⁻¹ hginv' ?_ ?_
      · intro t ht; rw [inv_mul_cancel]; exact hbase 1 (by simp) t ht
      · intro s hs; rw [inv_mul_cancel]; exact hbase s hs 1 (by simp)

end Depth1.TraceObstruction
end
